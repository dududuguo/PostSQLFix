"""SQLite recovery must preserve the executable input and the original join roles."""

import sqlite3
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

from postsqlfix import repair_sqlite
from postsqlfix.repair.dialects.sqlite.input import recover_body
from postsqlfix.repair.dialects.sqlite.spans import escaped_literal, year_calls


class SQLiteRecovery(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.path = Path(temp.name) / "keys.db"
        self.db = sqlite3.connect(self.path)
        self.addCleanup(self.db.close)
        self.db.executescript("""
            CREATE TABLE author(aid INTEGER PRIMARY KEY, name TEXT);
            CREATE TABLE book(bid INTEGER PRIMARY KEY, title TEXT);
            CREATE TABLE wrote(aid REFERENCES author(aid), bid REFERENCES book(bid));
            INSERT INTO author VALUES (1, 'Ada'), (2, 'Bob');
            INSERT INTO book VALUES (10, 'A'), (20, 'B');
            INSERT INTO wrote VALUES (1,20), (2,10);
        """)

    def test_known_key_and_both_bridge_orientations(self):
        for join in (
            "author a JOIN book b ON a.bid=b.bid",
            "author a INNER JOIN book b ON a.aid=b.aid",
            "author a JOIN book b ON b.aid=a.aid",
            "author a JOIN wrote w ON w.bad=a.aid JOIN book b ON w.bid=b.bid",
        ):
            with self.subTest(join=join), patch("postsqlfix.public.LLMClient.fix_sql") as model:
                result = repair_sqlite(f"SELECT b.title FROM {join} WHERE a.name='Ada'", self.path)
                self.assertEqual(result.status, "repaired")
                self.assertEqual(self.db.execute(result.sql).fetchall(), [("B",)])
                self.assertEqual(result.attempts, 1)
                model.assert_not_called()

    def test_no_automatic_bridge_without_a_unique_witness(self):
        query = "SELECT a.name FROM author a JOIN book b ON a.bid=b.bid"
        with patch("postsqlfix.public.LLMClient.fix_sql", return_value="give up"):
            for q in (
                query.replace("JOIN", "LEFT JOIN"),
                query.replace("a.name", "*"),
                query.replace("a.bid", "a.typo"),
                query.replace("b.bid", "b.typo"),
                query.replace("a.name", "aid"),
                query.replace("a.bid=b.bid", "a.bid=b.bid OR b.bid=10"),
            ):
                with self.subTest(q=q):
                    self.assertEqual(repair_sqlite(q, self.path).sql, q)
            self.db.execute(
                "CREATE TABLE other(aid REFERENCES author(aid),bid REFERENCES book(bid))"
            )
            self.assertEqual(repair_sqlite(query, self.path).sql, query)

    def test_recovery_retains_filter_and_original_on_failure(self):
        sql = "SELECT title FROM book WHERE bid=10"
        with patch("postsqlfix.public.LLMClient.fix_sql", return_value="give up") as model:
            for raw in (sql + ' ```"]', "select the requested book titles: ```sql " + sql):
                self.assertEqual(repair_sqlite(raw, self.path).sql, sql)
            for raw in ("SELECT ' ```sql SELECT 2'", "SELECT 1 -- ```sql SELECT 2"):
                self.assertEqual(repair_sqlite(raw, self.path).status, "unchanged")
            model.assert_not_called()
            failed = 'SELECT missing FROM book WHERE bid=10 ```"]'
            self.assertEqual(repair_sqlite(failed, self.path).sql, failed)

    def test_reference_to_non_unique_column_is_not_a_key(self):
        self.db.execute("CREATE TABLE notes(owner REFERENCES author(name))")
        query = "SELECT a.aid FROM notes n JOIN author a ON n.owner=a.missing"
        with patch("postsqlfix.public.LLMClient.fix_sql", return_value="give up"):
            self.assertEqual(repair_sqlite(query, self.path).sql, query)

    def test_no_payload_selection_between_statements(self):
        for raw in (
            'SELECT 1; SELECT 2 ```"]',
            'SELECT 1 ``` WHERE x=1"]',
            "SELECT 1 ```sql SELECT 2",
            "SELECT 1: ```sql SELECT 2",
            "select the result: ```sql SELECT 2",
            "select the result: ```sql DELETE FROM book",
            "select the result: ```sql SELECT 1; SELECT 2",
            "select the result: ```sql SELECT 1 ```",
        ):
            with self.subTest(raw=raw):
                self.assertIsNone(recover_body(raw))

    def test_provider_keeps_anchor_and_predicate(self):
        self.db.executescript("""
            CREATE TABLE region(id INTEGER PRIMARY KEY, city TEXT);
            CREATE TABLE shop(r REFERENCES region(id), score INTEGER);
            INSERT INTO region VALUES (1, 'Oslo'), (2, 'Rome');
            INSERT INTO shop VALUES (1, 5), (1, 1), (2, 8);
        """)
        sql = "SELECT COUNT(*) FROM shop WHERE score > 2 AND City = 'Oslo'"
        with patch("postsqlfix.public.LLMClient.fix_sql") as model:
            result = repair_sqlite(sql, self.path)
            self.assertEqual(result.status, "repaired")
            self.assertIn("score > 2", result.sql)
            self.assertEqual(self.db.execute(result.sql).fetchone(), (1,))
            model.assert_not_called()

    def test_provider_rejects_two_edges(self):
        self.db.execute("CREATE TABLE review(x REFERENCES book(bid), y REFERENCES book(bid))")
        sql = "SELECT COUNT(*) FROM review WHERE title = 'A'"
        with patch("postsqlfix.public.LLMClient.fix_sql", return_value="give up"):
            self.assertEqual(repair_sqlite(sql, self.path).sql, sql)

    def test_date_and_apostrophe_preserve_literal_and_boundary(self):
        self.db.executescript("""
            CREATE TABLE facts(person, day_key);
            INSERT INTO facts VALUES ('O''Brien','2020-04-01'), ('Lee','2019-03-15');
        """)
        with patch("postsqlfix.public.LLMClient.fix_sql") as model:
            for pred in (
                "person='O\\'Brien'",
                "EXTRACT(YEAR FROM day_key)>2019",
                "DATE_FORMAT(day_key, '%Y')='2020'",
                "YEAR(day_key)=2020",
            ):
                with self.subTest(predicate=pred):
                    sql = "SELECT person FROM facts WHERE " + pred
                    result = repair_sqlite(sql, self.path)
                    self.assertEqual(result.status, "repaired")
                    self.assertEqual(self.db.execute(result.sql).fetchall(), [("O'Brien",)])
            model.assert_not_called()

    def test_reject_ambiguous_lexical_edits(self):
        for sql in ("SELECT 'a\\'b'; SELECT 1", "SELECT 'a\\' OR 1=1", "SELECT 'a\\'b' -- note"):
            self.assertIsNone(escaped_literal(sql))
        for sql in (
            "SELECT 'YEAR(x)'",
            'SELECT "YEAR"(x)',
            "SELECT f.YEAR(x)",
            "SELECT date_format(t, '%m')",
            "SELECT YEAR(x+1)",
        ):
            self.assertIsNone(year_calls(sql))
