import sqlite3
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

from postsqlfix import FormalSchema, repair_sqlite
from postsqlfix.repair.dialects.sqlite.recovery import _factor


class SQLiteRecoveryFrame(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.path = Path(tmp.name) / "test.db"
        self.c = sqlite3.connect(self.path)
        self.addCleanup(self.c.close)
        self.c.executescript("""
            CREATE TABLE owners(id INTEGER PRIMARY KEY, name TEXT);
            CREATE TABLE sale(sid INTEGER PRIMARY KEY, owner INTEGER REFERENCES owners(id), kind TEXT);
            INSERT INTO owners VALUES(1,'O''Neil'),(2,'Other');
            INSERT INTO sale VALUES(1,1,'X'),(2,1,'X'),(3,2,'Y');
        """)

    def test_escape(self):
        q = "SELECT id FROM owners WHERE name = 'O'Neil' AND id > 0"
        r = repair_sqlite(q, self.path)
        self.assertEqual(r.sql, q.replace("O'Neil", "O''Neil"))
        self.assertEqual(r.model_requests, 0)
        self.assertEqual(repair_sqlite(r.sql, self.path).sql, r.sql)

    def test_evidence(self):
        q = "SELECT id FROM owners WHERE id = 1 AND name = '"
        r = repair_sqlite(q, self.path, question="Find\nEvidence: name = 'O''Neil'")
        self.assertEqual(r.sql, q + "O''Neil'")
        self.assertEqual(self.c.execute(r.sql).fetchall(), [(1,)])

    def test_no_authority_from_draft(self):
        q = "SELECT id FROM owners WHERE id = 1 AND name = '"
        with patch("postsqlfix.public.LLMClient.fix_sql", return_value=q + "x' OR 1=1"):
            for evidence in ("", "name='A' or name='B'", "surname='A'", "other.name='A'"):
                r = repair_sqlite(q, self.path, question="Find\nEvidence: " + evidence)
                self.assertEqual(r.sql, q)

    def test_tail_requires_fk_and_explicit_filter(self):
        q = "SELECT (COUNT(DISTINCT s.sid) * 1.0 / (SELECT COUNT(*) FROM sale WHERE kind = '"
        p = "How many?\nEvidence: kind = 'X'; where name = 'Other'"
        r = repair_sqlite(q, self.path, question=p)
        self.assertTrue(r.sql.startswith(q + "X'"))
        self.assertEqual(self.c.execute(r.sql).fetchall(), [(0.5,)])
        self.assertEqual(repair_sqlite(q, self.path, question=p.split(";")[0]).sql, q)

    def test_membership_preserves_outer_rows(self):
        q = (
            "SELECT COUNT(CASE WHEN kind='X' THEN 1 END), COUNT(*) FROM owners "
            "WHERE id IN (SELECT owner FROM sale WHERE kind='X')"
        )
        r = repair_sqlite(q, self.path)
        self.assertTrue(r.sql.endswith(q[q.index(" FROM owners") :]))
        self.assertEqual(self.c.execute(r.sql).fetchall(), [(1, 1)])
        bad = q.replace("kind='X'", "kind='Y'", 1)
        self.assertNotIn("CASE WHEN id IN", repair_sqlite(bad, self.path).sql)

    def test_product(self):
        self.c.executescript(
            "CREATE TABLE hist(k INT, stamp TEXT);"
            "INSERT INTO hist VALUES (1,'a'),(1,'a'),(NULL,'b'),(2,'b');"
        )
        schema = FormalSchema.from_connection(self.c, dialect="sqlite")
        for x in "abc":
            for y in "abc":
                sql = (
                    f"SELECT COUNT(DISTINCT a.k)*10+COUNT(DISTINCT b.k) AS n FROM hist a "
                    f"JOIN hist b ON b.stamp LIKE '{y}' WHERE a.stamp LIKE '{x}'"
                )
                expected = self.c.execute(sql).fetchall()
                factored = _factor(sql, schema)
                self.assertEqual(self.c.execute(factored).fetchall(), expected)
                r = repair_sqlite(sql.replace("stamp", "staamp"), self.path)
                self.assertEqual(self.c.execute(r.sql).fetchall(), expected)
        for unsafe in (
            sql.replace("JOIN", "LEFT JOIN"),
            sql + " AND a.k=b.k",
            sql.replace("DISTINCT a.k", "a.k"),
        ):
            with self.assertRaises(ValueError):
                _factor(unsafe, schema)
