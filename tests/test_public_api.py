"""Exercise the same entry points used by the quickstart and installed wheel."""

import io
import json
import os
import sqlite3
import tempfile
import unittest
from contextlib import closing, redirect_stderr, redirect_stdout
from pathlib import Path
from unittest.mock import Mock, patch

from postsqlfix import FormalSchema, repair_query, repair_sqlite, validate
from postsqlfix.cli import main
from postsqlfix.repair.repair_executor import SQLiteExecutor

WRONG = "SELECT i.total_amount FROM invoices AS i"
FIXED = 'SELECT i."totalAmount" FROM invoices AS i'


class PublicInterfaceTests(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.folder = Path(folder.name)
        self.path = self.folder / "invoices #1.sqlite"
        with closing(sqlite3.connect(self.path)) as db:
            db.executescript(
                "CREATE TABLE invoices(id INTEGER PRIMARY KEY, totalAmount INTEGER, customer_id INT);"
                "INSERT INTO invoices VALUES(1, 857013, 7);"
            )
        self.schema = FormalSchema(
            {"invoices"},
            {"invoices": {"id", "totalAmount", "customer_id"}},
            {"invoices": {"id"}},
            [],
            {},
        )

    def test_sqlite_code_block(self):
        for raw in ("```SQLite\nSELECT 1", "```sql\r\nSELECT 1\r\n```"):
            result = repair_sqlite(raw, self.path)
            self.assertEqual((result.sql, result.status, result.model_requests),
                             ("SELECT 1", "repaired", 0))
            self.assertEqual(repair_sqlite(result.sql, self.path).status, "unchanged")
        literal = "SELECT '```sqlite'"
        self.assertEqual(repair_sqlite(literal, self.path).sql, literal)
        self.assertEqual(repair_sqlite("```sqlite\n" + WRONG, self.path).sql, FIXED)

    def test_reject_multiple_blocks_or_statements(self):
        for body in ("DELETE FROM invoices", "SELECT 1; SELECT 2",
                     "SELECT 1\n```\n```sql\nSELECT 2", "SELECT 1\n```\nnotes"):
            with self.assertRaises(ValueError):
                repair_sqlite("```sqlite\n" + body, self.path)

    def test_fenced_failure_preserves_input(self):
        raw = "```sqlite\nSELECT '"
        self.assertEqual(repair_sqlite(raw, self.path).sql, raw)

    def test_reserved_mysql_table(self):
        schema = FormalSchema({"match"}, {"match": {"id"}}, {}, [], {},
                              lower_case_table_names=1)
        sql = "SELECT Match.id FROM Match WHERE 'Match' <> ''"
        fixed = "SELECT `Match`.id FROM `Match` WHERE 'Match' <> ''"
        db = Mock(spec=["execute"])
        db.execute.side_effect = lambda q: ([(1,)], None) if q == fixed else (
            None, "Error executing SQL: 1064 (42000): You have an error in your SQL syntax")
        result = repair_query(sql, executor=db, schema=schema, dialect="mysql")
        self.assertEqual((result.sql, result.model_requests), (fixed, 0))
        for query, catalog in (("SELECT id FROM Match", self.schema),
                               ("SELECT id FROM db.Match", schema),
                               ("SELECT MATCH(id) AGAINST ('x') FROM `Match`", schema)):
            errors = validate(query, catalog, dialect="mysql").errors
            self.assertNotIn("MYSQL_RESERVED_NAME", {e.error_type for e in errors})

    def test_local_diagnostics(self):
        for dialect in ("sqlite", "mysql", "postgresql"):
            with self.subTest(dialect=dialect):
                result = validate(WRONG, self.schema, dialect=dialect)
                self.assertIn("COLUMN_NOT_FOUND", {e.error_type for e in result.errors})
                self.assertTrue(
                    validate("SELECT id FROM invoices", self.schema, dialect=dialect).is_valid()
                )
        self.assertTrue(
            validate(
                "SELECT id FROM invoices", self.schema, dialect="mysql", profile="beaver"
            ).is_valid()
        )

    def test_keep_verbatim_even_empty(self):
        cases = (
            ("  SELECT id FROM invoices;\n", False),
            ("WITH x AS (SELECT id FROM invoices) SELECT * FROM x WHERE 0", True),
            ("SELECT 'a;b' AS s /* a semicolon in a literal */", False),
        )
        with (
            patch("postsqlfix.public.extract_sqlite_schema") as extract,
            patch("postsqlfix.repair.llm_client._build_client") as build,
        ):
            for sql, empty in cases:
                result = repair_sqlite(sql, self.path, model="unused")
                self.assertTrue(result.executable)
                self.assertEqual(
                    (result.status, result.sql, result.empty), ("unchanged", sql, empty)
                )
                self.assertEqual((result.attempts, result.model_requests), (0, 0))
            extract.assert_not_called()
            build.assert_not_called()

    def test_repair_preserves_filter_and_database(self):
        original_bytes = self.path.read_bytes()
        for where, empty in ((" WHERE id=1", False), (" WHERE 0", True)):
            result = repair_sqlite(WRONG + where, self.path, max_attempts=1)
            self.assertEqual(
                (result.sql, result.status, result.empty), (FIXED + where, "repaired", empty)
            )
            self.assertEqual((result.attempts, result.model_requests), (1, 0))
        self.assertEqual(original_bytes, self.path.read_bytes())

    def test_local_failure_is_private_and_returns_original(self):
        sql = "SELECT i.missing FROM invoices AS i"
        dump = self.folder / "trace"
        with (
            patch.dict(
                os.environ,
                {
                    "POSTSQLFIX_MODEL": "unused",
                    "OPENAI_API_KEY": "unused",
                    "POSTSQLFIX_DUMP_PROMPTS_DIR": str(dump),
                },
            ),
            patch("postsqlfix.repair.llm_client._build_client") as build,
            redirect_stdout(io.StringIO()) as out,
            redirect_stderr(io.StringIO()) as err,
        ):
            result = repair_sqlite(sql, self.path)
            build.assert_not_called()
        self.assertEqual((result.status, result.sql, result.empty), ("unresolved", sql, None))
        self.assertFalse(result.executable)
        self.assertEqual(result.model_requests, 0)
        self.assertFalse(dump.exists())
        self.assertEqual(out.getvalue() + err.getvalue(), "")

    def test_sqlite_sampling_on_first_proposal_and_retry(self):
        transport = Mock()
        requests = transport.chat.completions.create
        requests.return_value.choices = []
        with patch("postsqlfix.repair.llm_client._build_client", return_value=transport):
            repair_sqlite("SELECT i.missing FROM invoices AS i", self.path,
                          model="synthetic", max_attempts=2)
        self.assertEqual(requests.call_count, 2)
        for call in requests.call_args_list:
            self.assertEqual(call.kwargs["temperature"], 1.0)
            self.assertEqual(call.kwargs["top_p"], 0.65)
            self.assertEqual(call.kwargs["max_tokens"], 1024)

    def test_explicit_client_respects_budget_and_redacts_failures(self):
        from postsqlfix import RepairServiceError

        sql = "SELECT i.missing FROM invoices AS i"
        transport = Mock()
        requests = transport.chat.completions.create
        with patch("postsqlfix.repair.llm_client._build_client", return_value=transport):
            requests.return_value.choices = []
            result = repair_sqlite(sql, self.path, model="synthetic", max_attempts=1)
            self.assertEqual((result.model_requests, requests.call_count), (1, 1))
            self.assertEqual(result.sql, sql)
            requests.side_effect = RuntimeError("synthetic-sensitive-value")
            with self.assertRaises(RepairServiceError) as error:
                repair_sqlite(sql, self.path, model="synthetic", max_attempts=1)
            self.assertNotIn("synthetic-sensitive-value", str(error.exception))
            self.assertEqual(requests.call_count, 2)

    def test_missing_file_and_invalid_inputs(self):
        path = self.folder / "absent.sqlite"
        with self.assertRaises(FileNotFoundError):
            repair_sqlite("SELECT 1", path)
        self.assertFalse(path.exists())
        for sql in (
            "",
            "SELECT 1; SELECT 2",
            "DROP TABLE invoices",
            "WITH x AS (SELECT 1) DELETE FROM invoices",
        ):
            with self.assertRaises(ValueError):
                repair_sqlite(sql, self.path)
        for budget in (0, -1, True, 1.5):
            with self.assertRaises(ValueError):
                repair_sqlite(WRONG, self.path, max_attempts=budget)
        with self.assertRaises(ValueError):
            repair_sqlite(WRONG, self.path, model=" ")
        with self.assertRaises(ValueError):
            validate(WRONG, self.schema, profile="beaver")
        with self.assertRaises(ValueError):
            validate(WRONG, self.schema, dialect="../sqlite")

    def test_sqlite_connection_blocks_writes(self):
        with SQLiteExecutor({"database": str(self.path)}) as executor:
            for query in (
                "DELETE FROM invoices",
                "ATTACH DATABASE ':memory:' AS other",
                "PRAGMA query_only=OFF",
            ):
                rows, error = executor.execute(query)
                self.assertIsNone(rows)
                self.assertTrue(error)
            self.assertEqual(executor.execute("SELECT id FROM invoices"), ([(1,)], None))

    def test_unavailable_is_never_a_repair_signal(self):
        db = Mock()
        for response in ((None, "timeout"), ([], None), None, ConnectionError("lost connection")):
            db.execute.side_effect = [response]
            result = repair_query(WRONG, schema=self.schema, executor=db, dialect="mysql")
            self.assertEqual(
                (result.status, result.attempts, result.model_requests), ("unavailable", 0, 0)
            )
            self.assertEqual(result.sql, WRONG)
        self.assertEqual(db.execute.call_count, 4)

    def run_command(self, *args, stdin=""):
        with (
            redirect_stdout(io.StringIO()) as out,
            redirect_stderr(io.StringIO()) as err,
            patch("sys.stdin", io.StringIO(stdin)),
        ):
            code = main(list(args))
        return code, out.getvalue(), err.getvalue()

    def test_cli_reads_files_and_standard_input_without_printing_rows(self):
        sql_file = self.folder / "query.sql"
        sql_file.write_text(WRONG, encoding="utf-8")
        for args in (["--file", str(sql_file)], ["--sql", WRONG], []):
            code, output, stderr = self.run_command(
                "repair", str(self.path), *args, "--json", stdin=WRONG
            )
            self.assertEqual((code, stderr), (0, ""))
            self.assertEqual(
                json.loads(output),
                {
                    "sql": FIXED,
                    "empty": False,
                    "status": "repaired",
                    "attempts": 1,
                    "model_requests": 0,
                },
            )
            self.assertNotIn("857013", output)

    def test_cli_exit_codes_and_demo(self):
        sql = "SELECT i.missing FROM invoices AS i"
        code, output, stderr = self.run_command("repair", str(self.path), "--sql", sql)
        self.assertEqual((code, output.strip()), (1, sql))
        self.assertIn("unresolved", stderr)
        code, output, stderr = self.run_command(
            "repair", str(self.path), "--sql", "DELETE FROM invoices"
        )
        self.assertEqual((code, output), (2, ""))
        self.assertNotIn("invoices", stderr)
        code, output, stderr = self.run_command("demo")
        self.assertEqual((code, stderr), (0, ""))
        self.assertEqual(output.count("model_requests=0"), 3)
