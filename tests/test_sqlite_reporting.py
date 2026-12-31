import sqlite3
import tempfile
import unittest
from contextlib import closing
from pathlib import Path
from unittest.mock import patch

from postsqlfix import FormalSchema, repair_sqlite, validate
from postsqlfix.diagnostics.error_model import ErrorLevel, ValidationError, ValidationResult
from postsqlfix.temporal.repair_monitor import TemporalRepairMonitor

RISK = "DIVISION_BY_ZERO_RISK"


class SQLiteReporting(unittest.TestCase):
    def setUp(self):
        self.schema = FormalSchema({"t"}, {"t": {"a", "b"}}, {}, [], {})

    def test_standard_is_default(self):
        for den in ("b", "0"):
            sql = f"SELECT a / {den} FROM t"
            strict = validate(sql, self.schema, mode="strict")
            self.assertEqual([e.error_type for e in strict.errors], [RISK])
            standard = validate(sql, self.schema, mode="standard")
            self.assertEqual(standard, validate(sql, self.schema))
            self.assertTrue(standard.is_valid())
            self.assertEqual([e.error_type for e in standard.warnings], [RISK])
            self.assertEqual(standard.warnings[0].level, ErrorLevel.WARNING)
            self.assertEqual(strict.errors[0].level, ErrorLevel.ERROR)

    def test_shared_report_and_non_actionable_function(self):
        risk = ValidationError("beta", RISK, "SELECT", "risk")
        other = ValidationError("gamma", "FUNCTION_INCOMPATIBLE", "SELECT", "other")
        warning = ValidationError("beta", "NOTICE", "SELECT", "prior", level=ErrorLevel.WARNING)
        raw = ValidationResult("q", [risk, other, risk], [warning])
        with patch("postsqlfix.public.HierarchicalValidator.validate_sql", return_value=raw):
            result = validate("q", self.schema, mode="standard")
            self.assertEqual(result.errors, [other])
            self.assertEqual(result.warnings[0], warning)
            self.assertEqual([w.error_type for w in result.warnings], ["NOTICE", RISK, RISK])
            self.assertEqual(raw.errors, [risk, other, risk])
            self.assertEqual(raw.warnings, [warning])
            self.assertEqual(risk.level, ErrorLevel.ERROR)

    def test_protected_and_other_dialects(self):
        for sql, dialect in [
            ("SELECT a / NULLIF(b, 0) FROM t", "sqlite"),
            ("SELECT a / b FROM t", "mysql"),
            ("SELECT a / 0 FROM t", "postgres"),
        ]:
            self.assertEqual(
                validate(sql, self.schema, dialect=dialect),
                validate(sql, self.schema, dialect=dialect, mode="strict"),
            )
        with self.assertRaises(ValueError):
            validate("SELECT 1", self.schema, mode="typo")

    def test_monitor_keeps_real_faults_and_rejects_recurrence(self):
        sql = "SELECT t.x / b FROM t"
        before = validate(sql, self.schema, mode="strict").errors
        after = validate(sql, self.schema).errors
        self.assertIn(RISK, {e.error_type for e in before})
        self.assertEqual([e.error_type for e in after], ["COLUMN_NOT_FOUND"])
        m = TemporalRepairMonitor(sql, before, "sqlite")
        m.record_step(0, sql, before)
        self.assertTrue(m.current_diagnostics(after))
        self.assertIsNotNone(m.assess(before, after, {})[2])
        fixed = "SELECT t.a / b FROM t"
        remaining = validate(fixed, self.schema, mode="strict").errors
        self.assertIsNone(m.assess(after, remaining, {})[2])
        m.accept_transition({}, None, fixed, remaining)
        self.assertEqual(len(m.resolved), 1)
        self.assertIn("previously resolved", m.assess([], after, {})[2])

    def test_sqlite_name_resolution_and_dqs(self):
        schema = FormalSchema({"Pets"}, {"Pets": {"Name"}}, {}, [], {})
        self.assertTrue(validate("SELECT P.name FROM pets AS p", schema).is_valid())
        self.assertFalse(validate('SELECT "missing" FROM pets', schema).is_valid())
        schema.sqlite_dqs = True
        for mode in ("strict", "standard"):
            result = validate('SELECT Name FROM pets WHERE Name = "Spot"', schema, mode=mode)
            self.assertTrue(result.is_valid())
            self.assertIn("SQLITE_DQS_LITERAL", {w.error_type for w in result.warnings})
            for name in ('pets."missing"', "[missing]", "`missing`", "missing"):
                self.assertFalse(validate(f"SELECT {name} FROM pets", schema, mode=mode).is_valid())
        self.assertFalse(validate("SELECT * FROM pets", schema, dialect="postgres").is_valid())

    def test_sqlite_syntax_and_aggregates(self):
        for sql in (
            "SELECT FROM t",
            "SELECT 18_49_Rating FROM t",
            "SELECT COUNT(DISTINCT a,b) FROM t",
            "SELECT a FROM t EXCEPT (SELECT b FROM t)",
            "SELECT a FROM t ORDER BY COUNT(*)",
        ):
            self.assertFalse(validate(sql, self.schema).is_valid(), sql)
        for sql in (
            "SELECT COUNT(a) FROM t ORDER BY COUNT(a)",
            "SELECT a FROM t EXCEPT SELECT b FROM t",
            "SELECT 18 AS _49_Rating FROM t",
        ):
            self.assertTrue(validate(sql, self.schema).is_valid(), sql)

    def test_executable_sql_is_preserved(self):
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder) / "risk.sqlite"
            sql = "SELECT a / b FROM t"
            with closing(sqlite3.connect(path)) as db:
                db.executescript("CREATE TABLE t(a, b); INSERT INTO t VALUES (1, 0);")
                self.assertEqual(db.execute(sql).fetchall(), [(None,)])
            result = repair_sqlite(sql, path)
            self.assertEqual((result.status, result.sql, result.attempts), ("unchanged", sql, 0))

    def test_binding_fix_with_risk_preserves_division_and_filter(self):
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder) / "mixed.sqlite"
            with closing(sqlite3.connect(path)) as db:
                db.executescript(
                    "CREATE TABLE invoices(id INTEGER PRIMARY KEY, totalAmount INTEGER, b INTEGER);"
                    "INSERT INTO invoices VALUES (1,42,0), (2,90,2);"
                )
                result = repair_sqlite(
                    "SELECT i.total_amount / b FROM invoices AS i WHERE id=1", path
                )
                self.assertEqual(
                    (result.status, result.attempts, result.model_requests), ("repaired", 1, 0)
                )
                self.assertEqual(
                    result.sql, 'SELECT i."totalAmount" / b FROM invoices AS i WHERE id=1'
                )
                self.assertEqual(db.execute(result.sql).fetchall(), [(None,)])
