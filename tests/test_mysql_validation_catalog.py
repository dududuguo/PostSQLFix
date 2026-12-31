"""Read-only catalog diagnostics and syntax regressions for MySQL 8.0.28."""

import unittest
from unittest.mock import MagicMock

from postsqlfix import FormalSchema, MySQLCatalog, validate
from postsqlfix.diagnostics.dialect.loader import load_dialect_config


class ValidationCatalogTests(unittest.TestCase):
    def setUp(self):
        self.schema = FormalSchema(
            {"t"}, {"t": {"id", "k", "v"}}, {"t": {"id"}}, [], {},
            lower_case_table_names=1,
        )
        self.meta = MySQLCatalog(
            "STRICT_TRANS_TABLES,ONLY_FULL_GROUP_BY",
            (("T", "PRIMARY", "id", "", None), ("T", "idx", "k", "", None)),
            (), frozenset(),
        )

    def check(self, sql, meta=None):
        return validate(sql, self.schema, dialect="mysql", mysql_catalog=meta)

    def codes(self, sql, meta=None):
        return {err.error_type for err in self.check(sql, meta).errors}

    def test_nonempty_projection(self):
        for q in ["SELECT ", "SELECT /* omitted */", "SELECT (SELECT )",
                  "SELECT 1 UNION SELECT", "SELECT FROM t"]:
            with self.subTest(q=q):
                self.assertIn("SYNTAX_ERROR", self.codes(q))
        for q in ["SELECT '*'", "SELECT * FROM t", "SELECT 1 FROM DUAL",
                  "SELECT COUNT(*) FROM dual", "SELECT (SELECT 1) FROM DUAL",
                  "SELECT 1 WHERE EXISTS (SELECT * FROM DUAL)"]:
            with self.subTest(q=q):
                self.assertFalse(self.codes(q))

    def test_dummy_source_has_no_columns(self):
        for q in ["SELECT *", "SELECT * FROM DUAL", "SELECT * FROM (SELECT *) x"]:
            self.assertIn("MYSQL_NO_TABLES", self.codes(q))
        for table in ["db.dual", "`dual`", "dual AS d"]:
            self.assertIn("TABLE_NOT_FOUND", self.codes("SELECT 1 FROM " + table))
        self.assertIn("COLUMN_NOT_FOUND", self.codes("SELECT bogus FROM DUAL"))
        self.assertIn("TABLE_NOT_FOUND", self.codes("SELECT (SELECT 1 FROM missing) FROM dual"))

    def test_absent_function_requires_complete_evidence(self):
        for q in ["SELECT strftime('%Y', v) FROM t", "SELECT DIVIDE(v, k) FROM t"]:
            self.assertFalse(self.codes(q))
            self.assertFalse(self.codes(q, MySQLCatalog("")))
            installed = MySQLCatalog("", functions=frozenset({"StrFTime", "divide"}))
            self.assertFalse(self.codes(q, installed))
            result = self.check(q, self.meta)
            self.assertEqual([e.error_type for e in result.errors], ["MYSQL_UNKNOWN_FUNCTION"])
            self.assertTrue(result.errors[0].context["diagnostic_only"])
            self.assertIsNone(result.errors[0].fix_action)
            self.assertFalse(result.warnings)

    def test_do_not_infer_absence_from_text_or_other_namespaces(self):
        for q in [
            "SELECT 'DIVIDE(1,2)'", "SELECT 1 /* STRFTIME('x') */",
            "SELECT `DIVIDE`(1,2)", "SELECT other.strftime('%Y', v) FROM t",
            "SELECT DATE_FORMAT(v, '%Y') FROM t", "SELECT unknown_routine(1)",
        ]:
            with self.subTest(q=q):
                self.assertNotIn("MYSQL_UNKNOWN_FUNCTION", self.codes(q, self.meta))

    def test_group_metadata_cannot_modify_caller_or_cached_profile(self):
        sql = "SELECT t.v, COUNT(*) FROM t GROUP BY t.k"
        self.assertIn("GROUP_BY_INCONSISTENCY", self.codes(sql))
        self.assertFalse(self.codes(sql, self.meta))
        self.assertIn("GROUP_BY_INCONSISTENCY", self.codes(sql))
        self.assertEqual(self.schema.grouping_keys, {})
        self.assertFalse(load_dialect_config("mysql").structural_rules["only_full_group_by"])
        q = "SELECT t.v, COUNT(*) FROM t"
        self.assertIn("MYSQL_GROUP_INPUT", self.codes(q, self.meta))
        self.assertNotIn("MYSQL_GROUP_INPUT", self.codes(q, MySQLCatalog("", self.meta.indexes, ())))

    def test_partial_catalog_does_not_upgrade_missing_keys(self):
        q = "SELECT t.v, COUNT(*) FROM t GROUP BY t.k"
        partial = MySQLCatalog(self.meta.sql_mode, self.meta.indexes)
        self.assertIn("GROUP_BY_INCONSISTENCY", self.codes(q, partial))
        with self.assertRaises(ValueError):
            validate(q, self.schema, dialect="sqlite", mysql_catalog=self.meta)

    def test_snapshot_is_explicit_and_reads_no_predictions(self):
        con = MagicMock()
        c = con.cursor.return_value.__enter__.return_value
        c.fetchone.return_value = ("app", "ONLY_FULL_GROUP_BY")
        c.fetchall.side_effect = [[], [], [], [], [("divide",)], [("my_udf",)]]
        self.assertIsNone(MySQLCatalog.from_connection(con).functions)
        self.assertEqual(c.execute.call_count, 3)
        meta = MySQLCatalog.from_connection(con, include_functions=True)
        self.assertEqual(meta.functions, {"divide", "my_udf"})
        self.assertFalse(self.codes("SELECT DIVIDE(1,2)", meta))
        c.fetchone.return_value = (None, "")
        with self.assertRaises(ValueError):
            MySQLCatalog.from_connection(con)
