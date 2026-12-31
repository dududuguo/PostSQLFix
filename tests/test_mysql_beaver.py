import unittest
from unittest.mock import Mock

from postsqlfix.core.cqs import FormalSchema
from postsqlfix.diagnostics.dialect.loader import load_dialect_config
from postsqlfix.repair.frame import check_frame
from postsqlfix.repair.repair_context import RepairContext
from postsqlfix.repair.repair_orchestrator import RepairOrchestrator
from postsqlfix.validation.mysql_rules import apply_mysql_edits
from postsqlfix.validation.validator import HierarchicalValidator


class BeaverRules(unittest.TestCase):
    def setUp(self):
        self.schema = FormalSchema({"t"}, {"t": {"a", "b", "rank"}}, {}, [], {})
        self.validator = HierarchicalValidator(self.schema, "mysql")

    def edits(self, sql):
        issues = self.validator.validate_sql(sql).errors
        return apply_mysql_edits(sql, issues)

    def test_quote_only_alias_and_unqualified_reference(self):
        sql = "SELECT RANK() OVER (ORDER BY a) AS Rank, 'Rank', t.rank FROM t ORDER BY Rank /* Rank */"
        fixed = sql.replace("AS Rank", "AS `Rank`").replace("BY Rank", "BY `Rank`")
        self.assertEqual(self.edits(sql), fixed)
        self.assertIsNone(self.edits(fixed))
        self.assertIsNone(self.edits("SELECT SUM(a) OVER (ORDER BY b RANGE CURRENT ROW) FROM t"))

    def test_union_order_needs_unique_export(self):
        sql = "SELECT a FROM t UNION ALL SELECT b FROM t ORDER BY t.a DESC LIMIT 1"
        good = sql.replace("t.a", "a")
        self.assertEqual(self.edits(sql), good)
        self.assertIsNone(self.edits(sql.replace("SELECT a", "SELECT a AS value_a")))
        self.assertIsNone(self.edits(sql.replace("SELECT a", "SELECT *")))
        errors = self.validator.validate_sql(sql).errors
        self.assertEqual([e.error_type for e in errors], ["MYSQL_SET_ORDER"])
        for changed in (
            good.replace("ALL ", ""),
            good.replace("DESC", "ASC"),
            good.replace("1", "2"),
        ):
            self.assertTrue(
                check_frame(
                    sql, changed, "mysql", errors, allow_restructure=True, certified_lift=False
                )
            )

    def test_statistical_conventions_are_opt_in(self):
        sql = "SELECT VAR(a), RANGE(t.b) FROM t"
        self.assertIsNone(self.edits(sql))
        self.validator = HierarchicalValidator(
            self.schema, "mysql", dialect_config=load_dialect_config("mysql", profile="beaver")
        )
        self.assertEqual(self.edits(sql), "SELECT VARIANCE(a), (MAX(t.b) - MIN(t.b)) FROM t")
        self.assertEqual(
            self.edits("SELECT VARIANCE_POP(a), VARIANCE_SAMP(b) FROM t"),
            "SELECT VAR_POP(a), VAR_SAMP(b) FROM t",
        )
        for other in ("RANGE(RAND())", "RANGE(a) OVER (ORDER BY b)", "util.VAR(a)"):
            self.assertIsNone(self.edits(f"SELECT {other} FROM t"))

    def test_unsupported_forms_are_not_silently_rewritten(self):
        for sql, kind in [
            ("SELECT t.a FROM t FULL OUTER JOIN t y ON t.a=y.a", "MYSQL_FULL_JOIN"),
            ("SELECT a FROM t WHERE a IN (SELECT b FROM t LIMIT 1)", "MYSQL_LIMIT_MEMBERSHIP"),
        ]:
            self.assertIn(kind, {e.error_type for e in self.validator.validate_sql(sql).errors})
            self.assertIsNone(self.edits(sql))

    def test_verified_direct_fix(self):
        sql = "SELECT ROW_NUMBER() OVER (ORDER BY b) AS row_number FROM t"
        fixed = sql.replace("AS row_number", "AS `row_number`")
        db, llm = Mock(), Mock()
        db.execute.return_value = ([(1,)], None)
        ctx = RepairContext("number rows", sql, "dw", self.schema, execution_error="1064")
        loop = RepairOrchestrator(db, "mysql", llm_client=llm)
        self.assertEqual(loop.repair(ctx).current_sql, fixed)
        db.execute.assert_called_once_with(fixed)
        llm.fix_sql.assert_not_called()
        self.assertEqual(len(loop.monitor.resolved), 1)

    def test_grouped_input_to_window_is_legal(self):
        sql = "SELECT b, AVG(COUNT(a)) OVER (PARTITION BY b) FROM t GROUP BY b"
        self.assertFalse(self.validator.validate_sql(sql).errors)
        for bad in (
            sql.replace(" OVER (PARTITION BY b)", ""),
            sql.replace("COUNT(a)", "COUNT(MAX(a))"),
        ):
            self.assertIn(
                "NESTED_AGGREGATE_FUNCTION",
                {e.error_type for e in self.validator.validate_sql(bad).errors},
            )

    def test_union_uses_explicit_source_alias(self):
        sql = "SELECT t.a AS label FROM t UNION ALL SELECT b FROM t ORDER BY t.a"
        self.assertEqual(self.edits(sql), sql.replace("BY t.a", "BY `label`"))
        self.assertIsNone(self.edits(sql.replace("t.a AS", "MAX(t.a) AS")))
