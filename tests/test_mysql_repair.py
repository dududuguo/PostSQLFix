import io
import unittest
from contextlib import redirect_stdout
from unittest.mock import Mock

from postsqlfix.core.cqs import FormalSchema
from postsqlfix.core.sql_parser import SQLParser
from postsqlfix.repair.frame import check_frame
from postsqlfix.repair.repair_context import RepairContext
from postsqlfix.repair.repair_executor import MySQLExecutor
from postsqlfix.repair.repair_orchestrator import RepairOrchestrator
from postsqlfix.temporal.repair_monitor import TemporalRepairMonitor
from postsqlfix.validation.validator import HierarchicalValidator


class MySQLRepairTests(unittest.TestCase):
    def setUp(self):
        columns = {"t": {"a", "b"}, "u": {"id", "c"}}
        self.schema = FormalSchema(
            set(columns),
            columns,
            {"t": {"a"}},
            [],
            {(t, c): "int" for t in columns for c in columns[t]},
        )
        self.validator = HierarchicalValidator(self.schema, "mysql")

    def errors(self, sql):
        return {e.error_type for e in self.validator.validate_sql(sql).errors}

    def test_recursive_anchor_exports_and_termination_filter(self):
        good = (
            "WITH RECURSIVE c(n) AS (SELECT 1 UNION ALL "
            "SELECT c.n+1 FROM c WHERE n<5) SELECT n FROM c"
        )
        self.assertFalse(self.errors(good))
        original = good.replace("c.n+1", "c.bad+1")
        issues = self.validator.validate_sql(original).errors
        self.assertEqual([e.target for e in issues], ["c.bad"])
        for candidate in (good, good.replace("n<5", "n<6"), good.replace(" WHERE n<5", "")):
            reasons = check_frame(
                original, candidate, "mysql", issues, allow_restructure=True, certified_lift=False
            )
            self.assertEqual(bool(reasons), candidate != good)

    def test_recursive_arity_fix_preserves_union_all(self):
        good = "WITH RECURSIVE c(n) AS (SELECT 1 UNION ALL SELECT n+1 FROM c WHERE n<5) SELECT n FROM c"
        original = good.replace("c(n)", "c(n,m)")
        issues = self.validator.validate_sql(original).errors
        self.assertEqual([e.error_type for e in issues], ["CTE_COLUMN_ALIAS_MISMATCH"])
        for candidate in (good, good.replace("UNION ALL", "UNION")):
            reasons = check_frame(
                original, candidate, "mysql", issues, allow_restructure=True, certified_lift=False
            )
            self.assertEqual(bool(reasons), candidate != good)

    def test_duplicate_cte_before_dictionary_collapse(self):
        sql = "WITH c AS (SELECT a FROM t), c AS (SELECT b FROM t) SELECT b FROM c"
        self.assertIn("CTE_NAME_CONFLICT", self.errors(sql))

    def test_nested_depth_counts_longest_branch(self):
        inner = "SELECT a FROM (" * 24 + "SELECT a FROM t" + ") q" * 24
        result = self.validator.validate_sql(inner)
        self.assertFalse(result.errors)
        self.assertTrue(any("(24)" in w.message for w in result.warnings))

    def test_shared_wildcard_exports_and_repeated_cte_use(self):
        defs = ["c0 AS (SELECT * FROM t)"]
        for i in range(1, 41):
            defs.append(f"c{i} AS (SELECT * FROM c{i - 1} UNION ALL SELECT * FROM c{i - 1})")
        sql = "WITH " + ", ".join(defs) + " SELECT c40.b FROM c40"
        self.assertFalse(self.errors(sql))
        self.assertIn("COLUMN_NOT_FOUND", self.errors(sql.replace("c40.b", "c40.bad")))

    def test_long_boolean_chain_retains_final_predicate(self):
        original = "SELECT t.bad FROM t WHERE " + " AND ".join(f"t.b={i}" for i in range(1100))
        fixed = original.replace("t.bad", "t.a")
        issues = self.validator.validate_sql(original).errors
        self.assertEqual([e.target for e in issues], ["t.bad"])
        monitor = TemporalRepairMonitor(original, issues, "mysql")
        self.assertEqual(len(monitor.initial_state.where_predicates), 1100)
        for candidate in (fixed, fixed.replace("b=1099", "b=0")):
            reasons = check_frame(
                original, candidate, "mysql", issues, allow_restructure=False, certified_lift=False
            )
            self.assertEqual(bool(reasons), candidate != fixed)

    def test_analysis_limit_never_triggers_repair_or_acceptance(self):
        deep = "SELECT a FROM (" * 300 + "SELECT a FROM t" + ") q" * 300
        self.assertEqual(self.errors(deep), {"ANALYSIS_DEPTH_LIMIT"})
        executor, llm = Mock(), Mock()
        loop = RepairOrchestrator(executor, "mysql", llm_client=llm)
        ctx = RepairContext("q", deep, "db", self.schema, dialect="mysql", execution_error="failed")
        self.assertEqual(loop.repair(ctx).current_sql, deep)
        llm.fix_sql.assert_not_called()
        sql = "SELECT t.bad FROM t"
        loop = RepairOrchestrator(executor, "mysql", llm_client=llm)
        valid, _ = loop._verify_repair_candidate(
            sql, deep, self.validator.validate_sql(sql).errors, SQLParser("mysql"), self.validator
        )
        self.assertFalse(valid)
        self.assertFalse(loop.monitor.resolved)
        executor.execute.assert_not_called()

    def test_aliases_only_visible_in_lexical_scope(self):
        self.assertFalse(self.errors("SELECT 1 FROM t WHERE EXISTS (SELECT t.b)"))
        self.assertFalse(self.errors("SELECT a FROM t WHERE EXISTS (SELECT c FROM u WHERE c=b)"))
        for sql in (
            "SELECT a FROM t WHERE EXISTS (SELECT 1 FROM u WHERE x.a=c) AND EXISTS (SELECT 1 FROM t x)",
            "WITH c AS (SELECT a FROM t) SELECT c.a FROM u",
            "SELECT z.a FROM t x JOIN (SELECT x.a FROM u) z ON z.a=x.a",
            "SELECT bad.* FROM t",
        ):
            with self.subTest(sql=sql):
                self.assertIn("TABLE_NOT_IN_FROM", self.errors(sql))

    def test_duplicate_alias_is_diagnostic_even_inside_cte(self):
        for sql in (
            "SELECT x.a FROM t x JOIN t x ON x.a=x.b",
            "WITH q AS (SELECT x.a FROM t x JOIN t x ON x.a=x.b) SELECT * FROM q",
        ):
            self.assertIn("DUPLICATE_ALIAS", self.errors(sql))

    def test_table_case_follows_mysql_server(self):
        self.assertIn("TABLE_NOT_FOUND", self.errors("SELECT T.A FROM T"))
        for mode in (1, 2):
            self.schema.lower_case_table_names = mode
            self.assertFalse(self.errors("SELECT t.A FROM T ORDER BY t.A"))
            self.assertIn("DUPLICATE_ALIAS", self.errors("SELECT 1 FROM t x JOIN u X ON x.a=X.id"))

    def test_join_predicate_visibility_and_using(self):
        sql = "SELECT x.a FROM t x JOIN u y ON z.a=y.id JOIN t z ON x.a=z.a"
        self.assertIn("JOIN_SOURCE_NOT_VISIBLE", self.errors(sql))
        self.schema.lower_case_table_names = 1
        self.assertIn("JOIN_SOURCE_NOT_VISIBLE", self.errors(sql.replace("z.a=y", "Z.a=y")))
        self.assertFalse(self.errors("SELECT a FROM t x JOIN t y USING(a)"))
        self.assertFalse(self.errors("SELECT x.a FROM t x JOIN u y ON x.a=y.c"))

    def test_exported_columns_and_output_aliases(self):
        self.assertFalse(self.errors("SELECT q.A FROM (SELECT * FROM t) q"))
        self.assertFalse(self.errors("WITH q(v) AS (SELECT a FROM t) SELECT q.v FROM q"))
        self.assertIn(
            "COLUMN_NOT_FOUND", self.errors("WITH q(v) AS (SELECT a FROM t) SELECT q.a FROM q")
        )
        self.assertIn("COLUMN_NOT_FOUND", self.errors("SELECT q.a FROM (SELECT a AS v FROM t) q"))
        self.assertFalse(self.errors("SELECT a AS v FROM t ORDER BY v"))
        self.assertIn("COLUMN_NOT_FOUND", self.errors("SELECT a AS v FROM t WHERE v=1"))

    def test_composite_key_requires_all_columns(self):
        sql = "SELECT a,b,COUNT(*) FROM t GROUP BY a"
        self.assertFalse(self.errors(sql))
        self.schema.primary_keys["t"].add("b")
        self.assertIn("GROUP_BY_INCONSISTENCY", self.errors(sql))

    def test_group_by_checks_inputs_and_not_output_labels(self):
        sql = "SELECT t.b AS label, SUM(u.id) FROM t JOIN u ON t.a=u.id GROUP BY t.b"
        self.assertFalse(self.errors(sql))
        self.assertFalse(self.errors(sql.replace("GROUP BY t.b", "GROUP BY label")))
        self.assertIn(
            "GROUP_BY_INCONSISTENCY", self.errors(sql.replace("GROUP BY t.b", "GROUP BY u.c"))
        )

    def test_set_arity_and_division_warning(self):
        sql = "WITH q AS (SELECT a,b FROM t) SELECT a,b FROM q UNION ALL SELECT NULL, 1, NULL"
        self.assertIn("SET_ARITY_MISMATCH", self.errors(sql))
        self.assertFalse(self.errors(sql.removesuffix(", NULL")))
        result = self.validator.validate_sql("SELECT a/b FROM t")
        self.assertFalse(result.errors)
        self.assertIn("DIVISION_BY_ZERO_RISK", {w.error_type for w in result.warnings})

    def test_nested_with_and_set_exports(self):
        sql = (
            "WITH q AS (WITH inner_cte AS (SELECT a FROM t) SELECT a FROM inner_cte), "
            "r AS (WITH inner_cte AS (SELECT c FROM u) SELECT c FROM inner_cte), "
            "both_rows AS (SELECT a FROM q UNION ALL SELECT c FROM r) SELECT a FROM both_rows"
        )
        self.assertFalse(self.errors(sql))
        self.assertIn("TABLE_NOT_FOUND", self.errors(sql.replace("FROM u", "FROM missing")))
        self.assertIn(
            "COLUMN_NOT_FOUND", self.errors(sql.replace("SELECT c FROM u", "SELECT bad FROM u"))
        )

    def test_case_insensitive_qualified_wildcard(self):
        self.schema.lower_case_table_names = 1
        self.assertFalse(self.errors("SELECT z.a FROM (SELECT T.*, 1 AS v FROM T) z"))
        sql = (
            "WITH q AS (SELECT a FROM t), r AS (SELECT c FROM u) "
            "SELECT * FROM (SELECT * FROM q UNION ALL SELECT * FROM r) z ORDER BY a"
        )
        self.assertFalse(self.errors(sql))
        self.assertIn("COLUMN_NOT_FOUND", self.errors(sql.replace("ORDER BY a", "ORDER BY c")))

    def test_repairs_are_local_to_the_reported_scope(self):
        pairs = [
            (
                "SELECT x.a FROM t x WHERE EXISTS (SELECT x.a FROM u x)",
                "SELECT x.a FROM t x WHERE EXISTS (SELECT x.c FROM u x)",
                "SELECT x.b FROM t x WHERE EXISTS (SELECT x.c FROM u x)",
            ),
            ("SELECT bad.a FROM t", "SELECT t.a FROM t", "SELECT 1 FROM t"),
            (
                "SELECT x.a FROM t x JOIN u x ON x.a=x.id",
                "SELECT x.a FROM t x JOIN u y ON x.a=y.id",
                "SELECT x.a FROM t x JOIN u y ON x.b=y.id",
            ),
        ]
        for original, good, bad in pairs:
            with self.subTest(sql=original):
                errors = self.validator.validate_sql(original).errors
                self.assertTrue(errors)
                self.assertFalse(self.errors(good))
                for candidate in (good, bad):
                    reasons = check_frame(
                        original,
                        candidate,
                        "mysql",
                        errors,
                        allow_restructure=False,
                        certified_lift=False,
                    )
                    self.assertEqual(bool(reasons), candidate == bad, reasons)

    def test_binding_repair_checks_entire_frame_before_execution(self):
        original = "SELECT SUM(t.bad) FROM t JOIN u ON u.id=t.a WHERE t.b=5 LIMIT 1"
        fixed = original.replace("t.bad", "t.a")
        variants = [
            fixed.replace("=5", "=6"),
            fixed.replace("SUM", "AVG"),
            fixed.replace("u.id", "u.c"),
            fixed.replace("LIMIT 1", "LIMIT 2"),
            fixed + "; SELECT 0",
            fixed,
        ]
        proposer = Mock()
        proposer.fix_sql.side_effect = variants
        executor = Mock()
        executor.execute.return_value = ([(1,)], None)
        ctx = RepairContext(
            "sum",
            original,
            "db",
            self.schema,
            dialect="mysql",
            execution_error="Error executing SQL: unknown column t.bad",
        )
        with redirect_stdout(io.StringIO()):
            loop = RepairOrchestrator(
                executor, "mysql", llm_client=proposer, max_candidates_per_state=len(variants)
            )
            loop.repair(ctx)
        self.assertEqual(ctx.current_sql, fixed)
        self.assertEqual(proposer.fix_sql.call_count, len(variants))
        executor.execute.assert_called_once_with(fixed)

    def test_cte_empty_and_null_results(self):
        db = MySQLExecutor({})
        db.conn = Mock()
        cursor = db.conn.cursor.return_value
        cursor.__enter__ = Mock(return_value=cursor)
        cursor.__exit__ = Mock(return_value=False)
        cursor.fetchall.side_effect = [[], [(None,)]]
        sql = "WITH q AS (SELECT NULL AS c) SELECT c FROM q"
        self.assertEqual(db.execute(sql), (None, "No result returned"))
        self.assertEqual(db.execute(sql), ([(None,)], None))
        for invalid in ["SELECT 1; SELECT 2", "DELETE FROM t", "SELECT a INTO @x FROM t"]:
            self.assertIn("PARSE_ERROR", self.errors(invalid))
            self.assertIsNotNone(db.execute(invalid)[1])
        self.assertEqual(db.conn.cursor.call_count, 2)

    def test_compact_schema_preserves_column_types_and_keys(self):
        text = RepairOrchestrator._format_schema(self.schema, compact=True)
        self.assertIn("a (PK): int", text)
        self.assertIn("c: int", text)
        self.assertLess(len(text), len(RepairOrchestrator._format_schema(self.schema)))
