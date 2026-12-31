import unittest

from postsqlfix.core.cqs import FormalSchema
from postsqlfix.diagnostics.dialect.loader import load_dialect_config
from postsqlfix.repair.frame import check_frame
from postsqlfix.temporal.identity import violation_key
from postsqlfix.validation.mysql_rules import apply_mysql_edits
from postsqlfix.validation.validator import HierarchicalValidator


class MySQLBlockTests(unittest.TestCase):
    def setUp(self):
        self.schema = FormalSchema({"t"}, {"t": {"a", "b", "id"}}, {}, [], {})
        self.schema.grouping_keys = {"t": [{"id"}]}
        config = load_dialect_config("mysql", profile="beaver")
        self.v = HierarchicalValidator(self.schema, "mysql", dialect_config=config)

    def errors(self, sql):
        return self.v.validate_sql(sql).errors

    def test_mysql8_failures(self):
        cases = [
            ("SELECT COUNT(*) FROM t GROUP BY ROLLUP(YEAR(a))", "MYSQL_ROLLUP_SYNTAX"),
            ("SELECT EXP(AVG(a)) OVER () FROM t", "MYSQL_SCALAR_OVER"),
            ("SELECT AVG(STDDEV(a)) FROM t", "MYSQL_NESTED_AGGREGATE"),
            ("SELECT a,SUM(b) FROM t WHERE a>3", "MYSQL_GROUP_INPUT"),
            ("SELECT COUNT(DISTINCT a) OVER () FROM t", "MYSQL_WINDOW_DISTINCT"),
            ("SELECT SUM(DISTINCT a) OVER () FROM t", "MYSQL_WINDOW_DISTINCT"),
            ("SELECT AVG(DISTINCT a) OVER () FROM t", "MYSQL_WINDOW_DISTINCT"),
            ("SELECT a FROM t WHERE ROW_NUMBER() OVER() = 1", "MYSQL_WINDOW_LOCATION"),
            ("SELECT a FROM t GROUP BY a HAVING ROW_NUMBER() OVER() = 1", "MYSQL_WINDOW_LOCATION"),
            ("SELECT MAX(SUM(a) OVER ()) OVER () FROM t", "MYSQL_WINDOW_NESTED"),
            ("SELECT SUM(ROW_NUMBER() OVER()) FROM t", "MYSQL_WINDOW_NESTED"),
            ("SELECT SUM(a) OVER (ORDER BY MAX(b) OVER()) FROM t", "MYSQL_WINDOW_NESTED"),
            ("SELECT SUM(b) OVER() AS z FROM t HAVING z>0", "MYSQL_WINDOW_ALIAS"),
            ("SELECT a FROM t WHERE SUM(b)>0", "MYSQL_AGGREGATE_LOCATION"),
            ("SELECT AVG(a) AS z FROM t GROUP BY z", "MYSQL_GROUP_ALIAS"),
            ("SELECT VARIANCE(AVG(a)) FROM t", "MYSQL_NESTED_AGGREGATE"),
            ("SELECT a, SUM(b) FROM t", "MYSQL_GROUP_INPUT"),
            ("SELECT a, AVG(COUNT(*)) OVER () FROM t", "MYSQL_GROUP_INPUT"),
            ("SELECT a FROM t GROUP BY a ORDER BY SUM(b) OVER ()", "MYSQL_GROUP_INPUT"),
            ("SELECT (SELECT a,b FROM t LIMIT 1) AS x", "MYSQL_SCALAR_ARITY"),
        ]
        for sql, kind in cases:
            with self.subTest(sql=sql):
                errors = self.errors(sql)
                self.assertIn(kind, {e.error_type for e in errors})
                self.assertIsNone(apply_mysql_edits(sql, errors))
                self.assertNotIn(
                    "MANUAL FIX", next(e for e in errors if e.error_type == kind).to_prompt()
                )

    def test_rollup_exact_scope(self):
        sql = "SELECT COUNT(*) FROM t WHERE b>1 GROUP BY ROLLUP(t.a, b) HAVING COUNT(*)>1"
        fixed = sql.replace("ROLLUP(t.a, b)", "t.a, b WITH ROLLUP")
        self.assertEqual(apply_mysql_edits(sql, self.errors(sql)), fixed)
        self.assertFalse(self.errors(fixed))
        default = HierarchicalValidator(self.schema, "mysql").validate_sql(sql).errors
        self.assertIsNone(apply_mysql_edits(sql, default))
        expr = sql.replace("t.a, b", "a+1")
        self.assertTrue(self.errors(expr))
        self.assertIsNone(apply_mysql_edits(expr, self.errors(expr)))
        for candidate in (fixed.replace("t.a, b", "b, t.a"), fixed.replace(" WHERE b>1", "")):
            self.assertTrue(
                check_frame(
                    sql,
                    candidate,
                    "mysql",
                    self.errors(sql),
                    allow_restructure=True,
                    certified_lift=False,
                )
            )

    def test_no_arbitrary_projection_on_diagnostic(self):
        for sql in ("SELECT EXP(AVG(a)) OVER () FROM t", "SELECT a,b FROM t GROUP BY a"):
            self.assertTrue(
                check_frame(
                    sql,
                    "SELECT 1 FROM t",
                    "mysql",
                    self.errors(sql),
                    allow_restructure=True,
                    certified_lift=False,
                )
            )

    def test_group_edit_does_not_authorize_extra_join(self):
        sql = "SELECT a,b FROM t GROUP BY a"
        self.assertTrue(
            check_frame(
                sql,
                "SELECT a,b FROM t CROSS JOIN t t2 GROUP BY a,b",
                "mysql",
                self.errors(sql),
                allow_restructure=True,
                certified_lift=False,
            )
        )
        self.assertFalse(
            check_frame(
                sql,
                sql + ",b",
                "mysql",
                self.errors(sql),
                allow_restructure=True,
                certified_lift=False,
            )
        )

    def test_legal_evaluation_order(self):
        for sql in [
            "SELECT COUNT(*) FROM t GROUP BY a WITH ROLLUP",
            "SELECT EXP(AVG(a) OVER ()) FROM t",
            "SELECT AVG(STDDEV(a)) OVER () FROM t GROUP BY b",
            "SELECT b, COUNT(*) FROM t WHERE id=1",
            "SELECT b, COUNT(*) FROM t WHERE id IN (1)",
            "SELECT MAX(DISTINCT a) OVER () FROM t",
            "SELECT COUNT(DISTINCT a), SUM(b) FROM t",
            "SELECT a, SUM(b) OVER () FROM t",
            "SELECT a, AVG(COUNT(*)) OVER (ORDER BY SUM(b)) FROM t GROUP BY a",
            "SELECT AVG(COUNT(DISTINCT a)) OVER () FROM t",
            "SELECT ANY_VALUE(a),SUM(b) FROM t",
            "SELECT a, SUM(b) FROM t WHERE a=1",
            "SELECT a FROM t GROUP BY a ORDER BY SUM(a) OVER ()",
            "SELECT id, SUM(b) OVER () FROM t GROUP BY id",
            "SELECT a FROM t WHERE a > (SELECT AVG(b) FROM t)",
            "SELECT SUM(b) OVER () AS z FROM t ORDER BY z",
            "WITH q AS (SELECT ROW_NUMBER() OVER () AS n FROM t) SELECT n FROM q WHERE n=1",
            "SELECT a FROM t ORDER BY ROW_NUMBER() OVER (ORDER BY b)",
        ]:
            with self.subTest(sql=sql):
                self.assertFalse(self.errors(sql))

    def test_implicit_group_is_profile_specific(self):
        self.assertFalse(load_dialect_config("mysql").structural_rules["only_full_group_by"])
        self.assertTrue(self.v.dialect_config.structural_rules["only_full_group_by"])

    def test_group_dependency_keeps_source_roles_distinct(self):
        q = "SELECT y.b, COUNT(*) FROM t x JOIN t y ON x.a=y.id GROUP BY x.id"
        self.assertFalse(self.errors(q))
        self.assertIn(
            "GROUP_BY_INCONSISTENCY",
            {e.error_type for e in self.errors(q.replace("x.a=y.id", "x.a=y.a"))},
        )
        self.assertIn(
            "MYSQL_GROUP_INPUT",
            {e.error_type for e in self.errors(q.replace(" GROUP BY x.id", " WHERE x.a>0"))},
        )
        self.assertFalse(self.errors(q.replace(" GROUP BY x.id", " WHERE x.id=1")))

    def test_conservative_dependencies(self):
        q = "SELECT b, COUNT(*) FROM t WHERE id=1 OR id=2"
        from postsqlfix.core.sql_parser import parse_mysql_query
        from postsqlfix.validation.mysql_grouping import group_inputs

        self.assertFalse(group_inputs(parse_mysql_query(q), self.schema)[1])
        self.assertIsNone(
            group_inputs(
                parse_mysql_query("SELECT y.b FROM t x LEFT JOIN t y ON x.a=y.id GROUP BY x.id"),
                self.schema,
            )
        )

    def test_scope_and_binding_frame(self):
        branch = "SELECT COUNT(DISTINCT a) OVER () FROM t"
        errors = self.errors(branch + " UNION ALL " + branch)
        self.assertEqual(
            len({violation_key(e) for e in errors if e.error_type == "MYSQL_WINDOW_DISTINCT"}), 2
        )
        for sql, candidate in [
            (branch, branch.replace("DISTINCT ", "")),
            ("SELECT bad, a FROM t WHERE SUM(b)>1", "SELECT id, b FROM t WHERE SUM(b)>1"),
        ]:
            self.assertTrue(
                check_frame(
                    sql,
                    candidate,
                    "mysql",
                    self.errors(sql),
                    allow_restructure=True,
                    certified_lift=False,
                )
            )
