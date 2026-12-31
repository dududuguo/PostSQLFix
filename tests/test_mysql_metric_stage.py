import copy
import unittest

import test_mysql_close as fixture

from postsqlfix.diagnostics.dialect.loader import load_dialect_config
from postsqlfix.repair.frame import check_frame
from postsqlfix.repair.mysql_metric_stage import plan

CODE = "Error executing SQL: 1111 (HY000): Invalid use of group function"
REPORT = "SELECT t.a, AVG(MAX(t.c)-MIN(t.c)) AS spread FROM t WHERE t.b>0 GROUP BY t.a"
SCALAR = "SELECT u.amount FROM u WHERE u.amount > (SELECT AVG(COUNT(t.b)) FROM t GROUP BY t.a)"


class GroupMetricTest(unittest.TestCase):
    def setUp(self):
        self.s = fixture.MySQLClosingTest()
        self.s.setUp()
        self.addCleanup(self.s.doCleanups)

    def offer(self, q):
        return plan(q, self.s.errors(q), self.s.schema, self.s.cfg)

    def frame(self, before, after, rule, issues=None):
        return check_frame(
            before,
            after,
            "mysql",
            self.s.errors(before) if issues is None else issues,
            allow_restructure=True,
            certified_lift=False,
            terminal=True,
            schema=self.s.schema,
            closing=(rule, self.s.cfg),
        )

    def test_closed_group_operands(self):
        for arg in (
            "MAX(t.c)-MIN(t.c)",
            "SUM(t.b)/NULLIF(COUNT(t.c),0)",
            "COUNT(DISTINCT t.b)+SUM(t.c)",
            "LN(CASE WHEN COUNT(t.c)>0 THEN COUNT(t.c) ELSE 1 END)",
            "STDDEV(t.c)",
            "CAST(VAR_POP(t.c) AS DECIMAL(10,2))",
        ):
            q = REPORT.replace("MAX(t.c)-MIN(t.c)", arg)
            with self.subTest(arg=arg):
                rule, draft = self.offer(q)
                self.assertEqual(rule, "metric_window")
                self.assertEqual(draft, q.replace(" AS spread", " OVER () AS spread"))
                self.assertFalse(self.s.errors(draft))
                self.assertFalse(self.frame(q, draft, rule))

    def test_multi_insertion_and_preexisting_window(self):
        q = (
            "SELECT t.a, MAX(VAR_POP(t.b)) AS hi, MIN(VAR_SAMP(t.c)) AS lo, "
            "DENSE_RANK() OVER (ORDER BY t.a) AS pos FROM t GROUP BY t.a"
        )
        rule, draft = self.offer(q)
        self.assertEqual(
            draft, q.replace(" AS hi", " OVER () AS hi").replace(" AS lo", " OVER () AS lo")
        )
        self.assertFalse(self.frame(q, draft, rule))
        for bad in (
            draft.replace("VAR_POP", "VAR_SAMP"),
            draft.replace("hi", "high"),
            draft.replace(" OVER ()", "", 1),
            draft.replace("ORDER BY t.a", "ORDER BY t.b"),
        ):
            self.assertTrue(self.frame(q, bad, rule))

    def test_group_consumer_and_unchanged_siblings(self):
        q = "WITH g AS (" + REPORT + ") SELECT g.a, g.spread FROM g ORDER BY g.a LIMIT 2"
        rule, changed = self.offer(q)
        self.assertEqual(changed, q.replace(" AS spread", " OVER () AS spread"))
        self.assertFalse(self.frame(q, changed, rule))
        self.assertTrue(self.frame(q, changed.replace("LIMIT 2", "LIMIT 3"), rule))

    def test_scalar_is_reduced_once(self):
        for q in (SCALAR, "SELECT (SELECT AVG(COUNT(*)) FROM t GROUP BY t.a) AS mean_n"):
            rule, draft = self.offer(q)
            self.assertEqual(rule, "metric_scalar")
            self.assertIn("AVG(`_pf_groups`.`_pf_group_value`)", draft)
            self.assertNotIn(" OVER ", draft)
            self.assertFalse(self.s.errors(draft))
            self.assertFalse(self.frame(q, draft, rule))
            for bad in (
                draft.replace("_pf_groups", "other"),
                draft.replace("GROUP BY t.a", "GROUP BY t.b"),
                draft.replace("AVG(", "MAX("),
                draft.replace("COUNT(", "SUM("),
            ):
                self.assertTrue(self.frame(q, bad, rule))
            self.assertTrue(self.frame(q, draft, "metric_window"))

    def test_implicit_group_only_in_a_scalar_subquery(self):
        for q in (
            SCALAR.replace(" GROUP BY t.a", ""),
            "SELECT (SELECT MAX(SUM(t.b)) FROM t WHERE t.a>0) AS highest",
            "SELECT (SELECT COUNT(COUNT(*)) FROM t WHERE 1=0) AS n",
        ):
            rule, draft = self.offer(q)
            self.assertEqual(rule, "metric_scalar")
            self.assertNotIn("GROUP BY", draft)
            self.assertNotIn(" OVER ", draft)
            self.assertFalse(self.frame(q, draft, rule))
            self.assertTrue(self.frame(q, draft.replace("FROM t", "FROM t GROUP BY t.a"), rule))
            loop, ctx, picker, _ = self.s.run_query(q, CODE, max_candidates_per_state=1)
            self.assertEqual(ctx.current_sql, draft, loop.audit)
            self.assertEqual(loop.audit["attempts"], 1)
            self.assertFalse(picker.calls)

    def test_implicit_group_refuses_unlicensed_consumers(self):
        for q in (
            "SELECT u.amount FROM u WHERE u.amount IN (SELECT AVG(COUNT(t.b)) FROM t)",
            "SELECT u.amount FROM u WHERE u.amount > (SELECT AVG(COUNT(t.b)) FROM t WHERE t.a=u.amount)",
            "SELECT * FROM (SELECT AVG(COUNT(*)) FROM t) g",
            "SELECT (SELECT AVG(COUNT(*)+t.b) FROM t) AS v",
            "SELECT (SELECT AVG(COUNT(*)+1) FROM t) AS v",
            "SELECT (SELECT AVG(COUNT(*)) FROM t HAVING COUNT(*)>1) AS v",
            "SELECT (SELECT AVG(COUNT(*)) FROM t LIMIT 1) AS v",
            "SELECT (SELECT SUM(MAX(RAND())) FROM t) AS v",
            "SELECT AVG(SUM(t.b)) FROM t",
        ):
            self.assertIsNone(self.offer(q), q)

    def test_correlated_and_relation_consumers_decline(self):
        for q in (
            SCALAR.replace("FROM t", "FROM t WHERE t.a=u.amount"),
            SCALAR.replace(" > ", " IN "),
            SCALAR.replace(" > ", " = ANY "),
            SCALAR.replace("t.a)", "t.a LIMIT 1)"),
            SCALAR.replace("FROM t", "FROM t JOIN v ON v.amount=u.amount"),
            "SELECT * FROM (SELECT AVG(COUNT(*)) FROM t GROUP BY t.a) z",
            "SELECT AVG(COUNT(*)) FROM t GROUP BY t.a",
            "SELECT (SELECT AVG(COUNT(*)) FROM t GROUP BY t.a) AS _pf_group_value",
        ):
            with self.subTest(q=q):
                self.assertIsNone(self.offer(q))

    def test_unsupported_operand_and_block(self):
        for arg in (
            "t.c-AVG(t.c)",
            "SUM(AVG(t.c))",
            "MAX(t.c)+(SELECT COUNT(*) FROM t)",
            "SUM(RAND())",
            "DISTINCT COUNT(t.a)",
            "ABS(MAX(t.b))+t.a",
            "CASE WHEN t.c=MAX(t.c) THEN COUNT(*) END",
        ):
            with self.subTest(arg=arg):
                self.assertIsNone(self.offer(REPORT.replace("MAX(t.c)-MIN(t.c)", arg)))
        for q in (
            REPORT.replace("GROUP BY t.a", ""),
            REPORT.replace("GROUP BY t.a", "GROUP BY 1"),
            REPORT + " WITH ROLLUP",
            REPORT.replace("SELECT", "SELECT DISTINCT"),
            REPORT.replace("t.a,", "t.*,"),
            REPORT + "; SELECT 1",
            REPORT + " /* comment */",
            REPORT.replace("t.b>0", "t.b>@x"),
            REPORT.replace(" AS spread", ""),
            REPORT.replace(" AS spread", " OVER () AS spread"),
        ):
            with self.subTest(q=q):
                self.assertIsNone(self.offer(q))

    def test_default_off_and_stale_issue(self):
        q = REPORT.replace("MAX(t.c)-MIN(t.c)", "VAR_SAMP(t.c)")
        issues = self.s.errors(q)
        self.assertFalse(plan(q, issues, self.s.schema, load_dialect_config("mysql")))
        rule, changed = self.offer(q)
        self.assertFalse(self.frame(q, changed, rule))
        stale = copy.deepcopy(issues)
        stale[0].context["scope_path"] = ("other",)
        self.assertTrue(self.frame(q, changed, rule, stale))
        self.assertTrue(self.frame(q, changed, rule, issues + issues))
        self.assertTrue(self.frame(q, changed, rule, []))

    def test_only_verified_exact_state_commits(self):
        for q in (REPORT, SCALAR):
            p = self.offer(q)
            loop, ctx, picker, _ = self.s.run_query(q, CODE, max_candidates_per_state=5)
            self.assertFalse(picker.calls)
            self.assertEqual(ctx.current_sql, p[1])
            self.assertEqual(loop.audit["attempts"], 1)
            self.assertEqual(loop.audit["events"][0]["proposal"], p[0])
            self.assertEqual(loop.audit["accepted"], 1)
            self.assertEqual(loop.monitor.steps[-1].sql, p[1])
            self.assertIsNone(getattr(loop, "_role_grant", None))
            self.assertTrue(loop.monitor.resolved)

    def test_mixed_diagnostics_and_previous_rule_priority(self):
        q = "SELECT t.a, AVG(SUM(t.c)/COUNT(*)) AS z, MAX(VAR_POP(t.c)) AS zz FROM t GROUP BY t.a"
        self.assertEqual(
            {e.error_type for e in self.s.errors(q)},
            {"MYSQL_NESTED_AGGREGATE", "NESTED_AGGREGATE_FUNCTION"},
        )
        loop, ctx, picker, _ = self.s.run_query(q, CODE, max_candidates_per_state=1)
        self.assertEqual(ctx.current_sql.count("OVER ()"), 2)
        self.assertFalse(picker.calls)
        self.assertEqual(loop.audit["attempts"], 1)
        prior = "SELECT t.a, AVG(COUNT(*)) AS z FROM t GROUP BY t.a"
        (old,) = self.s.plans(prior)
        self.assertEqual(old.rule, "grouped_window")
        self.assertFalse(self.frame(prior, old.sql, old.rule))
        self.assertTrue(self.frame(prior, old.sql, "metric_window"))

    def test_timeout_and_nonmatching_engine_code(self):
        q = REPORT.replace("MAX(t.c)-MIN(t.c)", "VAR_POP(t.c)")
        for status in ("1054", "11110", "3024 timeout", "No result returned", None):
            loop, ctx, picker, _ = self.s.run_query(q, status, max_candidates_per_state=1)
            self.assertEqual(ctx.current_sql, q)
            self.assertFalse(
                any(e.get("proposal") == "metric_window" for e in loop.audit["events"])
            )
        loop, ctx, _, _ = self.s.run_query(
            q, CODE, output=(None, "1055"), max_candidates_per_state=1
        )
        self.assertEqual(ctx.current_sql, q)
        self.assertEqual(loop.audit["attempts"], 1)
        self.assertFalse(loop.monitor.resolved)
        self.assertIsNone(loop.last_verified_execution)
        self.assertIsNone(getattr(loop, "_role_grant", None))

    def test_empty_is_executable(self):
        loop, ctx, picker, _ = self.s.run_query(REPORT, CODE, output=(None, "No result returned"))
        self.assertFalse(picker.calls)
        self.assertEqual(ctx.current_sql, self.offer(REPORT)[1])
        self.assertEqual(loop.audit["accepted"], 1)


if __name__ == "__main__":
    unittest.main()
