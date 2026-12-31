"""Live 1140 receipts can explain a static miss, never override an existing diagnosis."""

import unittest
from copy import deepcopy
from unittest.mock import Mock

import test_mysql_close as fixture

from postsqlfix.diagnostics.dialect.loader import load_dialect_config
from postsqlfix.repair.frame import check_frame
from postsqlfix.repair.mysql_close import engine_confirms, final_plans
from postsqlfix.repair.mysql_row_total import KIND, build, confirmed_issue
from postsqlfix.repair.repair_context import RepairContext
from postsqlfix.repair.repair_orchestrator import RepairOrchestrator

ERR = (
    "Error executing SQL: 1140 (42000): In aggregated query without GROUP BY, expression #1 "
    "of SELECT list contains nonaggregated column 'test.t.a'; this is incompatible with "
    "sql_mode=only_full_group_by"
)
BASE = (
    "SELECT t.a, AVG(t.b) AS score, COUNT(*) OVER (PARTITION BY t.a) AS n "
    "FROM t WHERE t.a NOT IN (900,901) ORDER BY t.a"
)
EXPECTED = BASE.replace("AVG(t.b)", "AVG(t.b) OVER ()")


class WindowTotalsTest(unittest.TestCase):
    def setUp(self):
        self.s = fixture.MySQLClosingTest()
        self.s.setUp()
        self.addCleanup(self.s.doCleanups)

    def offer(self, q=BASE, receipt=ERR):
        return build(q, self.s.schema, self.s.cfg, receipt)

    def test_only_at_a_static_miss(self):
        self.assertFalse(self.s.errors(BASE))
        loop, ctx, picker, _ = self.s.run_query(BASE, ERR, k_max=1)
        self.assertEqual(ctx.current_sql, EXPECTED)
        self.assertEqual(loop.audit["attempts"], 1)
        self.assertEqual(loop.audit["accepted"], 1)
        self.assertEqual(loop.audit["events"][0]["proposal"], "row_total")
        self.assertEqual([z.error_type for z in loop.monitor.initial_errors], [KIND])
        self.assertFalse(loop.monitor.steps[-1].error_objects)
        self.assertIsNone(loop._role_grant)
        self.assertFalse(picker.calls)
        regular = BASE.split(" WHERE")[0]
        old, _, _, _ = self.s.run_query(regular, ERR)
        self.assertEqual([z.error_type for z in old.monitor.initial_errors], ["MYSQL_GROUP_INPUT"])
        self.assertNotIn("row_total", [x.get("proposal") for x in old.audit["events"]])

    def test_only_appends_explicit_empty_windows(self):
        q = BASE.replace("AVG(t.b)", "MAX(t.b) - MIN(t.b)").replace(
            "t.a, MAX", "t.a, 'MIN(t.b)' AS note, MAX"
        )
        issue, sql = self.offer(q)
        self.assertEqual(issue.context["scope_path"], ())
        self.assertEqual(
            sql, q.replace("MAX(t.b) - MIN(t.b)", "MAX(t.b) OVER () - MIN(t.b) OVER ()")
        )
        self.assertFalse(self.s.errors(sql))
        for name in ("VAR_POP", "VAR_SAMP", "STDDEV_SAMP", "VARIANCE", "STDDEV", "STDDEV_POP"):
            _, out = self.offer(BASE.replace("AVG", name))
            self.assertEqual(out, EXPECTED.replace("AVG", name))

    def test_bound_to_exact_receipt(self):
        issue, _ = self.offer()
        self.assertTrue(engine_confirms(ERR, [issue]))
        for err in (
            None,
            "",
            "1140",
            "3024 Timeout",
            "No result returned",
            ERR.replace("1140", "1055"),
            ERR.replace("t.a", "t.b"),
            ERR.replace("#1", "#2"),
            ERR.replace("test.", "other."),
            ERR + " extra",
        ):
            self.assertFalse(engine_confirms(err, [issue]))
            self.assertIsNone(confirmed_issue(BASE, self.s.schema, self.s.cfg, ERR, err))
        self.assertIsNotNone(
            confirmed_issue(
                BASE, self.s.schema, self.s.cfg, ERR, ERR.removeprefix("Error executing SQL: ")
            )
        )
        self.assertFalse(build(BASE, self.s.schema, load_dialect_config("mysql"), ERR))
        for err in (
            ERR.replace("#1", "#3"),
            ERR.replace("test.t.a", "test.u.a"),
            ERR.replace("t.a", "t.b"),
            ERR.replace("#1", "#0"),
        ):
            self.assertFalse(self.offer(receipt=err))

    def test_unique_site_before_filtering(self):
        q = "WITH g AS (" + BASE + ") SELECT g.a FROM g"
        issue, out = self.offer(q)
        self.assertTrue(issue.context["scope_path"])
        self.assertEqual(out, q.replace(BASE, EXPECTED))
        second = BASE.split(", COUNT(")[0] + " FROM t"
        self.assertFalse(self.offer("WITH g AS (" + second + ") " + BASE))
        self.assertFalse(self.offer("WITH g AS (" + BASE + ") SELECT t.a FROM t"))
        self.assertFalse(self.offer("WITH RECURSIVE g AS (" + BASE + ") SELECT g.a FROM g"))

    def test_preserve_scope_and_other_queries(self):
        q = "WITH p AS (SELECT MAX(t.a) AS mx FROM t) " + BASE
        _, out = self.offer(q)
        self.assertEqual(out, q.replace(BASE, EXPECTED))
        q = BASE.replace("900,901", "SELECT MAX(u.amount) FROM u")
        _, out = self.offer(q)
        self.assertEqual(out, q.replace("AVG(t.b)", "AVG(t.b) OVER ()"))

    def test_not_a_general_group_rewrite(self):
        for q in (
            BASE.split(", COUNT(")[0] + " FROM t",
            BASE.replace("SELECT", "SELECT DISTINCT"),
            BASE.replace("ORDER BY", "GROUP BY t.a ORDER BY"),
            BASE.replace("ORDER BY", "HAVING COUNT(*)>1 ORDER BY"),
            BASE.replace("AVG(t.b)", "AVG(DISTINCT t.b)"),
            BASE.replace("AVG(t.b)", "AVG(COUNT(t.b)) OVER ()"),
            BASE.replace("AVG(t.b)", "AVG(COUNT(t.b))"),
            BASE.replace("AVG(t.b)", "GROUP_CONCAT(t.b)"),
            BASE.replace("AVG(t.b)", "AVG(RAND())"),
            BASE.replace(" AS score", ""),
            BASE.replace("t.a, AVG", "t.*, AVG"),
            BASE.replace("t.a, AVG", "t.aa, AVG"),
            BASE.replace("t.b", "u.amount"),
            BASE.replace("900", "?"),
            BASE.replace("900", "@x"),
            BASE + " /*keep*/",
            BASE + "; SELECT 1",
        ):
            with self.subTest(sql=q):
                self.assertFalse(self.offer(q))

    def test_reject_mutated_grant_and_window(self):
        issue, _ = self.offer()
        other = deepcopy(issue)
        other.context["scope_path"] = ("elsewhere",)
        self.assertFalse(final_plans(BASE, [other], self.s.schema, self.s.cfg))
        for out in (
            EXPECTED,
            BASE,
            EXPECTED.replace("OVER ()", "OVER (PARTITION BY t.a)"),
            EXPECTED.replace("AVG(", "MAX("),
            EXPECTED.replace("900", "1"),
        ):
            violations = check_frame(
                BASE,
                out,
                "mysql",
                [issue],
                allow_restructure=False,
                certified_lift=False,
                terminal=True,
                schema=self.s.schema,
                closing=("row_total", self.s.cfg),
            )
            self.assertEqual(not violations, out == EXPECTED)

    def test_observation_drift_never_commits(self):
        for first, second in (
            (None, None),
            ("No result returned", None),
            ("3024 timeout", None),
            (ERR.replace("test.", "other."), None),
            (ERR, ERR.replace("test.", "other.")),
        ):
            db = Mock()
            db.execute.side_effect = [
                ([(1,)], None) if e is None else (None, e) for e in (first, second, second)
            ]
            ctx = RepairContext("summary", BASE, "test", self.s.schema, execution_error=ERR)
            loop = RepairOrchestrator(
                db, "mysql", llm_client=fixture.Picker(), dialect_config=self.s.cfg
            )
            loop.repair(ctx)
            self.assertEqual(ctx.current_sql, BASE)
            self.assertEqual(loop.audit["attempts"], 0)
            self.assertIsNone(getattr(loop, "_role_grant", None))
        loop, ctx, _, _ = self.s.run_query(BASE, ERR, output=(None, "1054 column"), k_max=1)
        self.assertEqual(ctx.current_sql, BASE)
        self.assertEqual(loop.audit["attempts"], 1)
        self.assertEqual(loop.audit["accepted"], 0)


if __name__ == "__main__":
    unittest.main()
