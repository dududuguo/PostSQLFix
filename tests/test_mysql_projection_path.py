import copy
import unittest

import test_mysql_close as fixture

from postsqlfix.diagnostics.dialect.loader import load_dialect_config
from postsqlfix.repair.frame import check_frame
from postsqlfix.repair.mysql_close import final_plans
from postsqlfix.repair.mysql_projection_path import due
from postsqlfix.repair.repair_context import RepairContext
from postsqlfix.repair.repair_orchestrator import RepairOrchestrator

MULTI = "WITH p AS (SELECT t.a FROM t) SELECT a,b,c FROM p"
CHAIN = (
    "WITH p AS (SELECT t.a FROM t WHERE t.a>0), "
    "q AS (SELECT p.a FROM p WHERE p.a<9) SELECT q.c FROM q ORDER BY q.a"
)
ON = "WITH p AS (SELECT t.a FROM t) SELECT p.a FROM p JOIN u ON "
PATH_ON = "WITH p AS (SELECT t.a FROM t), q AS (SELECT p.a FROM p) SELECT q.a FROM q JOIN u ON "


class ProjectionPathTest(unittest.TestCase):
    def setUp(self):
        self.s = fixture.MySQLClosingTest()
        self.s.setUp()
        self.addCleanup(self.s.doCleanups)

    def offer(self, q):
        (proposal,) = self.s.plans(q)
        self.assertEqual(proposal.rule, "expose_path")
        self.assertFalse(self.s.errors(proposal.sql))
        return proposal.sql

    def test_batch_appends_and_preserves_every_old_ordinal(self):
        q = MULTI + " ORDER BY 1"
        out = self.offer(q)
        self.assertEqual(out, q.replace("SELECT t.a", "SELECT t.a, `t`.`b` AS `b`, `t`.`c` AS `c`"))
        q2 = MULTI.replace("a,b,c", "p.a,p.b,p.c,p.b")
        self.assertEqual(self.offer(q2).count("AS `b`"), 1)

    def test_chained_projection_and_shared_source(self):
        out = self.offer(CHAIN)
        self.assertEqual(
            out,
            CHAIN.replace("t.a FROM", "t.a, `t`.`c` AS `c` FROM").replace(
                "p.a FROM", "p.a, `p`.`c` AS `c` FROM"
            ),
        )
        q = (
            "WITH p AS (SELECT t.a FROM t), q AS (SELECT p.a FROM p) "
            "SELECT q.c, p.b FROM q JOIN p ON q.a=p.a"
        )
        out = self.offer(q)
        self.assertEqual(out.count("AS `c`"), 2)
        self.assertEqual(out.count("AS `b`"), 1)

    def test_group_keys_and_repeated_outputs_only(self):
        for q in (
            "WITH p AS (SELECT t.a FROM t GROUP BY t.a,t.b) SELECT p.b FROM p",
            "WITH p AS (SELECT DISTINCT t.a,t.b AS y FROM t) SELECT p.b FROM p",
        ):
            self.assertIn("`t`.`b` AS `b`", self.offer(q))
        for body in (
            "SELECT DISTINCT t.a FROM t",
            "SELECT COUNT(*) AS n FROM t",
            "SELECT t.a FROM t GROUP BY t.a",
            "SELECT t.b+1 AS y FROM t GROUP BY t.b+1",
            "SELECT t.a FROM t GROUP BY t.a,t.b WITH ROLLUP",
        ):
            with self.subTest(body=body):
                self.assertFalse(self.s.plans(f"WITH p AS ({body}) SELECT p.b FROM p"))

    def test_ambiguous_and_unwitnessed_sources(self):
        for q in (
            MULTI.replace("FROM t", "FROM t JOIN t u ON t.a=u.a"),
            MULTI.replace("t.a FROM t", "t.a FROM t JOIN v ON t.v_key=v.v_key").replace(
                "a,b,c", "a,b,missing"
            ),
            MULTI.replace("WITH p", "WITH RECURSIVE p"),
            MULTI.replace("p AS", "p(a) AS"),
            MULTI.replace("SELECT a,b,c", "SELECT *,b,c"),
            MULTI.replace("SELECT a,b,c", "SELECT p.*,b,c"),
            MULTI.replace("FROM p", "FROM p NATURAL JOIN u"),
            MULTI.replace("FROM p", "FROM p JOIN u USING(a)"),
            MULTI + " UNION ALL SELECT 1,2,3",
        ):
            with self.subTest(q=q):
                self.assertFalse(self.s.plans(q))

    def test_preserve_all_readers_including_nested_and_shadowed(self):
        for q in (
            CHAIN.replace("SELECT q.c", "SELECT q.c,(SELECT COUNT(*) FROM p WHERE c>1) AS k"),
            CHAIN.replace("SELECT q.c", "SELECT q.c,(SELECT y.* FROM p y) AS k"),
            CHAIN.replace("SELECT q.c", "SELECT q.c,(SELECT c) AS k"),
            CHAIN.replace("SELECT q.c", "SELECT q.c,(SELECT q.*) AS k"),
        ):
            with self.subTest(q=q):
                self.assertFalse(self.s.plans(q))
        q = CHAIN.replace("SELECT q.c", "SELECT q.c,(SELECT MAX(q.c) FROM t q) AS k")
        self.assertTrue(
            self.offer(q).endswith("SELECT q.c,(SELECT MAX(q.c) FROM t q) AS k FROM q ORDER BY q.a")
        )

    def test_connected_join_roles(self):
        for head, alias in ((ON, "p"), (PATH_ON, "q")):
            for tail in (
                "x.u_key=u.u_key",
                "u.u_key<=>x.u_key",
                "(x.u_key=u.u_key) AND u.amount>0",
                "x.a=u.u_key AND x.u_key>0",
            ):
                q = head + tail.replace("x.", alias + ".")
                with self.subTest(q=q):
                    (plan,) = self.s.plans(q)
                    self.assertTrue(plan.sql.endswith(q.split("JOIN u ON ")[-1]))
                    self.assertFalse(self.s.errors(plan.sql))
            for tail in (
                "x.a=x.u_key",
                "x.u_key=x.u_key",
                "x.u_key=1",
                "x.u_key=u.u_key OR 1=1",
                "x.u_key=u.u_key+0",
                "x.u_key=v.v_key JOIN v ON x.a=v.v_key",
            ):
                q = head + tail.replace("x.", alias + ".")
                with self.subTest(q=q):
                    self.assertFalse(self.s.plans(q))

    def test_fresh_receipt_and_grant(self):
        err = "Error executing SQL: 1054 (42S22): Unknown column 'q.c' in 'field list'"
        loop, ctx, picker, _ = self.s.run_query(CHAIN, err)
        self.assertEqual(ctx.current_sql, self.offer(CHAIN))
        self.assertEqual(loop.audit["events"][0]["proposal"], "expose_path")
        self.assertFalse(picker.calls)
        self.assertEqual(loop.audit["attempts"], 1)
        self.assertIsNone(loop._role_grant)
        for code in (
            "1054",
            err.replace("q.c", "p.c"),
            err.replace("q.c", "q.a"),
            "3024 timeout",
            "No result returned",
        ):
            loop, ctx, _, _ = self.s.run_query(CHAIN, code, max_candidates_per_state=1)
            self.assertEqual(ctx.current_sql, CHAIN)
            self.assertNotIn("expose_path", [e.get("proposal") for e in loop.audit["events"]])
        loop, ctx, _, _ = self.s.run_query(
            CHAIN, err, output=(None, "1055"), max_candidates_per_state=1
        )
        self.assertEqual(ctx.current_sql, CHAIN)
        self.assertFalse(loop.monitor.resolved)
        self.assertIsNone(loop._role_grant)
        self.assertEqual(loop.audit["attempts"], 1)

    def test_unprivileged_and_modified_edits(self):
        out = self.offer(CHAIN)
        errors = self.s.errors(CHAIN)

        def frame(sql, rule="expose_path"):
            return check_frame(
                CHAIN,
                sql,
                "mysql",
                errors,
                allow_restructure=False,
                certified_lift=False,
                terminal=True,
                schema=self.s.schema,
                closing=(rule, self.s.cfg) if rule else None,
            )

        self.assertFalse(frame(out))
        self.assertTrue(frame(out, None))
        self.assertTrue(frame(out, "expose_source"))
        for bad in (
            out.replace("ORDER BY q.a", "ORDER BY 1"),
            out.replace("t.a>0", "t.a>1"),
            out.replace("`t`.`c`", "`t`.`b`"),
            out.replace("SELECT q.c", "SELECT q.a"),
            out.replace("t.a,", "t.a,t.b,"),
        ):
            self.assertTrue(frame(bad))

    def test_stale_context_and_default_off(self):
        errors = self.s.errors(MULTI)
        self.assertFalse(final_plans(MULTI, errors, self.s.schema, load_dialect_config("mysql")))
        for key, value in (
            ("scope_index", -1),
            ("scope_path", ("other",)),
            ("binding_key", ()),
            ("reference", "x"),
            ("diagnostic_only", True),
        ):
            changed = copy.deepcopy(errors)
            changed[0].context[key] = value
            self.assertFalse(final_plans(MULTI, changed, self.s.schema, self.s.cfg))

    def test_schedule_for_plain_and_computed_projections(self):
        for n in range(7):
            self.assertEqual(due(True, "initial", n), n > 0)
            self.assertFalse(due(True, "next", n))
            self.assertFalse(due(True, "stopped", n))
            self.assertFalse(due(False, "initial", n))
            self.assertEqual(due(False, "next", n), n == 1)
            self.assertEqual(due(False, "stopped", n), n > 0)
        self.assertFalse(self.s.plans(CHAIN)[0].deferred)
        q = "WITH p AS (SELECT t.a,t.b+2 AS z FROM t) SELECT c FROM p"
        self.assertTrue(self.s.plans(q)[0].deferred)
        code = "1054 (42S22): Unknown column 'c' in 'field list'"
        loop, ctx, picker, _ = self.s.run_query(q, code, max_candidates_per_state=5)
        self.assertEqual(len(picker.calls), 1)
        self.assertEqual(ctx.current_sql, self.offer(q))
        self.assertEqual(loop.audit["events"][-1]["previous_stop"], "abstained")

    def test_last_slot_respects_both_budgets_and_snapshot(self):
        q = "WITH p AS (SELECT t.a,t.b+2 AS z FROM t) SELECT c FROM p"
        err = "1054 (42S22): Unknown column 'c' in 'field list'"
        expected = self.offer(q)

        class Blank(fixture.Picker):
            def fix_sql(self, *args, **kwargs):
                self.calls.append(("sql",))
                return ""

        class Engine:
            def execute(self, sql):
                return ([(1,)], None) if sql == expected else (None, err)

        for cap, global_cap in ((5, None), (5, 2), (1, 1), (3, 8)):
            picker = Blank()
            ctx = RepairContext("field", q, "test", self.s.schema, execution_error=err)
            loop = RepairOrchestrator(
                Engine(),
                "mysql",
                llm_client=picker,
                dialect_config=self.s.cfg,
                max_candidates_per_state=cap,
                k_max=global_cap,
            )
            loop.repair(ctx)
            available = min(cap, global_cap or cap)
            self.assertEqual(loop.audit["attempts"], available)
            self.assertEqual(len(picker.calls), available - 1)
            self.assertEqual(ctx.current_sql, expected)
            self.assertEqual(loop.audit["events"][-1]["attempt"], available)
            self.assertTrue(all(e["state"] == 0 for e in loop.audit["events"]))


if __name__ == "__main__":
    unittest.main()
