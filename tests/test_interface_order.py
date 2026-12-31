from contextlib import redirect_stdout
from io import StringIO
from unittest import TestCase
from unittest.mock import Mock

from postsqlfix.api.validator_api import get_schema
from postsqlfix.repair.frame import check_frame
from postsqlfix.repair.interface_order import render_padding, width_plan
from postsqlfix.repair.repair_context import RepairContext
from postsqlfix.repair.repair_orchestrator import RepairOrchestrator
from postsqlfix.validation.validator import HierarchicalValidator


class InterfaceOrderTests(TestCase):
    q = "WITH c(x,y) AS (SELECT a FROM t UNION ALL SELECT a,c FROM u) SELECT y FROM c"

    def setUp(self):
        self.s = get_schema(
            dict(
                tables=["t", "u"],
                columns={"t": ["a", "b"], "u": ["a", "c"]},
                primary_keys={},
                foreign_keys=[],
            )
        )
        self.v = HierarchicalValidator(self.s, "mysql")

    def errors(self, q):
        return self.v.validate_sql(q).errors

    def check(self, q, t):
        return check_frame(
            q,
            t,
            "mysql",
            self.errors(q),
            allow_restructure=True,
            certified_lift=False,
            schema=self.s,
        )

    def test_no_destructive_shortcut_even_if_outer_does_not_read_y(self):
        for q in (self.q, self.q.replace("SELECT y", "SELECT x")):
            bad = q.replace("c(x,y)", "c(x)")
            self.assertIn("left SELECT", self.check(q, bad)[0])
            self.assertFalse(self.check(q, q.replace("a FROM t", "a, NULL FROM t")))

    def test_single_attempt_and_reanalysis(self):
        for q in (self.q, self.q.replace("SELECT y", "SELECT x")):
            db = Mock()
            db.execute.return_value = ([(1,)], None)
            client = Mock()
            loop = RepairOrchestrator(db, "mysql", llm_client=client, k_max=1)
            ctx = RepairContext("question", q, "db", self.s, execution_error="1222")
            with redirect_stdout(StringIO()):
                loop.repair(ctx)
            self.assertEqual(ctx.current_sql, q.replace("a FROM t", "a, NULL FROM t"))
            self.assertEqual(loop.audit["accepted"], 1)
            self.assertFalse(ctx.validation_errors)
            self.assertEqual(len(loop.monitor.steps), 2)
            client.fix_sql.assert_not_called()
            db.execute.assert_called_once_with(ctx.current_sql)

    def test_star_uses_export_width_and_preserves_comments(self):
        q = self.q.replace("x,y", "x,y,z").replace("a,c FROM", "a,c,1 FROM")
        q = q.replace("a FROM t", "t.* /* FROM */ FROM t")
        es = self.errors(q)
        plan = width_plan(q, es[::-1])
        self.assertEqual(plan.count, 1)
        self.assertEqual(render_padding(q, es, plan), q.replace("t.*", "t.*, NULL"))

    def test_unchanged_other_paths(self):
        for q in (
            self.q.replace("WITH", "WITH RECURSIVE"),
            self.q.replace("ALL", "DISTINCT"),
            self.q.replace("x,y", "x,y,z"),
            self.q.replace("a,c FROM", "a FROM"),
        ):
            self.assertIsNone(width_plan(q, self.errors(q)))
        q = "WITH c(x,y) AS (SELECT a FROM t), d AS (SELECT a FROM t UNION ALL SELECT a,c FROM u) SELECT x FROM c"
        self.assertIsNone(width_plan(q, self.errors(q)))
        self.assertFalse(self.check(q, q.replace("x,y", "x")))

    def test_prompt_and_frame_share_priority(self):
        q = self.q
        client = Mock()
        loop = RepairOrchestrator(None, "mysql", llm_client=client)
        ctx = RepairContext("question", q, "db", self.s, validation_errors=self.errors(q)[::-1])
        with redirect_stdout(StringIO()):
            loop._call_llm_repair_with_temporal_guidance(ctx, "")
        prompt = client.fix_sql.call_args.kwargs["errors"]
        self.assertIn("Append 1 bare NULL", prompt)
        self.assertNotIn("Adjust the length", prompt)
        self.assertTrue(self.check(q, q.replace("a FROM t", "a, 0 FROM t")))
        self.assertTrue(
            self.check(q, q.replace("a FROM t", "a, NULL FROM t").replace("SELECT y", "SELECT x"))
        )

    def test_same_name_in_two_blocks_needs_two_commits(self):
        q = (
            "WITH c(x,y) AS (SELECT 1 UNION ALL SELECT 2,3) SELECT x,y FROM c WHERE EXISTS "
            "(WITH c(x,y) AS (SELECT 4 UNION ALL SELECT 5,6) SELECT 1 FROM c)"
        )
        db = Mock()
        db.execute.return_value = ([(1, None), (2, 3)], None)
        loop = RepairOrchestrator(db, "mysql", llm_client=Mock(), max_candidates_per_state=1)
        ctx = RepairContext("question", q, "db", self.s, execution_error="1222")
        with redirect_stdout(StringIO()):
            loop.repair(ctx)
        self.assertEqual(ctx.current_sql, q.replace(" UNION ALL", ", NULL UNION ALL"))
        self.assertEqual([len(x.error_objects) for x in loop.monitor.steps], [4, 2, 0])
        self.assertEqual([e["attempt"] for e in loop.audit["events"]], [1, 1])
        db.execute.assert_called_once_with(ctx.current_sql)

    def test_failed_execution_does_not_publish(self):
        db = Mock()
        db.execute.return_value = (None, "1054")
        loop = RepairOrchestrator(db, "mysql", llm_client=Mock(), k_max=1)
        ctx = RepairContext("question", self.q, "db", self.s, execution_error="1222")
        with redirect_stdout(StringIO()):
            loop.repair(ctx)
        self.assertEqual(ctx.current_sql, self.q)
        self.assertEqual(loop.audit["rejected"], 1)
        self.assertEqual(len(loop.monitor.steps), 1)
        self.assertFalse(loop.monitor.resolved)
