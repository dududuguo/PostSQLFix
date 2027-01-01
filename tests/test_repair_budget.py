import io
import unittest
from contextlib import redirect_stdout
from unittest.mock import Mock

from postsqlfix.core.cqs import FormalSchema
from postsqlfix.repair.repair_context import RepairContext
from postsqlfix.repair.repair_orchestrator import RepairOrchestrator


class RepairBudgetTests(unittest.TestCase):
    original = "SELECT t.xx, t.yy FROM t"
    partial = "SELECT t.a, t.yy FROM t"
    fixed = "SELECT t.a, t.b FROM t"

    def setUp(self):
        self.schema = FormalSchema({"t"}, {"t": {"a", "b"}}, {}, [], {})
        self.client = Mock()
        self.db = Mock()
        self.db.execute.return_value = (None, "bad column")

    def repair(self, proposals, limit, per_state=3, original=None):
        self.client.fix_sql.side_effect = proposals
        ctx = RepairContext(
            "List both values",
            original or self.original,
            "test",
            self.schema,
            dialect="sqlite",
            execution_error="engine diagnostic",
        )
        with redirect_stdout(io.StringIO()):
            loop = RepairOrchestrator(
                self.db,
                "sqlite",
                llm_client=self.client,
                k_max=limit,
                max_candidates_per_state=per_state,
            )
            loop.repair(ctx)
        audit = loop.audit
        self.assertEqual(audit["attempts"], audit["accepted"] + audit["rejected"])
        self.assertEqual(audit["attempts"], len(audit["events"]))
        self.assertLessEqual(audit["attempts"], limit)
        return ctx, loop

    def test_partial_step_does_not_reset_budget(self):
        ctx, loop = self.repair([self.original, self.partial, self.original, self.fixed], 3, 2)
        self.assertEqual(ctx.current_sql, self.partial)
        self.assertEqual(loop.audit["stop"], "k_max")
        self.assertEqual(loop.audit["accepted"], 1)
        self.assertEqual(self.client.fix_sql.call_count, 3)
        self.assertIsNone(loop.last_verified_execution)
        self.assertEqual(len(loop.monitor.steps), 2)

    def test_state_cap_can_stop_first(self):
        ctx, loop = self.repair([None, "", self.fixed], 5, 2)
        self.assertEqual(ctx.current_sql, self.original)
        self.assertEqual(loop.audit["stop"], "state_limit")
        self.assertEqual(loop.audit["attempts"], 2)

    def test_default_fifth_attempt_can_commit_but_there_is_no_sixth(self):
        for rejected in (4, 5):
            with self.subTest(rejected=rejected):
                model = Mock()
                model.fix_sql.side_effect = [None] * rejected + [self.fixed]
                db = Mock()
                db.execute.return_value = ([(1, 2)], None)
                ctx = RepairContext(
                    "Both values", self.original, "test", self.schema, "sqlite", execution_error="error"
                )
                loop = RepairOrchestrator(db, "sqlite", llm_client=model)
                loop.repair(ctx)
                self.assertEqual(model.fix_sql.call_count, 5)
                self.assertEqual(loop.audit["attempts"], 5)
                self.assertEqual(loop.audit["per_state"], 5)
                if rejected == 4:
                    self.assertEqual(ctx.current_sql, self.fixed)
                    self.assertEqual(loop.audit["stop"], "success")
                    db.execute.assert_called_once_with(self.fixed)
                else:
                    self.assertEqual(ctx.current_sql, self.original)
                    self.assertEqual(loop.audit["stop"], "state_limit")
                    db.execute.assert_not_called()

    def test_timeout_and_empty_response_retry_then_succeed_at_limit(self):
        self.db.execute.side_effect = [TimeoutError("slow"), (None, "No result returned")]
        ctx, loop = self.repair([self.fixed, None, self.fixed], 3)
        self.assertEqual(ctx.current_sql, self.fixed)
        self.assertEqual(loop.audit["stop"], "success")
        self.assertEqual(loop.audit["rejected"], 2)
        self.assertEqual(loop.last_verified_execution, (self.fixed, "No result returned"))
        self.assertEqual(len(loop.monitor.steps), 2)

    def test_parser_failure_retains_database_feedback(self):
        ctx, loop = self.repair(["give up"], 2, original="SELECT ( FROM t")
        self.assertIn("engine diagnostic", self.client.fix_sql.call_args.kwargs["errors"])
        self.assertEqual(loop.audit["stop"], "abstained")
        self.assertEqual(ctx.current_sql, ctx.original_sql)

    def test_rejected_dialect_edit_uses_last_slot(self):
        sql = "SELECT ROW_NUMBER() OVER (ORDER BY b) AS row_number FROM t"
        ctx = RepairContext("number rows", sql, "test", self.schema, execution_error="1064")
        with redirect_stdout(io.StringIO()):
            loop = RepairOrchestrator(self.db, "mysql", llm_client=self.client, k_max=1)
            loop.repair(ctx)
        self.assertEqual(ctx.current_sql, sql)
        self.assertEqual(loop.audit["stop"], "k_max")
        self.assertEqual(loop.audit["events"][0]["kind"], "dialect")
        self.client.fix_sql.assert_not_called()

    def test_deterministic_and_model_share_state_cap(self):
        sql = "SELECT ROW_NUMBER() OVER (ORDER BY b) AS row_number FROM t"
        ctx = RepairContext("number rows", sql, "test", self.schema, execution_error="1064")
        with redirect_stdout(io.StringIO()):
            loop = RepairOrchestrator(
                self.db, "mysql", llm_client=self.client, max_candidates_per_state=1
            )
            loop.repair(ctx)
        self.assertEqual(loop.audit["stop"], "state_limit")
        self.assertEqual(loop.audit["attempts"], 1)
        self.client.fix_sql.assert_not_called()

    def test_state_reset_after_commit_only(self):
        self.db.execute.side_effect = [(None, "bad column"), ([(1, 2)], None)]
        _, loop = self.repair([None, self.partial, None, self.fixed], 5, 2)
        self.assertEqual(
            [(e["state"], e["attempt"]) for e in loop.audit["events"]],
            [(0, 1), (0, 2), (1, 1), (1, 2)],
        )
        self.assertEqual(loop.audit["stop"], "success")

    def test_invalid_limit(self):
        for invalid in (True, 0, -1, 1.2):
            with self.assertRaises(ValueError):
                RepairOrchestrator(k_max=invalid, llm_client=self.client)
