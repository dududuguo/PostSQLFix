"""Real analyzer, deterministic proposal stream and instrumented executor."""

import io
import unittest
from contextlib import redirect_stdout
from unittest.mock import Mock

from postsqlfix.api.validator_api import verified_output
from postsqlfix.core.cqs import FormalSchema
from postsqlfix.repair.repair_context import RepairContext
from postsqlfix.repair.repair_orchestrator import RepairOrchestrator


class LoopContract(unittest.TestCase):
    def setUp(self):
        self.schema = FormalSchema({"t", "u"}, {"t": {"a", "b"}, "u": {"c", "id"}}, {}, [], {})

    def run_loop(self, sql, error, candidates=(), responses=(), *, steps=5, hints=False):
        db = Mock()
        db.execute.side_effect = list(responses)
        model = Mock()
        model.fix_sql.side_effect = list(candidates)
        self.ctx = RepairContext(
            "Q",
            sql,
            "db",
            self.schema,
            execution_error=error,
            max_iterations=steps,
            is_missing_join=hints,
        )
        self.loop = RepairOrchestrator(db, "mysql", llm_client=model)
        with redirect_stdout(io.StringIO()):
            self.loop.repair(self.ctx)
        self.assertEqual(self.ctx.iteration, self.loop.audit["accepted"])
        self.assertEqual(len(self.ctx.repair_attempts), self.ctx.iteration)
        self.assertEqual(self.ctx.repair_attempts, [s.sql for s in self.loop.monitor.steps[1:]])
        return verified_output(sql, error, self.ctx.current_sql, self.loop, db)

    def test_auto_partial_consumes_the_last_step(self):
        q = "SELECT t.c,t.xx FROM t JOIN u ON t.a=u.id"
        result = self.run_loop(q, "1054", steps=1)
        self.assertEqual(result, (q, "1054"))
        self.assertEqual(self.loop.audit["stop"], "iteration_limit")
        self.assertEqual(self.ctx.current_sql, q.replace("t.c", "u.`c`"))
        self.loop.llm_client.fix_sql.assert_not_called()
        self.loop.sql_executor.execute.assert_not_called()

    def test_auto_and_model_have_distinct_states(self):
        q = "SELECT t.c,t.xx FROM t JOIN u ON t.a=u.id"
        fixed = q.replace("t.c", "u.`c`").replace("t.xx", "t.b")
        self.assertEqual(
            self.run_loop(q, "1054", [fixed], [(None, "1054"), ([(1, 2)], None)], steps=2),
            (fixed, None),
        )
        self.assertEqual(
            [(e["state"], e["attempt"]) for e in self.loop.audit["events"]], [(0, 1), (1, 1)]
        )

    def test_dialect_terminal_counts_as_a_commit(self):
        q = "SELECT ROW_NUMBER() OVER (ORDER BY b) AS row_number FROM t"
        self.run_loop(q, "1064", responses=[([(1,)], None)], steps=1)
        self.assertEqual(self.ctx.iteration, 1)
        self.assertEqual(self.loop.audit["stop"], "success")

    def test_initial_transport_errors_never_authorize_edits(self):
        for error in [
            "TimeoutError: Slow",
            "Error executing SQL: 2013 (HY000): Lost connection",
            "Error executing SQL: timeout",
            "Not connected to database",
            "No result returned",
            "Error executing SQL: 3024 (HY000): Query execution was interrupted",
        ]:
            for sql in ["SELECT t.a FROM t", "SELECT t.c FROM t JOIN u ON t.a=u.id"]:
                with self.subTest(error=error, sql=sql):
                    self.assertEqual(self.run_loop(sql, error), (sql, error))
                    self.assertEqual(self.loop.audit["attempts"], 0)
                    self.loop.llm_client.fix_sql.assert_not_called()

    def test_initial_execution_wins_over_a_bad_hint(self):
        sql = "SELECT t.a FROM t"
        for result in [
            ([(1,)], None),
            (None, "No result returned"),
            TimeoutError("No result returned"),
        ]:
            self.assertEqual(self.run_loop(sql, None, responses=[result], hints=True), (sql, None))
            self.assertEqual(self.loop.audit["attempts"], 0)
            self.loop.llm_client.fix_sql.assert_not_called()

    def test_exception_text_and_malformed_responses_cannot_certify_sql(self):
        q = "SELECT t.zz FROM t"
        fixed = "SELECT t.a FROM t"
        for invalid in [
            RuntimeError("No result returned"),
            None,
            (None, None),
            "ok",
            ([], None),
            ([(1,)], "No result returned"),
            ([(1,)], False),
        ]:
            with self.subTest(invalid=invalid):
                self.assertEqual(
                    self.run_loop(q, "1054", [fixed, "give up"], [invalid]), (q, "1054")
                )
                self.assertEqual(self.ctx.current_sql, q)
                self.assertFalse(self.loop.monitor.resolved)
                self.assertIsNone(self.loop.last_verified_execution)

    def test_unknown_response_does_not_create_engine_only_permission(self):
        sql = "SELECT t.a FROM t"
        self.assertEqual(self.run_loop(sql, "opaque status"), (sql, "opaque status"))
        self.assertEqual(self.loop.audit["attempts"], 0)

    def test_rejected_edits_reset_on_commit(self):
        q = "SELECT t.xx,t.yy FROM t"
        wrong = q.replace("t.xx", "t.zz")
        partial = q.replace("t.xx", "t.a")
        final = partial.replace("t.yy", "t.b")
        self.run_loop(q, "1054", [wrong, wrong, partial, final], [(None, "1054"), ([(1, 2)], None)])
        prompts = [c.kwargs["errors"] for c in self.loop.llm_client.fix_sql.call_args_list]
        self.assertIn("block 1: t.xx -> t.zz", prompts[1])
        self.assertIn("strictly decrease", prompts[1])
        self.assertIn("Draft violations 2 -> 2. introduced: COLUMN_NOT_FOUND t.zz", prompts[1])
        self.assertIn("still present: COLUMN_NOT_FOUND t.yy", prompts[1])
        self.assertIn("repeated 2 times", prompts[2])
        self.assertNotIn("Rejected edits", prompts[3])
        self.assertEqual(self.ctx.current_sql, final)

    def test_regression_names_the_returned_binding_not_a_stale_instruction(self):
        q = "SELECT t.xx,t.yy FROM t"
        partial = q.replace("t.xx", "t.a")
        regression = q.replace("t.yy", "t.b")
        self.run_loop(q, "1054", [partial, regression, "give up"], [(None, "1054")])
        prompt = self.loop.llm_client.fix_sql.call_args.kwargs["errors"]
        self.assertIn("Draft violations 1 -> 1. returned: COLUMN_NOT_FOUND t.xx", prompt)
        self.assertNotIn("Previously resolved diagnostics:", prompt)
        current = prompt.split("Current invalid references:")[1]
        self.assertNotIn("t.xx", current)
        self.assertIn("t.yy", current)
        self.assertIn(partial, current)

    def test_rejected_edits_keep_distinct_scopes_and_reasons(self):
        from postsqlfix.repair.retry_evidence import RetryEvidence

        q = "SELECT x.zz FROM t x WHERE EXISTS (SELECT x.zz FROM t x)"
        history = RetryEvidence(q)
        history.reject(q.replace("x.zz", "x.a", 1), {"reason": "failed outer"})
        history.reject(
            q.replace("SELECT x.zz FROM t x)", "SELECT x.b FROM t x)"), {"reason": "failed inner"}
        )
        text = history.prompt(None)
        self.assertIn("block 2: x.zz -> x.a | failed outer", text)
        self.assertIn("block 1: x.zz -> x.b | failed inner", text)
        history.reject("SELECT (", {"reason": "parse"})
        self.assertIn("parse", history.prompt(None))

    def test_unchanged_and_rollback_are_distinct(self):
        q = "SELECT t.xx,t.yy FROM t"
        partial = q.replace("t.xx", "t.a")
        self.run_loop(q, "1054", [partial, q, partial, "give up"], [(None, "1054")])
        prompt = self.loop.llm_client.fix_sql.call_args.kwargs["errors"]
        self.assertIn("rolls back a committed repair", prompt)
        self.assertIn("No token changed", prompt)
        self.assertEqual(prompt.count("Candidate repeats"), 2)
        self.assertNotIn("Apply a listed edit", prompt)
        self.assertIn("permitted source", prompt)
        first = self.loop.llm_client.fix_sql.call_args_list[0].kwargs["errors"]
        self.assertNotIn("Before returning SQL", first)

    def test_malformed_proposal_is_charged(self):
        q, fixed = "SELECT t.zz FROM t", "SELECT t.a FROM t"
        self.assertEqual(
            self.run_loop(q, "1054", [{}, [fixed], fixed], [(None, "No result returned")]),
            (fixed, "No result returned"),
        )
        self.assertEqual(self.loop.audit["rejected"], 2)
        self.assertEqual(self.loop.audit["attempts"], 3)

    def test_inconsistent_draft_offers_uniform_retries_on_the_original_sql(self):
        sql = (
            "WITH c AS (SELECT x.zz AS v FROM t x WHERE x.zz>2) "
            "SELECT v FROM c WHERE EXISTS (SELECT 1 FROM t x WHERE x.b>5)"
        )
        rejected = sql.replace("x.zz", "x.a", 1).replace("x.zz", "x.b").replace(">2", ">9")
        chosen = sql.replace("x.zz", "`x`.`b`")

        class Choice:
            structured_choices = True

            def __init__(self):
                self.prompts = []

            def fix_sql(self, **kwargs):
                return rejected

            def choose_lookup(self, prompt, temperature, *, option_count):
                self.prompts.append((prompt, option_count))
                return 2

        for k in (1, 2):
            db, proposer = Mock(), Choice()
            db.execute.return_value = ([(3,)], None)
            loop = RepairOrchestrator(db, "mysql", llm_client=proposer, k_max=k)
            ctx = RepairContext("Q", sql, "db", self.schema, execution_error="1054")
            with redirect_stdout(io.StringIO()):
                loop.repair(ctx)
            self.assertEqual(loop.audit["attempts"], k)
            self.assertEqual(loop.audit["rejected"], 1)
            self.assertEqual(len(loop.monitor.steps), k)
            self.assertEqual(len(proposer.prompts), k - 1)
            if k == 1:
                self.assertEqual(ctx.current_sql, sql)
                self.assertFalse(loop.monitor.resolved)
                db.execute.assert_not_called()
            else:
                prompt, count = proposer.prompts[0]
                self.assertEqual(count, 2)
                self.assertIn("one replacement at every occurrence", prompt)
                self.assertIn(sql, prompt)
                self.assertNotIn(">9", prompt)
                self.assertEqual(ctx.current_sql, chosen)
                db.execute.assert_called_once_with(chosen)
                self.assertEqual(len(loop.monitor.resolved), 1)
