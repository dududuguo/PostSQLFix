"""Integration tests of BEAVER decisions. No GPU or database required."""

import io
import unittest
from contextlib import redirect_stdout
from unittest.mock import patch

from postsqlfix.core.cqs import FormalSchema
from postsqlfix.repair.fk_choices import fk_choices
from postsqlfix.repair.frame import check_frame
from postsqlfix.repair.repair_context import RepairContext
from postsqlfix.repair.repair_orchestrator import RepairOrchestrator
from postsqlfix.validation.validator import HierarchicalValidator


class Script:
    structured_choices = True

    def __init__(self, choices=(), replies=(), fail=None):
        self.choices, self.replies = iter(choices), iter(replies)
        self.fail = fail
        self.calls, self.execs = [], []

    def fix_sql(self, **kw):
        self.calls.append(("full", kw["errors"]))
        return next(self.replies, kw["sql"])

    def choose_lookup(self, prompt, temperature, option_count):
        self.calls.append(("menu", prompt, option_count))
        return next(self.choices)

    def execute(self, sql):
        self.execs.append(sql)
        if self.fail and self.fail in sql:
            return None, "Error executing SQL: 1054 (42S22): Unknown column"
        return [(1,)], None


class BranchReview(unittest.TestCase):
    def setUp(self):
        columns = {"t": {"a", "b"}, "u": {"a", "c"}, "v": {"k", "d"}, "w": {"a", "c"}}
        self.edge = (("t", "a"), ("u", "a"))
        self.schema = FormalSchema(set(columns), columns, {"u": {"a"}}, [self.edge], {})
        self.q = "SELECT x.c FROM t x"
        self.ctx = lambda q: RepairContext(
            "select c",
            q,
            "test",
            self.schema,
            execution_error="Error executing SQL: 1054 (42S22): Unknown column",
        )

    def go(self, sql, script, per=3, k=None):
        ctx = self.ctx(sql)
        with redirect_stdout(io.StringIO()):
            loop = RepairOrchestrator(
                script, "mysql", llm_client=script, max_candidates_per_state=per, k_max=k
            )
            loop.repair(ctx)
        return loop, ctx

    def test_abstention_keeps_bill_and_offers_a_local_edit(self):
        self.schema = FormalSchema({"t"}, {"t": {"actual_total", "id"}}, {}, [], {})
        q = "SELECT x.total FROM t x"
        for answer in [0, 1]:
            client = Script([answer], ["give up"])
            loop, ctx = self.go(q, client, per=3)
            self.assertEqual([x[0] for x in client.calls], ["full", "menu"])
            self.assertEqual([x["attempt"] for x in loop.audit["events"]], [1, 2])
            if answer:
                self.assertIn("actual_total", ctx.current_sql)
                self.assertTrue(loop.audit["events"][-1]["after_abstention"])
            else:
                self.assertEqual(ctx.current_sql, q)
                self.assertEqual(loop.audit["stop"], "abstained")
        for per, k in [(1, None), (3, 1)]:
            client = Script([], ["give up"])
            loop, ctx = self.go(q, client, per=per, k=k)
            self.assertEqual(len(client.calls), 1)
            self.assertEqual(ctx.current_sql, q)

    def errors(self, q):
        with redirect_stdout(io.StringIO()):
            return HierarchicalValidator(self.schema, "mysql").validate_sql(q).errors

    def test_identity_across_two_distinct_union_leaves(self):
        q = self.q + " UNION ALL " + self.q
        for order in ([1, 1], [2, 1]):
            client = Script(order)
            loop, ctx = self.go(q, client, per=2)
            self.assertEqual(loop.audit["stop"], "success")
            self.assertEqual(ctx.current_sql.count("INNER JOIN"), 2)
            self.assertEqual([x["state"] for x in loop.audit["events"]], [0, 0, 1, 1])
            self.assertEqual([x["attempt"] for x in loop.audit["events"]], [1, 2, 1, 2])
            self.assertEqual(len(loop.monitor.resolved), 2)
            self.assertEqual(loop.audit["accepted"], 2)
            self.assertEqual(loop.audit["events"][-1]["proposal"], "fk_retry")

    def test_decline_malformed_and_budget(self):
        for choices, per, k, stop, n in [
            ([], 1, None, "state_limit", 1),
            ([0], 2, None, "state_limit", 2),
            ([None, 1], 3, None, "success", 3),
            ([2], 4, None, "invalid_choice", 2),
            ([1], 5, 1, "k_max", 1),
        ]:
            client = Script(choices)
            loop, ctx = self.go(self.q, client, per, k)
            self.assertEqual(loop.audit["stop"], stop)
            self.assertEqual(len(client.calls), n)
            self.assertEqual(loop.audit["attempts"], n)
            if stop != "success":
                self.assertEqual(ctx.current_sql, self.q)
                self.assertFalse(loop.monitor.resolved)
                self.assertFalse(client.execs)
            # An unchanged repeat cannot mint a new retry budget.
            self.assertIs(loop.repair(ctx), ctx)
            self.assertEqual(len(client.calls), n)
            ctx.execution_error = "changed"
            with self.assertRaises(ValueError):
                loop.repair(ctx)
            self.assertEqual(loop.audit["attempts"], n)

    def test_two_edges_execution_rejects_before_commit(self):
        other = (("t", "a"), ("w", "a"))
        self.schema.foreign_keys.append(other)
        self.schema.primary_keys["w"] = {"a"}
        client = Script([1, 1], fail="JOIN `u`")
        loop, ctx = self.go(self.q, client)
        self.assertEqual([c[2] for c in client.calls if c[0] == "menu"], [2, 1])
        self.assertEqual(len(client.execs), 2)
        self.assertEqual(loop.audit["accepted"], 1)
        self.assertEqual(len(loop.monitor.steps), 2)
        self.assertEqual(len(loop.monitor.resolved), 1)
        self.assertEqual(ctx.current_sql, client.execs[1])
        self.assertNotIn(client.execs[0], ctx.repair_attempts)
        self.schema.single_column_fks = frozenset([self.edge])
        self.assertEqual(
            [p.table for p in fk_choices(self.q, self.errors(self.q), self.schema)], ["u"]
        )

    def test_bad_on_repaired_before_its_consumer(self):
        for join in ("JOIN", "INNER JOIN"):
            q = f"SELECT x.a FROM t x {join} v z ON z.k=x.c WHERE x.a>0"
            (plan,) = fk_choices(q, self.errors(q), self.schema)
            client = Script([1])
            loop, ctx = self.go(q, client)
            self.assertIn("immediately before the JOIN introducing `z`", client.calls[0][1])
            self.assertNotIn("Append it after", client.calls[0][1])
            self.assertEqual(loop.audit["accepted"], 1)
            self.assertEqual(ctx.current_sql, plan.sql)
            self.assertLess(plan.sql.index("JOIN"), plan.sql.index("v z ON"))
            self.assertTrue(plan.sql.endswith("WHERE x.a>0"))
            for bad in [
                plan.sql.replace("z.k", "z.d"),
                plan.sql.replace(">0", ">1"),
                plan.sql.replace("INNER JOIN", "RIGHT JOIN", 1),
            ]:
                self.assertTrue(
                    check_frame(
                        q,
                        bad,
                        "mysql",
                        self.errors(q),
                        allow_restructure=True,
                        certified_lift=False,
                        terminal=True,
                    )
                )

    def test_no_crossing_or_cascading_without_independent_grants(self):
        q = "SELECT x.c FROM t x WHERE EXISTS (SELECT z.c FROM t z)"
        both = (
            "SELECT y.c FROM t x JOIN u y ON y.a=x.a "
            "WHERE EXISTS (SELECT r.c FROM t z JOIN u r ON r.a=z.a)"
        )
        self.assertTrue(
            check_frame(
                q,
                both,
                "mysql",
                self.errors(q),
                allow_restructure=True,
                certified_lift=False,
                terminal=True,
            )
        )
        for suffix in (
            " WHERE EXISTS (SELECT a FROM v)",
            " WHERE EXISTS (SELECT a FROM t x2 JOIN u r ON x2.a=r.a)",
        ):
            q = self.q + suffix
            self.assertFalse(fk_choices(q, self.errors(q), self.schema))

    def test_interface_first(self):
        q = "SELECT x.c,x.a FROM t x UNION ALL SELECT x.b FROM t x"
        padded = q.replace("x.b FROM", "x.b,NULL FROM")
        client = Script(replies=[padded])
        loop, ctx = self.go(q, client, per=1)
        self.assertEqual(loop.audit["accepted"], 1)
        self.assertEqual(ctx.current_sql, padded)
        self.assertIn("bare NULLs", client.calls[0][1])
        self.assertEqual(len(client.calls), 2)
        self.assertIn("INNER JOIN", client.calls[1][1])
        q = "SELECT x.c,x.b FROM t x UNION ALL SELECT x.b FROM t x"
        # A shape diagnostic must take precedence even when the analyzer
        # can propose a lookup. No FK/local retry until it is resolved.
        with patch(
            "postsqlfix.repair.repair_orchestrator.lookup_plans",
            side_effect=AssertionError("shape barrier"),
        ):
            client = Script()
            loop, ctx = self.go(q, client, 2)
            self.assertEqual([a[0] for a in client.calls], ["full", "full"])
            self.assertEqual(ctx.current_sql, q)
            self.assertEqual(loop.audit["stop"], "state_limit")

    def test_invalid_on_site_and_name_clashes(self):
        for q in [
            "SELECT x.a FROM t x LEFT JOIN v z ON x.c=z.k",
            "SELECT x.a FROM t x JOIN v z ON (x.c+1)=z.k",
            "SELECT x.c FROM t x JOIN v u ON x.a=u.k",
            "SELECT c FROM t x JOIN t z ON x.a=z.b",
            "SELECT *,x.c FROM t x",
        ]:
            self.assertFalse(fk_choices(q, self.errors(q), self.schema), q)

    def test_path_can_leave_an_independent_key_for_the_next_round(self):
        self.schema.columns["u"].add("d")
        q = "SELECT x.c,x.c,x.d FROM t x WHERE x.d=1"
        half = "SELECT y.c,y.c,x.d FROM t x JOIN u y ON x.a=y.a WHERE x.d=1"
        client = Script([1], [half, half])
        loop, ctx = self.go(q, client, per=2)
        self.assertEqual(loop.audit["stop"], "success")
        self.assertEqual([e["state"] for e in loop.audit["events"]], [0, 1, 1])
        self.assertEqual([e["accepted"] for e in loop.audit["events"]], [True, False, True])
        self.assertEqual(loop.audit["events"][-1]["proposal"], "local_retry")
        self.assertEqual(ctx.current_sql.count("`y`.`d`"), 2)
        self.assertEqual(ctx.current_sql.count("JOIN u y"), 1)
        self.assertEqual(len(loop.monitor.resolved), 2)
        for damaged in (
            half.replace("y.c", "x.c", 1),
            half.replace("x.d", "y.d", 1),
            half.replace("=1", "=2"),
            half.replace("y.c", "y.d"),
        ):
            self.assertTrue(
                check_frame(
                    q,
                    damaged,
                    "mysql",
                    self.errors(q),
                    allow_restructure=True,
                    certified_lift=False,
                    terminal=False,
                )
            )

    def test_role_only_retry_respects_nested_scope_and_suffix_alias(self):
        from postsqlfix.analysis.mysql_lookup import render_plan
        from postsqlfix.repair.mysql_hints import retry_bindings

        q = (
            "WITH ps AS (SELECT s.c FROM t s JOIN u p ON p.a=s.a WHERE s.c>0) "
            "SELECT ps.c FROM ps WHERE ps.c>1"
        )
        (plan,) = retry_bindings(q, self.errors(q), self.schema)
        result = render_plan(q, plan)
        self.assertEqual(result.count("`p`.`c`"), 2)
        self.assertEqual(result.count("ps.c"), 2)
        self.assertIn("JOIN u p ON p.a=s.a", result)
        self.assertFalse(self.errors(result))
        for q in (
            "SELECT x.c FROM t x JOIN u y ON x.a=y.a JOIN w z ON x.a=z.a",
            "SELECT x.a FROM t x JOIN u y ON x.c=y.a",
        ):
            self.assertFalse(retry_bindings(q, self.errors(q), self.schema), q)


if __name__ == "__main__":
    unittest.main()
