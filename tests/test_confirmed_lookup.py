"""A confirmation may only select the single existing live MySQL lookup."""

import unittest
from copy import deepcopy
from dataclasses import replace
from unittest.mock import Mock

import test_mysql_close as fixture

from postsqlfix.analysis.mysql_fields import Receipt
from postsqlfix.analysis.mysql_lookup import LookupEdge, lookup_plans, render_plan
from postsqlfix.repair.confirmed_lookup import choose, proposal
from postsqlfix.repair.frame import check_frame
from postsqlfix.repair.repair_context import RepairContext
from postsqlfix.repair.repair_orchestrator import RepairOrchestrator

SQL = "SELECT t.a,t.amount FROM t"
ERR = "1054 (42S22): Unknown column 't.amount' in 'field list'"


class ConfirmedLookupTest(unittest.TestCase):
    def setUp(self):
        self.s = fixture.MySQLClosingTest()
        self.s.setUp()
        self.addCleanup(self.s.doCleanups)
        self.catalog = self.s.schema
        self.edge = LookupEdge("t", "u_key", "u", "u_key", 3, 3, 3)
        self.r = Receipt(replace(self.edge, nonnull_rows=None), "amount", "measure for u", 3, True)
        self.catalog.lookup_edges = (self.edge,)
        self.catalog.lookup_confirmations = (self.r,)

    def test_existing_menu_only(self):
        for q in (
            SQL,
            "SELECT t.a FROM t WHERE amount>0",
            "WITH p AS (" + SQL + ") SELECT p.amount FROM p",
        ):
            ee = self.s.errors(q)
            self.assertEqual([e.error_type for e in ee], ["COLUMN_NOT_FOUND_NEEDS_JOIN"])
            (item,) = lookup_plans(ee)
            p = proposal(q, ee, self.catalog)
            self.assertEqual(p.lookup, item)
            self.assertEqual(p.sql, render_plan(q, item))
            self.assertFalse(
                check_frame(
                    q,
                    p.sql,
                    "mysql",
                    ee,
                    terminal=True,
                    allow_restructure=True,
                    certified_lift=False,
                    schema=self.catalog,
                )
            )
            self.assertTrue(
                check_frame(
                    q,
                    p.sql + " LIMIT 1",
                    "mysql",
                    ee,
                    terminal=True,
                    allow_restructure=True,
                    certified_lift=False,
                    schema=self.catalog,
                    closing=(p.rule, self.s.cfg),
                )
            )

    def test_choose_requires_full_singleton_before_pruning(self):
        (plan,) = lookup_plans(self.s.errors(SQL))
        self.assertEqual(choose([plan], [plan], [self.r], True), plan)
        alt = replace(plan, reference="amount")
        for a, b, rs, flag in (
            ([], [plan], [self.r], True),
            ([plan], [alt], [self.r], True),
            ([plan], [plan, alt], [self.r], True),
            ([plan, alt], [plan], [self.r], True),
            ([plan], [plan], [self.r, self.r], True),
            ([plan], [plan], [self.r], False),
        ):
            self.assertIsNone(choose(a, b, rs, flag))
        for r in (
            replace(self.r, populated=2),
            replace(self.r, populated=True),
            replace(self.r, canonical=False),
            replace(self.r, field="u_key"),
            replace(self.r, edge=replace(self.r.edge, key="a")),
            replace(self.r, edge=replace(self.r.edge, matched=2)),
        ):
            self.assertIsNone(choose([plan], [plan], [r], True))
        for p in (
            replace(plan, edge=replace(self.edge, nonnull_rows=None)),
            replace(plan, edge=replace(self.edge, rows=5)),
            replace(plan, extra=(("t.c", "c"),)),
            replace(plan, qualify=(("c", "t"),)),
        ):
            self.assertIsNone(choose([p], [p], [self.r], True))

    def test_duplicate_target_or_changed_role(self):
        ee = self.s.errors(SQL)
        self.catalog.lookup_edges += (LookupEdge("t", "v_key", "v", "v_key", 3, 3, 3),)
        self.assertIsNone(proposal(SQL, ee, self.catalog))
        self.assertIsNone(proposal(SQL, self.s.errors(SQL), self.catalog))
        self.catalog.lookup_edges = (self.edge,)
        self.assertIsNone(proposal(SQL.replace("t.amount", "t.z"), ee, self.catalog))
        self.catalog.field_lookups = (self.r,)
        self.assertIsNone(proposal(SQL, ee, self.catalog))
        self.catalog.field_lookups = ()
        self.catalog.lookup_edges = ()
        self.assertIsNone(proposal(SQL, ee, self.catalog))

    def test_no_cross_scope_or_join_edits(self):
        ee = self.s.errors(SQL)
        for k, v in (
            ("scope_path", ("wrong",)),
            ("binding_key", None),
            ("recursive_slot", 0),
            ("diagnostic_only", True),
            ("keep_role", True),
            ("lookup_plans", []),
        ):
            stale = deepcopy(ee)
            stale[0].context[k] = v
            self.assertIsNone(proposal(SQL, stale, self.catalog))
        for q in (
            SQL + " /* hint */",
            SQL + " WHERE t.b=?",
            "SELECT t.a FROM t JOIN v ON t.amount=v.amount",
            "SELECT * FROM t WHERE t.amount=1",
            SQL.replace("t.a", "t.missing"),
        ):
            self.assertIsNone(proposal(q, self.s.errors(q), self.catalog))

    def test_auto_preserves_model_option(self):
        self.catalog.lookup_confirmations = ()
        baseline, q0, p0, _ = self.s.run_query(SQL, ERR, choice=1)
        self.assertEqual(len(p0.calls), 1)
        self.assertEqual(baseline.audit["events"][0]["kind"], "lookup")
        self.catalog.lookup_confirmations = (self.r,)
        loop, ctx, picker, _ = self.s.run_query(SQL, ERR, choice=0, k_max=1)
        self.assertFalse(picker.calls)
        self.assertNotEqual(ctx.current_sql, SQL)
        self.assertEqual(ctx.current_sql, q0.current_sql)
        self.assertEqual(loop.audit["attempts"], 1)
        self.assertEqual(loop.audit["accepted"], 1)
        (ev,) = loop.audit["events"]
        self.assertEqual((ev["proposal"], ev["kind"]), ("confirmed_lookup", "auto"))
        self.assertIsNone(loop._role_grant)

    def test_wrong_receipt_or_partial_data_preserves_ballot(self):
        for err, r in (
            (ERR.replace("t.amount", "t.b"), self.r),
            (ERR, replace(self.r, populated=2)),
            (ERR, replace(self.r, canonical=False)),
        ):
            self.catalog.lookup_confirmations = (r,)
            loop, ctx, picker, _ = self.s.run_query(SQL, err, choice=0, k_max=1)
            self.assertEqual(ctx.current_sql, SQL)
            self.assertEqual(len(picker.calls), 1)
            self.assertEqual(loop.audit["accepted"], 0)
        for err in (None, "No result returned", "3024 Timeout"):
            loop, ctx, picker, _ = self.s.run_query(SQL, err, choice=0)
            self.assertEqual(ctx.current_sql, SQL)
            self.assertFalse(picker.calls)
            self.assertEqual(loop.audit["attempts"], 0)

    def test_failure_and_stale_evidence(self):
        for invalidate in ("observe", "execute", "failure"):
            db = Mock()

            def run(q):
                if q == SQL:
                    if invalidate == "observe":
                        self.catalog.lookup_confirmations = ()
                    return None, ERR
                if invalidate == "execute":
                    self.catalog.lookup_confirmations = ()
                    return [(1,)], None
                return None, "1055 still invalid"

            self.catalog.lookup_confirmations = (self.r,)
            db.execute.side_effect = run
            ctx = RepairContext("x", SQL, "test", self.catalog, execution_error=ERR)
            loop = RepairOrchestrator(
                db, "mysql", llm_client=fixture.Picker(0), dialect_config=self.s.cfg, k_max=1
            )
            loop.repair(ctx)
            self.assertEqual(ctx.current_sql, SQL)
            self.assertEqual(loop.audit["accepted"], 0)
            self.assertEqual(loop.audit["attempts"], 1)


if __name__ == "__main__":
    unittest.main()
