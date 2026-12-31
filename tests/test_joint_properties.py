import copy
import io
import unittest
from contextlib import redirect_stdout
from dataclasses import replace
from unittest.mock import Mock, patch

import test_mysql_close as fixture
from test_type_lift import NESTED, syntax

from postsqlfix.repair.frame import check_frame
from postsqlfix.repair.mysql_joint import compose
from postsqlfix.repair.property_derivation import blocked, joint_options
from postsqlfix.repair.repair_context import RepairContext
from postsqlfix.repair.repair_orchestrator import RepairOrchestrator
from postsqlfix.temporal.identity import violation_key

JOIN = " FROM t JOIN u ON t.u_key=u.u_key"
BG = "SELECT t.a, t.amount, SUM(t.c) AS n" + JOIN
GN = "SELECT t.a, AVG(COUNT(t.b)) AS n FROM t"
TN = "SELECT t.a, VAR(SUM(t.b)) AS n FROM t GROUP BY t.a"
TG = "SELECT CAST(t.a AS INT) AS a, SUM(t.c) AS n FROM t"
TBG = "SELECT CAST(t.amount AS INT) AS a, SUM(t.c) AS n" + JOIN
OWNER = "1054 (42S22): Unknown column 't.amount' in 'field list'"
VAR = "1305 (42000): FUNCTION psf.VAR does not exist"


def variant(mask):
    owner = "u" if mask & 2 else "t"
    ty = "SIGNED" if mask & 1 else "INT"
    group = " GROUP BY u.amount" if mask & 4 else ""
    window = " OVER ()" if mask & 8 else ""
    return (
        f"SELECT {owner}.amount AS dim, AVG(COUNT(CAST(t.c AS {ty}))){window} AS n "
        f"FROM t JOIN u ON t.u_key=u.u_key{group}"
    )


class JointProperties(unittest.TestCase):
    def setUp(self):
        self.s = fixture.MySQLClosingTest()
        self.s.setUp()
        self.addCleanup(self.s.doCleanups)

    def plan(self, q, error, cfg=None, es=None):
        return compose(
            q, self.s.errors(q) if es is None else es, self.s.schema, cfg or self.s.cfg, error
        )

    def test_all_four_subsets(self):
        calls = []

        def advance(state, family):
            calls.append((state, family))
            return state + (family,)

        rows = joint_options((), advance, lambda _: True)
        self.assertEqual(len(calls), 15)
        self.assertEqual(len(rows), 11)
        self.assertEqual(len(set(rows)), 11)
        self.assertTrue(all(2 <= len(fs) <= 4 and fs == state for fs, state in rows))
        self.assertTrue(blocked(1, [(1, False)]))
        self.assertTrue(blocked(2, [(1, True)]))
        self.assertFalse(blocked(2, [(1, False)]))
        self.assertFalse(blocked(2, [(0, True)]))

    def test_full_plan_only_once_with_no_private_execution(self):
        for q, code, expected in (
            (BG, OWNER, ("binding", "grouping")),
            (GN, NESTED, ("grouping", "nesting")),
            (TN, VAR, ("typing", "nesting")),
            (TG, syntax(TG), ("typing", "grouping")),
            (TBG, syntax(TBG), ("typing", "binding", "grouping")),
            (variant(0), syntax(variant(0)), ("typing", "binding", "grouping", "nesting")),
        ):
            with self.subTest(q=q):
                plan = self.plan(q, code)
                self.assertEqual(plan.families, expected)
                loop, ctx, picker, db = self.s.run_query(
                    q, code, max_candidates_per_state=1, k_max=1
                )
                self.assertEqual(ctx.current_sql, plan.sql)
                self.assertEqual(
                    [call.args[0] for call in db.execute.call_args_list], [q, plan.sql]
                )
                self.assertFalse(picker.calls)
                self.assertEqual(loop.audit["events"][0]["families"], list(expected))
                self.assertEqual((loop.audit["accepted"], loop.audit["attempts"]), (1, 1))
                self.assertEqual(len(loop.monitor.steps), 2)
                self.assertEqual(
                    set(loop.monitor.resolved), {violation_key(e) for e in self.s.errors(q)}
                )
                self.assertIsNone(loop._joint_grant)

    def test_isolated_actions_fail_under_the_original_monitor(self):
        q = variant(0)
        for mask in range(1, 15):
            # No closing capability for an untrusted partial rewrite.
            loop = RepairOrchestrator(
                None, "mysql", llm_client=fixture.Picker(), dialect_config=self.s.cfg
            )
            ok, details = loop._verify_repair_candidate(
                q, variant(mask), self.s.errors(q), self.s.parser, self.s.validator, True
            )
            self.assertFalse(ok, (mask, details))
            if mask in (1, 2, 4):
                self.assertIn("strictly decrease", details["reason"])
            self.assertFalse(loop.monitor.resolved)

    def test_binding_reanalysis_discovers_new_key(self):
        plan = self.plan(BG, OWNER)
        self.assertIn("`u`.`amount`", plan.sql.split("GROUP BY")[1])
        self.assertNotIn("`t`.`amount`", plan.sql)
        self.assertEqual(plan.previews, (("binding", 2, False),))
        # The original implicit read cannot authorize grouping by an
        # unrelated expression, even if the submitted SELECT is legal.
        self.assertIn("`t`.`a`", plan.sql.split("GROUP BY")[1])
        self.assertFalse(self.s.errors(plan.sql))

    def test_no_grant_from_other_site_or_configuration(self):
        for code in (
            "1054 (42S22): Unknown column 'u.a' in 'field list'",
            "1054",
            "3024 timeout",
            "No result returned",
            None,
            NESTED,
        ):
            self.assertIsNone(self.plan(BG, code))
        for key in (
            "only_full_group_by",
            "joint_properties",
            "close_group_inputs",
            "close_lookup_group",
        ):
            cfg = copy.deepcopy(self.s.cfg)
            cfg.structural_rules[key] = False
            self.assertIsNone(self.plan(BG, OWNER, cfg))
        self.assertIsNone(self.plan(TG, syntax(TG, "SELECT")))
        self.assertIsNone(self.plan(TN, "1370 (42000): execute command denied"))
        self.assertIsNone(self.plan(TN, VAR.replace(".VAR", ".RANGE")))
        self.assertIsNone(self.plan(GN, OWNER))

    def test_ambiguous_or_irrelevant_binding_is_not_repaired(self):
        q = BG + " JOIN v ON t.v_key=v.v_key"
        self.assertIsNone(self.plan(q, OWNER))
        self.assertIsNone(self.plan(BG.replace("t.amount", "t.ammount"), OWNER))
        self.assertIsNone(self.plan(BG + " /*comment*/", OWNER))
        self.assertIsNone(self.plan(BG + " WHERE t.c > ?", OWNER))
        es = self.s.errors(BG)
        next(e for e in es if e.error_type == "COLUMN_NOT_FOUND").context["lookup_plans"] = ()
        self.assertIsNone(self.plan(BG, OWNER, es=es))

    def test_preexisting_policies_and_ordering(self):
        q = "SELECT t.amount,SUM(t.c) AS n" + JOIN
        self.assertEqual(self.s.plans(q)[0].rule, "lookup_group")
        self.assertIsNone(self.plan(q, OWNER))
        self.assertIsNone(self.plan("SELECT t.a, AVG(COUNT(*)) AS n FROM t GROUP BY t.a", NESTED))
        # Only one visible error. A pre-existing scalar lift is not a batch.
        self.assertIsNone(self.plan("SELECT AVG(COUNT(t.c)) AS n FROM t GROUP BY t.a", NESTED))
        self.assertIsNone(self.plan("SELECT t.a, SUM(t.c) FROM t", "1140"))
        # Rebinding makes legitimate partial progress. It must keep its turn.
        q = "SELECT t.amount, AVG(COUNT(t.b)) AS n" + JOIN + " GROUP BY t.a"
        self.assertIsNone(self.plan(q, OWNER))

    def test_reachable_alternate_source_keeps_its_ballot(self):
        # A visible owner is unique only inside the current FROM. A
        # separately proven source extension can still be a legitimate choice.
        es = self.s.errors(BG)
        alternate = Mock(sql="SELECT t.a FROM t")
        alternate.confirms.return_value = True
        with (
            patch.object(self.s.schema, "source_extensions", (object(),)),
            patch("postsqlfix.repair.source_extension.proposal", return_value=alternate),
        ):
            self.assertIsNone(self.plan(BG, OWNER, es=es))
            alternate.sql = "SELECT t.nonexistent FROM t"
            self.assertIsNotNone(self.plan(BG, OWNER, es=es))

    def test_exact_terminal_frame_and_stale_witness(self):
        q = variant(0) + " WHERE t.b>0"
        plan = self.plan(q, syntax(q))

        def frame(text, witness=plan, terminal=True):
            return check_frame(
                q,
                text,
                "mysql",
                self.s.errors(q),
                allow_restructure=True,
                certified_lift=False,
                terminal=terminal,
                schema=self.s.schema,
                closing=(witness, self.s.cfg),
            )

        self.assertFalse(frame(plan.sql))
        self.assertTrue(frame(plan.sql, terminal=False))
        self.assertTrue(frame(plan.sql, replace(plan, families=plan.families[::-1])))
        for old, new in (
            ("WHERE t.b>0", "WHERE t.b>1"),
            ("SIGNED", "CHAR"),
            ("AVG", "MAX"),
            ("OVER ()", ""),
            ("t.u_key", "t.v_key"),
        ):
            bad = plan.sql.replace(old, new)
            self.assertNotEqual(bad, plan.sql)
            self.assertTrue(frame(bad, replace(plan, sql=bad)))
        loop = self.s.analyzer
        loop.audit = dict(attempts=0, state_attempts=0)
        ok, info = loop._verify_repair_candidate(
            q, plan.sql, self.s.errors(q), self.s.parser, self.s.validator, True, closing=plan
        )
        self.assertFalse(ok)
        self.assertIn("grant", info["reason"])

    def test_budget_and_failure_restore_original(self):
        for out in ("1055 (42000): grouping", "3024 timeout"):
            loop, ctx, picker, _ = self.s.run_query(BG, OWNER, output=(None, out), k_max=1)
            self.assertEqual(ctx.current_sql, BG)
            self.assertEqual((loop.audit["attempts"], loop.audit["rejected"]), (1, 1))
            self.assertFalse(loop.monitor.resolved)
            self.assertEqual(len(loop.monitor.steps), 1)
            self.assertIsNone(loop._joint_grant)
            self.assertIsNone(loop.last_verified_execution)
            self.assertFalse(picker.calls)
        loop, ctx, _, _ = self.s.run_query(BG, OWNER, output=(None, "No result returned"))
        self.assertNotEqual(ctx.current_sql, BG)
        self.assertEqual(loop.audit["accepted"], 1)

    def test_changed_source_receipt_does_not_grant(self):
        for stale in (OWNER.replace("amount", "a"), "1111 (HY000): Invalid use of group function"):
            db = Mock()
            db.execute.return_value = None, OWNER
            ctx = RepairContext("q", BG, "test", self.s.schema, execution_error=stale)
            loop = RepairOrchestrator(
                db, "mysql", llm_client=fixture.Picker(0), dialect_config=self.s.cfg, k_max=1
            )
            with redirect_stdout(io.StringIO()):
                loop.repair(ctx)
            self.assertFalse(
                any(e.get("proposal") == "joint_properties" for e in loop.audit["events"])
            )
