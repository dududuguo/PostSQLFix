"""BEAVER FK plan recovery against real parser, analyzer, frame and history."""

from contextlib import redirect_stdout
from copy import deepcopy
from io import StringIO
from unittest import TestCase

from test_fk_prompt_catalog import catalog
from test_mysql_branch_review import Script

from postsqlfix.core.cqs import FormalSchema
from postsqlfix.core.sql_parser import SQLParser
from postsqlfix.diagnostics.dialect.loader import load_dialect_config
from postsqlfix.repair.fk_choices import fk_choices
from postsqlfix.repair.fk_plans import selections
from postsqlfix.repair.repair_context import RepairContext
from postsqlfix.repair.repair_orchestrator import RepairOrchestrator
from postsqlfix.temporal.repair_monitor import TemporalRepairMonitor
from postsqlfix.validation.validator import HierarchicalValidator


def schema(cols, edges):
    return FormalSchema(
        set(cols),
        cols,
        {t: {"id"} for t in cols},
        edges,
        {(t, c): "INT" for t in cols for c in cols[t]},
    )


def distractor():
    return schema(
        {
            "orders": {"id", "account_id", "num"},
            "account": {"id", "district_id"},
            "archive": {"id", "num", "district_id"},
        },
        [(("orders", "account_id"), ("account", "id"))],
    )


def union(n):
    return " UNION ALL ".join(
        f"SELECT i{k}.label FROM item i{k} JOIN audit a ON i{k}.label=a.id WHERE i{k}.extra>0"
        for k in range(n)
    )


class Recovery(TestCase):
    def setUp(self):
        self.log = redirect_stdout(StringIO())
        self.log.__enter__()
        self.addCleanup(self.log.__exit__, None, None, None)
        self.cfg = deepcopy(load_dialect_config("mysql", profile="beaver"))
        self.db = distractor()
        self.sql = "SELECT o.district_id FROM orders o WHERE o.num=33333"

    def start(self, q):
        self.validator = HierarchicalValidator(self.db, "mysql", dialect_config=self.cfg)
        self.es = self.validator.validate_sql(q).errors
        self.loop = RepairOrchestrator(None, "mysql", llm_client=object(), dialect_config=self.cfg)
        self.ctx = RepairContext("district", q, "test", self.db, dialect="mysql")
        self.ctx.validation_errors = self.es
        self.loop.monitor = TemporalRepairMonitor(q, self.es, "mysql")
        self.loop.monitor.record_step(0, q, self.es)

    def plans(self, q, rejected=(), ordinary=()):
        self.start(q)
        stamp = self.loop.monitor.ledger_stamp()
        before = deepcopy(self.es)
        plans = self.loop._recover_fk(self.ctx, ordinary, rejected)
        self.assertEqual(stamp, self.loop.monitor.ledger_stamp())
        self.assertEqual(before, self.es)
        self.assertFalse(hasattr(self.loop, "audit"))
        self.assertFalse(self.loop._accepted_states)
        return plans

    def accept(self, q, candidate):
        self.start(q)
        return self.loop._verify_repair_candidate(
            q, candidate, self.es, SQLParser("mysql"), self.validator, True
        )[0]

    def test_unreachable_higher_ranked_owner_and_named_source(self):
        for ref in ("o.district_id", "account.district_id", "district_id"):
            q = self.sql.replace("o.district_id", ref)
            (plan,) = self.plans(q)
            self.assertEqual(plan.table, "account")
            self.assertTrue(self.accept(q, plan.sql))
            for bad in (
                plan.sql.replace("33333", "0"),
                plan.sql.replace("account_id", "num"),
                plan.sql.replace("INNER JOIN", "LEFT JOIN"),
                plan.sql.replace("`account`", "`archive`"),
            ):
                self.assertFalse(self.accept(q, bad))
            self.assertFalse(self.plans(q, [plan.sql.replace("INNER JOIN", "INNER   JOIN")]))
        self.cfg.structural_rules["fk_plan_recovery"] = False
        self.assertFalse(self.plans(self.sql))
        self.assertFalse(self.accept(self.sql, plan.sql))

    def test_cannot_create_a_second_role_or_overwrite_a_hidden_alias(self):
        self.assertFalse(self.plans("SELECT account.district_id FROM account a"))
        self.assertFalse(self.plans("WITH account AS (SELECT 1 id) " + self.sql))
        self.assertFalse(
            self.plans(
                "SELECT o.id FROM orders o WHERE EXISTS (SELECT account.district_id FROM orders d)"
            )
        )
        self.db.single_column_fks = frozenset()
        self.assertFalse(self.plans(self.sql))

    def test_reverse_path_needs_unique_destination(self):
        self.db.columns["account"].add("order_id")
        self.db.foreign_keys = [(("account", "order_id"), ("orders", "id"))]
        self.assertFalse(self.plans(self.sql))
        self.db.primary_keys["account"] = {"order_id"}
        self.assertEqual(len(self.plans(self.sql)), 1)

    def test_two_providers_keep_both_witnesses_and_disallow_mixed_keys(self):
        self.db = schema(
            {
                "t": {"id", "p", "q"},
                "u": {"id", "k"},
                "v": {"id", "k"},
                "a": {"id", "label"},
                "b": {"id", "label"},
            },
            [
                ((t, x), (u, "id"))
                for t, x, u in [("t", "p", "u"), ("u", "k", "a"), ("t", "q", "v"), ("v", "k", "b")]
            ],
        )
        q = "SELECT x.label FROM t x"
        plans = self.plans(q)
        self.assertEqual({p.table for p in plans}, {"a", "b"})
        for p in plans:
            self.assertTrue(self.accept(q, p.sql))
        b = next(p for p in plans if p.table == "b")
        self.assertFalse(self.accept(q, b.sql.replace("`q`", "`p`")))
        old = fk_choices(q, self.es, self.db)
        self.assertTrue(old)
        self.assertEqual(self.plans(q, ordinary=old), [])

    def test_every_distinct_key_subset_without_splitting_repeated_reads(self):
        grants = [{"binding_key": i} for i in (1, 1, 2, 3, 4)]
        groups = list(selections(grants))
        self.assertEqual(len(groups), 15)
        self.assertTrue(
            all(sum(g["binding_key"] == 1 for g in group) in (0, 2) for group in groups)
        )
        self.db = catalog()
        self.db.columns["category"].add("amount")
        q = "SELECT i.label,i.label,i.amount FROM item i"
        plans = self.plans(q)
        self.assertEqual([p.mode for p in plans], ["complete", "partial", "partial"])
        for p in plans:
            self.assertTrue(self.accept(q, p.sql))
            self.assertIn(p.sql.count("i.label"), (0, 2))
        self.assertFalse(self.accept(q, plans[0].sql.replace("`category`.label", "i.label", 1)))

    def test_unwritable_on_endpoint_does_not_erase_projection_edit(self):
        self.db = catalog()
        self.db.columns["category"].add("amount")
        q = "SELECT i.label FROM item i JOIN audit a ON i.amount+0=a.id"
        (p,) = self.plans(q)
        self.assertEqual(p.mode, "partial")
        self.assertIn("ON i.amount+0=a.id", p.sql)
        self.assertTrue(self.accept(q, p.sql))
        self.assertFalse(self.accept(q, p.sql.replace("i.amount", "`category`.amount")))

    def test_joint_drafts_only_close_disjoint_blocks(self):
        self.db = catalog()
        for n in (2, 3, 4):
            q = union(n)
            (p,) = self.plans(q)
            self.assertEqual(p.mode, "joint")
            self.assertEqual(p.sql.count("JOIN `category`"), n)
            self.assertTrue(self.accept(q, p.sql))
            for bad in (
                p.sql.replace("WHERE i0.extra>0", ""),
                p.sql.replace("=a.id", "=i0.id", 1),
                p.sql.replace("UNION ALL", "UNION", 1),
            ):
                self.assertFalse(self.accept(q, bad))
            self.assertFalse(self.plans(q + " AND i1.absent>0"))
        nested = "SELECT i.label FROM item i WHERE EXISTS (SELECT j.label FROM item j)"
        self.assertNotIn("joint", [p.mode for p in self.plans(nested)])

    def test_never_reopens_protected_interfaces_or_a_stale_snapshot(self):
        self.db = catalog()
        self.assertFalse(self.plans(union(2).replace("SELECT i1.label", "SELECT i1.label,1")))
        self.start(union(2))
        self.ctx.current_sql += " "
        self.assertFalse(self.loop._recover_fk(self.ctx, [], []))

    def test_queued_binding_and_terminal_extension_keep_priority(self):
        import test_foreign_slot

        from postsqlfix.repair.mysql_hints import retry_bindings

        fixture = test_foreign_slot.ForeignSlotTests()
        fixture.setUp()
        self.addCleanup(fixture.doCleanups)
        self.db = fixture.sc
        q = fixture.sql.replace("p.host", "p.host,p.vif")
        self.assertIsNotNone(fixture.plan(q))
        self.start(q)
        self.loop.sql_executor = Script()
        self.assertFalse(self.loop._recover_fk(self.ctx, [], []))
        self.db.source_extensions = ()
        self.assertTrue(self.plans(q))
        # An existing local spelling menu also gets its original attempt.
        self.db = distractor()
        self.db.columns["orders"].add("district_ids")
        self.start(self.sql)
        local = retry_bindings(self.sql, self.es, self.db)
        self.assertTrue(local)
        self.assertFalse(self.loop._recover_fk(self.ctx, local, []))

    def test_no_unlicensed_companion_or_unrelated_filter(self):
        self.db = catalog()
        q = union(2)
        (p,) = self.plans(q)
        self.assertFalse(self.accept(q, p.sql.replace("i1.extra>0", "i1.extra>1")))
        self.assertFalse(self.accept(q, p.sql.replace("i0`.`ref`", "i0`.`extra`")))
        self.assertFalse(self.accept(q, p.sql.replace("a.id", "a.bad", 1)))

    def test_recovery_can_reach_a_valid_late_key(self):
        # All 33 paths have the same endpoint but different role keys.
        names = [f"r{i:02d}" for i in range(33)]
        self.db = schema(
            {"t": {"id", *names}, "u": {"id", "label"}}, [(("t", n), ("u", "id")) for n in names]
        )
        q = "SELECT x.label FROM t x"
        self.start(q)
        grants = self.es[0].context["fk_paths"]
        self.assertEqual(len(grants), 33)
        old = fk_choices(q, self.es, self.db)
        self.assertEqual(len(old), 8)
        rejected = [old[0].sql.replace("`r00`", f"`{n}`") for n in names[:-1]]
        (p,) = self.plans(q, rejected)
        self.assertIn("`r32`", p.sql)
        self.assertTrue(self.accept(q, p.sql))

    def test_one_ballot_one_attempt_for_whole_batch(self):
        self.db = catalog()
        for cap in (1, 5):
            q = union(3)
            client = Script([1], ["give up"])
            loop = RepairOrchestrator(
                client,
                "mysql",
                llm_client=client,
                dialect_config=self.cfg,
                max_candidates_per_state=cap,
                k_max=None,
            )
            ctx = RepairContext(
                "all labels",
                q,
                "test",
                self.db,
                dialect="mysql",
                execution_error="Error executing SQL: 1054 (42S22): Unknown column",
            )
            loop.repair(ctx)
            self.assertIn("together", client.calls[0][1])
            self.assertEqual(loop.audit["attempts"], min(2, cap))
            self.assertEqual(loop.audit["accepted"], int(cap > 1))
            if cap == 1:
                self.assertEqual(ctx.current_sql, q)
            else:
                self.assertIn("Apply together", client.calls[1][1])
                self.assertEqual(ctx.current_sql.count("JOIN `category`"), 3)
