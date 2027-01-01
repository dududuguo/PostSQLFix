"""Two independent SQL blocks under a shared FK proposal budget."""

import sqlite3
import unittest
from copy import deepcopy

from test_fk_prompt_catalog import catalog
from test_mysql_branch_review import Script

from postsqlfix.api.validator_api import verified_output
from postsqlfix.core.sql_parser import SQLParser
from postsqlfix.diagnostics.dialect.loader import load_dialect_config
from postsqlfix.repair.fk_choices import fk_choices
from postsqlfix.repair.repair_context import RepairContext
from postsqlfix.repair.repair_orchestrator import RepairOrchestrator
from postsqlfix.temporal.repair_monitor import TemporalRepairMonitor
from postsqlfix.validation.validator import HierarchicalValidator


class QueryRunner:
    """The fixture uses the SQL subset shared by MySQL and SQLite."""

    def __init__(self, db):
        self.db, self.executions = db, []

    def execute(self, sql):
        self.executions.append(sql)
        try:
            return self.db.execute(sql).fetchall(), None
        except sqlite3.Error as err:
            return None, "Error executing SQL: " + str(err)


class ClosingFKTests(unittest.TestCase):
    query = (
        "SELECT i.label FROM item i WHERE i.extra>0 UNION ALL "
        "SELECT j.label FROM item j WHERE j.extra>1"
    )

    def setUp(self):
        self.schema = catalog()
        self.cfg = deepcopy(load_dialect_config("mysql", profile="beaver"))
        self.validator = HierarchicalValidator(self.schema, "mysql", dialect_config=self.cfg)
        self.errors = self.validator.validate_sql(self.query).errors
        self.db = sqlite3.connect(":memory:")
        self.addCleanup(self.db.close)
        self.db.executescript("""
            CREATE TABLE item(id INT PRIMARY KEY, ref INT, extra INT);
            CREATE TABLE bridge(id INT PRIMARY KEY, ref INT);
            CREATE TABLE category(id INT PRIMARY KEY, label INT);
            INSERT INTO item VALUES (1,10,1),(2,20,2);
            INSERT INTO bridge VALUES (10,100),(20,200);
            INSERT INTO category VALUES (100,43),(200,87);
        """)
        self.runner = QueryRunner(self.db)
        with self.assertRaises(sqlite3.OperationalError):
            self.db.execute(self.query)

    def run_case(self, letters, *, total=2, depth=5, per=5):
        client = Script(letters, [self.query])
        loop = RepairOrchestrator(
            self.runner, "mysql", llm_client=client, dialect_config=self.cfg,
            k_max=total, max_candidates_per_state=per,
        )
        ctx = RepairContext("all labels", self.query, "db", self.schema,
            validation_errors=self.errors, execution_error="1054", max_iterations=depth)
        loop.repair(ctx)
        return loop, ctx, client.calls

    def published(self, loop, ctx):
        final = ctx.current_sql
        self.assertEqual(verified_output(self.query, "1054", final, loop, self.runner), (final, None))
        self.assertEqual(self.db.execute(final).fetchall(), [(43,), (87,), (87,)])
        self.assertEqual(len(loop.monitor.resolved), 2)
        self.assertEqual(loop.audit["stop"], "success")

    def test_final_total_requires_a_complete_plan(self):
        loop, ctx, calls = self.run_case([1])
        self.assertEqual([c[0] for c in calls], ["full", "menu"])
        self.assertNotIn("Apply together", calls[0][1])
        self.assertIn("Apply together", calls[1][1])
        self.assertEqual(calls[1][2], 1)
        self.assertEqual((loop.audit["attempts"], loop.audit["accepted"]), (2, 1))
        self.published(loop, ctx)
        self.assertEqual(self.runner.executions, [ctx.current_sql])

    def test_final_depth_gets_the_joint_draft_on_first_prompt(self):
        loop, ctx, calls = self.run_case([1], total=None, depth=1)
        self.assertIn("Apply together", calls[0][1])
        self.assertIn(ctx.current_sql, calls[0][1])
        self.published(loop, ctx)

    def test_invalid_letter_charges_and_refreshes_the_old_queue(self):
        loop, ctx, calls = self.run_case([None, 1], total=3)
        self.assertEqual([c[2] for c in calls[1:]], [2,1])
        self.assertNotIn("Apply together", calls[1][1])
        self.assertIn("Apply together", calls[2][1])
        self.assertEqual([e["accepted"] for e in loop.audit["events"]], [False, False, True])
        self.assertEqual(len(loop.monitor.steps), 2)
        self.published(loop, ctx)
        self.assertEqual(self.runner.executions, [ctx.current_sql])

    def test_local_cap_resets_and_does_not_force_joint(self):
        loop, ctx, calls = self.run_case([1,1], total=None, per=2)
        self.assertNotIn("Apply together", calls[1][1])
        self.assertEqual([(e["state"],e["attempt"]) for e in loop.audit["events"]],
                         [(0,1),(0,2),(1,1),(1,2)])
        self.published(loop, ctx)

    def test_decline_does_not_reopen_the_menu_or_execute(self):
        loop, ctx, calls = self.run_case([0], total=3)
        self.assertEqual([c[0] for c in calls], ["full","menu","full"])
        self.assertNotIn("Apply together", calls[2][1])
        self.assertFalse(loop.monitor.resolved)
        self.assertEqual(ctx.current_sql, self.query)
        self.assertEqual(self.runner.executions, [])

    def prepared(self):
        loop = RepairOrchestrator(self.runner, "mysql", llm_client=Script(),
            dialect_config=self.cfg, k_max=2)
        ctx = RepairContext("labels",self.query,"db",self.schema,validation_errors=self.errors)
        loop.monitor = TemporalRepairMonitor(self.query,self.errors,"mysql")
        loop.monitor.record_step(0,self.query,self.errors)
        loop.audit = {"attempts":1,"state_attempts":1}
        return loop, ctx, fk_choices(self.query,self.errors,self.schema,lambda _: True)

    def test_preview_cannot_reinstall_a_rejected_image_or_spend_a_trial(self):
        loop, ctx, ordinary = self.prepared()
        stamp = loop.monitor.ledger_stamp()
        before = deepcopy(loop.audit)
        (joint,) = loop._recover_fk(ctx,ordinary,[])
        self.assertEqual(joint.mode, "joint")
        self.assertEqual(loop._recover_fk(ctx,ordinary,[joint.sql]), [])
        self.assertEqual(loop._recover_fk(ctx,ordinary,[joint.sql.replace("INNER JOIN","INNER   JOIN")]), [])
        self.assertEqual(loop._recover_fk(ctx,[object()],[]), [])
        self.assertEqual(stamp,loop.monitor.ledger_stamp())
        self.assertEqual(before, loop.audit)
        self.assertEqual(self.runner.executions, [])

    def test_joint_approval_cannot_be_reused_for_a_different_predicate_or_role(self):
        loop, ctx, ordinary = self.prepared()
        (joint,) = loop._recover_fk(ctx,ordinary,[])
        for bad in (
            joint.sql.replace("extra>1", "extra>2"),
            joint.sql.replace("`j`.`ref`", "`j`.`id`"),
            joint.sql.replace("UNION ALL", "UNION"),
            joint.sql.replace("INNER JOIN", "LEFT JOIN",1),
        ):
            self.assertNotEqual(bad, joint.sql)
            self.assertFalse(loop._verify_repair_candidate(self.query, bad, self.errors,
                SQLParser("mysql"), self.validator, True)[0])
            self.assertFalse(loop.monitor.resolved)
            self.assertEqual(self.runner.executions, [])
