"""FK retry examples are suggestions. These tests do not grant extra edits."""

from copy import deepcopy
from unittest import TestCase
from unittest.mock import Mock

from test_fk_prompt_catalog import SQL, catalog

from postsqlfix.diagnostics.dialect.loader import load_dialect_config
from postsqlfix.repair.fk_choices import fk_choices
from postsqlfix.repair.repair_context import RepairContext
from postsqlfix.repair.repair_orchestrator import RepairOrchestrator
from postsqlfix.temporal.repair_monitor import TemporalRepairMonitor
from postsqlfix.validation.validator import HierarchicalValidator


class RetryPrompt(TestCase):
    def launch(
        self,
        sql=SQL,
        *,
        retry=2,
        profile="beaver",
        rejected=(),
        stale=False,
        blocked=False,
        empty_menu=False,
    ):
        db = catalog()
        original = deepcopy(db)
        cfg = load_dialect_config("mysql", profile=profile)
        client = Mock()
        validator = HierarchicalValidator(db, "mysql", dialect_config=cfg)
        es = validator.validate_sql(sql).errors
        plans = fk_choices(sql, es, db)
        self.assertEqual(bool(plans), not empty_menu)
        ctx = RepairContext("Show labels", sql, "sample", db, dialect="mysql", validation_errors=es)
        loop = RepairOrchestrator(None, "mysql", llm_client=client, dialect_config=cfg)
        tip = sql + " LIMIT 5" if stale else sql
        loop.monitor = TemporalRepairMonitor(tip, es, "mysql")
        loop.monitor.record_step(0, tip, es)
        if blocked:
            loop._accepted_states.add(
                loop._sql_state_key(plans[0].sql, "mysql", cfg.native_call_spacing)
            )
        stamp = loop.monitor.ledger_stamp()
        before = set(loop._accepted_states)
        loop._call_llm_repair_with_temporal_guidance(
            ctx,
            "Retain the original filters.",
            retry_count=retry,
            previous_failure_reason="No menu edit was selected." if retry else None,
            rejected_sql=rejected,
        )
        self.assertEqual(stamp, loop.monitor.ledger_stamp())
        self.assertEqual(before, loop._accepted_states)
        self.assertEqual(ctx.current_sql, sql)
        self.assertEqual(original, db)
        self.assertEqual(client.fix_sql.call_count, 1)
        sent = client.fix_sql.call_args.kwargs
        self.assertEqual(sent["schema"], loop._format_schema(db, compact=True))
        self.assertIn(sql, sent["errors"])
        return sent["errors"], plans

    def test_offer_a_complete_multihop_draft_after_rejection(self):
        sql = SQL + " WHERE i.extra > 2 ORDER BY i.ref LIMIT 7"
        text, plans = self.launch(sql)
        self.assertIn(plans[0].sql.strip(), text)
        self.assertIn("No menu edit was selected.", text)
        self.assertIn("give up", text)
        self.assertIn("not been executed", text)
        self.assertIn("duplicate", text)
        self.assertEqual(text.count("WHERE i.extra > 2 ORDER BY i.ref LIMIT 7"), 2)

    def test_initial_and_unsupported_requests_are_unchanged(self):
        plain, _ = self.launch(profile=None, retry=0)
        self.assertEqual(self.launch(retry=0)[0], plain)
        plain, _ = self.launch(profile=None)
        self.assertEqual(self.launch(stale=True)[0], plain)
        self.assertEqual(self.launch(blocked=True)[0], plain)

    def test_already_failed_query_cannot_reappear_under_new_spacing(self):
        before, plans = self.launch(profile=None)
        failed = plans[0].sql.replace("INNER JOIN", "INNER    JOIN")
        text, _ = self.launch(rejected=(failed,))
        self.assertEqual(before, text)

    def test_a_remaining_error_is_not_advertised_as_clean(self):
        sql = SQL + " WHERE i.nonexistent > 0"
        before, _ = self.launch(sql, profile=None)
        text, plans = self.launch(sql)
        self.assertEqual(before, text)
        self.assertNotIn(plans[0].sql.strip(), text)

    def test_on_fix_also_resolves_its_dependent_grouping_error(self):
        sql = "SELECT i.label, COUNT(*) FROM item AS i JOIN audit a ON i.label=a.id GROUP BY i.id"
        initial, _ = self.launch(sql, retry=0, empty_menu=True)
        self.assertNotIn("Draft 1", initial)
        text, _ = self.launch(sql, empty_menu=True)
        self.assertIn("Draft 1", text)
        example = text.split("Draft 1\n", 1)[1].split("\n", 1)[0]
        cfg = load_dialect_config("mysql", profile="beaver")
        db = catalog()
        val = HierarchicalValidator(db, "mysql", dialect_config=cfg)
        before = val.validate_sql(sql).errors
        self.assertIn("GROUP_BY_INCONSISTENCY", {e.error_type for e in before})
        self.assertFalse(val.validate_sql(example).errors)
        self.assertIn("ON `category`.label=a.id GROUP BY i.id", example)
        from postsqlfix.repair.frame import check_frame

        def frame(terminal):
            return check_frame(
                sql,
                example,
                "mysql",
                before,
                allow_restructure=True,
                certified_lift=False,
                terminal=terminal,
                schema=db,
                mysql_config=cfg,
            )

        self.assertTrue(frame(False))
        self.assertFalse(frame(True))
        self.assertEqual(
            self.launch(sql, empty_menu=True, rejected=(example,))[0],
            self.launch(sql, empty_menu=True, profile=None)[0],
        )

    def test_on_fix_cannot_offer_a_draft_with_an_unresolved_second_read(self):
        sql = (
            "SELECT i.label, COUNT(*) FROM item AS i JOIN audit a "
            "ON i.label=a.id WHERE i.nonexistent>0 GROUP BY i.id"
        )
        self.assertEqual(
            self.launch(sql, empty_menu=True)[0], self.launch(sql, empty_menu=True, profile=None)[0]
        )
