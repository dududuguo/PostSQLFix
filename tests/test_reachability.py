"""Use the real analyzer, selection, history and publication gates."""

import io
import unittest
from contextlib import redirect_stdout
from copy import deepcopy
from unittest.mock import Mock

from test_fk_prompt_catalog import catalog

from postsqlfix.api.validator_api import verified_output
from postsqlfix.diagnostics.dialect.loader import load_dialect_config
from postsqlfix.repair.fk_choices import fk_choices
from postsqlfix.repair.fk_continuation import continuation, follows, materialize
from postsqlfix.repair.repair_context import RepairContext
from postsqlfix.repair.repair_orchestrator import RepairOrchestrator
from postsqlfix.temporal.repair_monitor import TemporalRepairMonitor
from postsqlfix.validation.validator import HierarchicalValidator


class Menu:
    structured_choices = True
    direct_roles = True

    def __init__(self, sql):
        self.sql = sql
        self.calls = []

    def fix_sql(self, *args, **kwargs):
        self.calls.append("draft")
        return self.sql

    def choose_lookup(self, *args, **kwargs):
        self.calls.append("choose")
        return 1


def query(inner="audit a", left="a.id", prefix=""):
    return (
        f"SELECT {prefix}i.label FROM item AS i WHERE EXISTS "
        f"(SELECT 1 FROM {inner} WHERE {left} = i.label)"
    )


def exercise(q, engine, limit=5, error="1054", cfg=None):
    client = Menu(q)
    ctx = RepairContext("read label", q, "test", catalog(), dialect="mysql", execution_error=error)
    with redirect_stdout(io.StringIO()):
        loop = RepairOrchestrator(
            engine,
            "mysql",
            llm_client=client,
            max_candidates_per_state=5,
            k_max=limit,
            dialect_config=cfg or load_dialect_config("mysql", profile="beaver"),
        )
        loop.repair(ctx)
    result = verified_output(q, error, ctx.current_sql, loop, engine)
    return result, loop, client


class ReachabilityTests(unittest.TestCase):
    def setUp(self):
        self.db = Mock()
        self.db.execute.return_value = ([(1,)], None)
        self.schema = catalog()
        self.validator = HierarchicalValidator(self.schema, "mysql")

    def test_follow_exact_visible_owner(self):
        for q, suffix in [
            (query(), "a.id = `category`.label"),
            (query("category", "category.label"), "category.label = `psf_outer_0`.label"),
            (
                query("category", "category.label", "1 AS psf_outer_0, "),
                "category.label = `psf_outer_1`.label",
            ),
        ]:
            with self.subTest(q=q):
                (out, status), loop, client = exercise(q, self.db)
                self.assertIsNone(status)
                self.assertTrue(out.endswith(suffix + ")"), out)
                self.assertEqual(client.calls, ["draft", "choose"])
                self.assertEqual(
                    [len(loop.monitor._history_keys(s.error_objects)) for s in loop.monitor.steps],
                    [2, 1, 0],
                )
                self.assertEqual(len(loop.monitor.resolved), 2)
                self.assertEqual(loop.audit["events"][-1]["proposal"], "correlated_owner")
                self.assertEqual(loop.audit["attempts"], 3)
                self.assertEqual(loop.audit["certificate"], "rows")

    def test_no_free_attempt(self):
        q = query()
        result, loop, _ = exercise(q, self.db, limit=2)
        self.assertEqual(result, (q, "1054"))
        self.assertEqual((loop.audit["attempts"], loop.audit["accepted"]), (2, 1))
        self.assertEqual(loop.audit["stop"], "k_max")

    def test_failed_receipt_cannot_commit(self):
        q = query()
        self.db.execute.return_value = (None, "1054")
        result, loop, _ = exercise(q, self.db, limit=3)
        self.assertEqual(result, (q, "1054"))
        self.assertEqual(loop.audit["accepted"], 1)
        self.assertEqual(loop.audit["attempts"], 3)
        self.assertIsNone(loop.last_verified_execution)

    def test_visible_name_without_evidence_is_insufficient(self):
        q = query()
        errors = self.validator.validate_sql(q).errors
        mid = fk_choices(q, errors, self.schema)[0].sql
        pending = self.validator.validate_sql(mid).errors
        self.assertEqual(pending[0].context["qualifier_owners"], ("category",))
        monitor = TemporalRepairMonitor(mid, pending)
        monitor.record_step(0, mid, pending)
        self.assertIsNone(continuation(mid, pending, self.schema, monitor))
        monitor = TemporalRepairMonitor(q, errors)
        monitor.record_step(0, q, errors)
        monitor.record_step(1, mid, pending)
        self.assertIsNotNone(continuation(mid, pending, self.schema, monitor))
        bad = deepcopy(pending)
        bad[0].context["qualifier_owners"] = ("category", "audit")
        self.assertIsNone(continuation(mid, bad, self.schema, monitor))
        self.assertIsNone(continuation(q, pending, self.schema, monitor))

    def test_shadowed_outer_dest_remains_forbidden(self):
        q = query("category", "category.label")
        es = self.validator.validate_sql(q).errors
        ordinary = fk_choices(q, es, self.schema)[0]
        mid = ordinary.sql
        pending = self.validator.validate_sql(mid).errors
        m = TemporalRepairMonitor(q, es)
        m.record_step(0, q, es)
        m.record_step(1, mid, pending)
        forged = deepcopy(pending)
        forged[0].context["qualifier_owners"] = ("category",)
        self.assertIsNone(continuation(mid, forged, self.schema, m))
        self.assertNotEqual(materialize(q, ordinary, es, self.schema), mid)
        self.assertEqual(ordinary.sql, mid)

    def test_local_shadow_of_original_role_is_not_a_correlation(self):
        q = "SELECT i.label FROM item i WHERE EXISTS (SELECT 1 FROM category i WHERE i.label = 2)"
        es = self.validator.validate_sql(q).errors
        ordinary = fk_choices(q, es, self.schema)[0]
        self.assertEqual(materialize(q, ordinary, es, self.schema), ordinary.sql)

    def test_mixed_or_empty_permissions(self):
        grant = (True, True, 1, "label", {"a"}, set())
        self.assertTrue(follows((1, "label", "a"), [grant, grant]))
        self.assertFalse(follows((1, "label", "a"), []))
        for bad in [
            (True, True, 2, "label", {"a"}, set()),
            (True, True, 1, "label", {"a"}, {"a"}),
            (True, False, 1, "label", {"a"}, set()),
            (True, True, 1, "label", {"b"}, set()),
        ]:
            self.assertFalse(follows((1, "label", "a"), [grant, bad]))

    def test_original_success_never_repaired(self):
        q = "SELECT i.id FROM item i"
        self.assertEqual(exercise(q, self.db, error=None)[0], (q, None))
        self.assertEqual(self.db.execute.call_count, 0)
