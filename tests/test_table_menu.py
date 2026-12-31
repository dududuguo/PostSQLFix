import io
import unittest
from contextlib import redirect_stdout
from dataclasses import replace
from unittest.mock import Mock

from postsqlfix.analysis.mysql_lookup import LookupEdge, LookupPlan, lookup_prompt
from postsqlfix.core.cqs import FormalSchema
from postsqlfix.diagnostics.dialect.loader import load_dialect_config
from postsqlfix.repair.repair_context import RepairContext
from postsqlfix.repair.repair_orchestrator import RepairOrchestrator
from postsqlfix.repair.table_menu import table_choices
from postsqlfix.validation.validator import HierarchicalValidator


class Picker:
    structured_choices = True

    def __init__(self, choice, draft):
        self.choice = choice
        self.draft = draft
        self.menus = []

    def fix_sql(self, **kwargs):
        return self.draft

    def choose_lookup(self, prompt, temperature, *, option_count):
        self.menus.append((prompt, option_count))
        return self.choice


class SourceTests(unittest.TestCase):
    q = "SELECT d.code, d.title FROM dept d WHERE d.code > 0"

    def setUp(self):
        cols = {"sis_dept": {"code", "title"}, "alt_dept": {"code"}, "unrelated": {"code", "title"}}
        self.sc = FormalSchema(
            set(cols), cols, {}, [], {(t, c): "int" for t in cols for c in cols[t]}
        )
        self.cfg = load_dialect_config("mysql", profile="beaver")
        self.val = HierarchicalValidator(self.sc, "mysql", dialect_config=self.cfg)

    def options(self, q, keep=None):
        return table_choices(q, self.val.validate_sql(q).errors, self.sc, keep)

    def test_one_target_every_site(self):
        q = "SELECT dept.code FROM dept UNION ALL SELECT x.title FROM dept x"
        (p,) = self.options(q)
        self.assertEqual(
            p.sql,
            "SELECT dept.code FROM `sis_dept` AS `dept` UNION ALL SELECT x.title FROM `sis_dept` x",
        )
        self.assertEqual(self.options(q, lambda s: False), [])
        self.assertEqual(self.options(q.replace("x.title", "x.absent")), [])

    def test_unsupported_and_capture(self):
        for q in [
            "SELECT d.* FROM dept d",
            "SELECT code FROM dept d",
            "SELECT d.code FROM db.dept d",
            "SELECT 1 FROM dept d",
            "SELECT d.code FROM dept d JOIN sis_dept s USING (code)",
            "WITH sis_dept AS (SELECT 1 AS title) SELECT d.title FROM dept d",
            "SELECT d.title FROM dept d WHERE EXISTS (SELECT d.code)",
            "SELECT d.title FROM sis_dept d",
        ]:
            self.assertEqual(self.options(q), [], q)

    def test_budget_and_receipt(self):
        for draft, choice, budget, count, accepted in [
            ("give up", 1, 1, 0, False),
            ("give up", 0, 2, 1, False),
            ("give up", 1, 2, 1, True),
            (self.q, 1, 3, 0, False),
            (self.q, 1, 4, 1, True),
        ]:
            picker = Picker(choice, draft)
            db = Mock()
            db.execute.return_value = ([(1, 2)], None)
            loop = RepairOrchestrator(
                db,
                "mysql",
                llm_client=picker,
                dialect_config=self.cfg,
                k_max=budget,
                max_candidates_per_state=5,
            )
            ctx = RepairContext("department titles", self.q, "db", self.sc, execution_error="1146")
            with redirect_stdout(io.StringIO()):
                loop.repair(ctx)
            self.assertEqual(len(picker.menus), count, loop.audit)
            self.assertLessEqual(loop.audit["attempts"], budget)
            self.assertEqual(ctx.current_sql != self.q, accepted, loop.audit)
            if accepted:
                self.assertTrue(db.execute.called)
                self.assertEqual(loop.audit["events"][-1]["proposal"], "table_retry")
                self.assertIn("sis_dept", ctx.current_sql)

    def test_key_contrast_tracks_current_letters(self):
        a = LookupPlan(
            0, "s.units", "s", "units", LookupEdge("src", "term_key", "term", "term_key", 5, 10)
        )
        b = replace(a, edge=LookupEdge("src", "year_key", "term", "year_key", 5, 10))
        for plans, letter in [([a, b], "A"), ([b, a], "B")]:
            self.assertIn(letter + " uses the key named for", lookup_prompt(plans, "q", "units"))
        for plans in ([a], [a, a], [a, replace(b, block=1)]):
            self.assertNotIn("key named for", lookup_prompt(plans, "q", "units"))

    def test_ledger_veto_before_choice_is_not_an_attempt(self):
        from unittest.mock import patch

        from postsqlfix.temporal.repair_monitor import TemporalRepairMonitor

        picker = Picker(1, "give up")
        loop = RepairOrchestrator(Mock(), "mysql", llm_client=picker, dialect_config=self.cfg)
        ctx = RepairContext("department titles", self.q, "db", self.sc, execution_error="1146")

        def reject(preview, *args, **kwargs):
            self.assertIsNot(preview, loop.monitor)
            preview.regression_intercept_count += 1
            return set(), set(), "Candidate reintroduces a previously resolved violation"

        with patch.object(
            TemporalRepairMonitor, "assess", autospec=True, side_effect=reject
        ) as gate:
            with redirect_stdout(io.StringIO()):
                loop.repair(ctx)
        self.assertTrue(gate.called)
        self.assertEqual(loop.monitor.regression_intercept_count, 0)
        self.assertEqual(loop.audit["attempts"], 1)
        self.assertEqual(picker.menus, [])
        self.assertEqual(ctx.current_sql, self.q)
