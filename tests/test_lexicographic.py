import unittest

from postsqlfix.diagnostics.error_model import ValidationError
from postsqlfix.repair.lexicographic import LexMonitor, LexRepairOrchestrator
from postsqlfix.repair.repair_orchestrator import RepairOrchestrator
from postsqlfix.temporal.repair_monitor import TemporalRepairMonitor


def issue(layer, name):
    return ValidationError(layer, name, "SELECT", name, target=name)


def start(cls, errors):
    m = cls("SELECT 1", errors, "mysql")
    m.record_step(0, "SELECT 1", errors)
    return m


class LexTests(unittest.TestCase):
    def test_progress_and_history(self):
        a, b, c, d = [issue(x, n) for x, n in zip(["alpha", "beta", "gamma", "gamma"], "abcd")]
        m = start(LexMonitor, [a])
        self.assertIs(RepairOrchestrator(llm_client=object()).monitor_type, TemporalRepairMonitor)
        self.assertIs(LexRepairOrchestrator.monitor_type, LexMonitor)
        self.assertIsNotNone(start(TemporalRepairMonitor, [a]).assess([a], [b, c], {})[2])
        self.assertIsNone(m.assess([a], [b, c], {})[2])
        m.accept_transition({}, None, "SELECT 2", [b, c])
        self.assertIsNone(m.assess([b, c], [c, d], {})[2])
        m.accept_transition({}, None, "SELECT 3", [c, d])
        self.assertTrue(m.check_liveness()["converging"])
        self.assertIn("reintroduces", m.assess([c, d], [a], {})[2])
        self.assertIsNotNone(m.assess([c, d], [issue("beta", "new")], {})[2])
        self.assertIsNone(m.assess([c, d], [], {})[2])

    def test_tie_unknown_duplicate_and_stale_input(self):
        b = issue("beta", "b")
        c = issue("gamma", "c")
        m = start(LexMonitor, [b, b])
        self.assertEqual(m._progress_rank([b, b]), (0, 1, 0))
        self.assertIsNotNone(m.assess([b, b], [issue("other", "bad")], {})[2])
        self.assertIsNotNone(m.assess([b, b], [issue("beta", "different")], {})[2])
        self.assertIn("stale", m.assess([c], [c], {})[2])
        self.assertIsNone(m.assess([b], [c, c], {})[2])
        self.assertIn("terminal", start(LexMonitor, []).assess([], [], {})[2])
