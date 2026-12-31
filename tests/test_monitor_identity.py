import io
import unittest
from contextlib import redirect_stdout
from unittest.mock import Mock

from postsqlfix.core.cqs import FormalSchema
from postsqlfix.core.sql_parser import SQLParser
from postsqlfix.repair.repair_orchestrator import RepairOrchestrator
from postsqlfix.temporal.identity import violation_key
from postsqlfix.validation.validator import HierarchicalValidator


class MonitorIdentityTests(unittest.TestCase):
    def setUp(self):
        schema = FormalSchema({"t"}, {"t": {"a", "b"}}, {}, [], {})
        self.validator = HierarchicalValidator(schema, "mysql")
        self.parser = SQLParser("mysql")
        self.db = Mock()
        self.db.execute.return_value = ([(1,)], None)
        self.loop = RepairOrchestrator(self.db, "mysql", llm_client=Mock())

    def errors(self, sql):
        return self.validator.validate_sql(sql).errors

    def keys(self, sql):
        return {violation_key(e) for e in self.errors(sql)}

    def propose(self, old, new):
        with redirect_stdout(io.StringIO()):
            return self.loop._verify_repair_candidate(
                old, new, self.errors(old), self.parser, self.validator
            )

    def test_identity_ignores_alias_and_message_but_keeps_self_join_roles(self):
        old = self.errors("SELECT x.bad FROM t x")[0]
        new = self.errors("SELECT y.BAD FROM t y")[0]
        new.message = "new diagnostic text"
        self.assertEqual(violation_key(old), violation_key(new))
        self.assertEqual(len(self.keys("SELECT x.bad, x.bad FROM t x")), 1)
        self.assertEqual(len(self.keys("SELECT x.bad, y.bad FROM t x JOIN t y ON x.a=y.a")), 2)

    def test_equal_targets_in_sibling_blocks_are_independent(self):
        sql = "SELECT (SELECT x.bad FROM t x), (SELECT x.bad FROM t x)"
        partial = sql.replace("x.bad", "x.a", 1)
        self.assertEqual(len(self.keys(sql)), 2)
        self.assertTrue(self.propose(sql, partial)[0])
        self.assertEqual(len(self.loop.monitor.resolved), 1)
        self.assertFalse(self.loop.monitor.check_safety())
        self.assertIn("expressions[1]", self.loop.monitor.get_strategic_prompt())
        self.assertNotIn("expressions[2]", self.loop.monitor.get_strategic_prompt())
        self.assertTrue(self.propose(partial, partial.replace("x.bad", "x.b"))[0])
        self.assertEqual(len(self.loop.monitor.resolved), 2)

    def test_cte_does_not_hide_same_fault_in_outer_query(self):
        sql = "WITH q AS (SELECT x.bad FROM t x) SELECT x.bad FROM t x"
        self.assertEqual(len(self.keys(sql)), 2)

    def test_distinct_grouping_violations_in_two_ctes(self):
        sql = (
            "WITH p AS (SELECT a,b,COUNT(*) FROM t GROUP BY a), "
            "q AS (SELECT a,b,COUNT(*) FROM t GROUP BY a) "
            "SELECT * FROM p JOIN q ON p.a=q.a"
        )
        self.assertEqual(len(self.keys(sql)), 2)
        self.assertFalse(
            self.propose(
                sql, sql.replace("GROUP BY a", "GROUP BY a,b", 1).replace("SELECT *", "SELECT 1")
            )[0]
        )
        self.assertTrue(self.propose(sql, sql.replace("GROUP BY a", "GROUP BY a,b", 1))[0])

    def test_stale_diagnostics_cannot_turn_a_binding_edit_into_execution_only(self):
        sql = "SELECT x.bad FROM t x"
        self.assertFalse(self.propose(sql, "SELECT x.other FROM t x")[0])
        valid, details = self.loop._verify_repair_candidate(
            sql, "SELECT 1 FROM t x", [], self.parser, self.validator
        )
        self.assertFalse(valid)
        self.assertIn("stale diagnostics", details["reason"])
        self.db.execute.assert_not_called()
        self.assertFalse(self.loop.monitor.resolved)

    def test_strict_descent_does_not_override_regression(self):
        original = "SELECT x.old_col, x.foo, x.bar FROM t x"
        partial = "SELECT x.a, x.foo, x.bar FROM t x"
        regression = "SELECT x.a, x.OLD_COL, x.b FROM t x"
        fixed = "SELECT x.a, x.a, x.b FROM t x"
        self.assertTrue(self.propose(original, partial)[0])
        monitor = self.loop.monitor
        snapshot = monitor.resolved.copy()
        self.assertEqual(len(snapshot), 1)
        for _ in range(2):
            valid, details = self.propose(partial, regression)
            self.assertFalse(valid)
            self.assertIn("reintroduces", details["reason"])
        self.assertEqual(monitor.regression_intercept_count, 1)
        self.assertFalse(self.propose(original, fixed)[0])
        self.db.execute.assert_not_called()
        self.assertEqual(snapshot, monitor.resolved)
        self.assertEqual([s.sql for s in monitor.steps], [original, partial])
        self.assertTrue(self.propose(partial, fixed)[0])
        self.db.execute.assert_called_once_with(fixed)
        self.assertEqual(len(monitor.resolved), 3)

    def test_failed_execution_does_not_commit_or_cache_a_rejection(self):
        sql, fixed = "SELECT x.bad FROM t x", "SELECT x.a FROM t x"
        self.db.execute.side_effect = [(None, "timeout"), ([(1,)], None)]
        self.assertFalse(self.propose(sql, fixed)[0])
        self.assertFalse(self.loop.monitor.resolved)
        self.assertEqual(len(self.loop.monitor.steps), 1)
        self.assertTrue(self.propose(sql, fixed)[0])
        self.assertEqual(len(self.loop.monitor.resolved), 1)
        self.assertEqual(len(self.loop.monitor.steps), 2)

    def test_cache_is_exact_on_locks_history_and_snapshot(self):
        q, bad = "SELECT x.bad FROM t x", "SELECT x.other FROM t x"
        self.db.join_snapshot = 1
        self.assertFalse(self.propose(q, bad)[0])
        monitor = self.loop.monitor
        monitor.assess = Mock(wraps=monitor.assess)
        self.assertFalse(self.propose(q, bad)[0])
        monitor.assess.assert_not_called()
        old = next(iter(self.keys("SELECT x.old FROM t x")))
        other = next(iter(self.keys(bad)))
        monitor._lift_bindings[other] = old
        self.assertFalse(self.propose(q, bad)[0])
        monitor.resolved[old] = "retired earlier"
        self.assertIn("reintroduces", self.propose(q, bad)[1]["reason"])
        self.db.join_snapshot = 2
        self.assertFalse(self.propose(q, bad)[0])
        self.assertEqual(monitor.assess.call_count, 3)
        self.db.execute.assert_not_called()

    def test_rollback_refusal_does_not_block_another_branch(self):
        q, fixed = "SELECT x.bad FROM t x", "SELECT x.a FROM t x"
        self.loop._accepted_states.add(self.loop._sql_state_key(fixed, "mysql"))
        self.assertFalse(self.propose(q, fixed)[0])
        self.assertFalse(self.loop._rejections)
        from postsqlfix.repair.bounded_recovery import fork

        self.loop = fork(self.loop)
        self.loop._accepted_states.clear()
        self.assertTrue(self.propose(q, fixed)[0])

    def test_snapshot_changed_during_execution_does_not_commit_or_cache(self):
        q, fixed = "SELECT x.bad FROM t x", "SELECT x.a FROM t x"
        self.db.join_snapshot = 1

        def drift(sql):
            self.db.join_snapshot = 2
            return [(1,)], None

        self.db.execute.side_effect = drift
        self.assertFalse(self.propose(q, fixed)[0])
        self.assertIsNone(self.loop.last_verified_execution)
        self.assertFalse(self.loop._rejections)
        self.assertEqual(len(self.loop.monitor.steps), 1)
        self.assertTrue(self.propose(q, fixed)[0])
        from postsqlfix.api.validator_api import verified_output

        self.assertEqual(verified_output(q, "1054", fixed, self.loop, self.db), (fixed, None))
        self.db.join_snapshot = 3
        self.assertEqual(verified_output(q, "1054", fixed, self.loop, self.db), (q, "1054"))

    def test_mysql_receipt_requires_the_original_outcome_and_stamp(self):
        from postsqlfix.api.validator_api import verified_output

        q, fixed = "SELECT x.bad FROM t x", "SELECT x.a FROM t x"
        self.assertTrue(self.propose(q, fixed)[0])

        def publish():
            return verified_output(q, "1054", fixed, self.loop, self.db)

        self.assertEqual(publish(), (fixed, None))
        self.loop.last_verified_execution = (fixed, "No result returned")
        self.assertEqual(publish(), (q, "1054"))
        self.loop.last_verified_execution = (fixed, None)
        self.loop._verified_state = None
        self.assertEqual(publish(), (q, "1054"))
        del self.loop.last_verified_execution
        self.assertEqual(publish(), (q, "1054"))
        self.db.execute.assert_called_once_with(fixed)

    def test_commit_rechecks_locks_and_progress(self):
        q = "SELECT x.bad FROM t x"
        self.assertFalse(self.propose(q, "SELECT x.other FROM t x")[0])
        m = self.loop.monitor
        before = m.ledger_stamp()
        orphan = next(iter(self.keys("SELECT x.gone FROM t x")))
        with self.assertRaisesRegex(ValueError, "lock"):
            m.accept_transition({orphan: orphan}, None, "SELECT x.a FROM t x", [])
        with self.assertRaisesRegex(ValueError, "strictly"):
            m.accept_transition({}, None, q, self.errors(q))
        self.assertEqual(before, m.ledger_stamp())

    def test_fork_cannot_widen_parent_or_own_prescribed_edit(self):
        from postsqlfix.repair.bounded_recovery import fork

        sql = "SELECT a AS rank FROM t WHERE b>0"
        illegal = "SELECT 1 FROM t WHERE b>0"
        self.assertFalse(self.propose(sql, illegal)[0])
        parent = self.loop
        child = fork(parent)
        child.monitor.steps[-1].error_objects[0].context["mysql_edit"] = (0, len(sql), illegal)
        self.loop = child
        self.assertFalse(self.propose(sql, illegal)[0])
        self.loop = parent
        self.assertFalse(self.propose(sql, illegal)[0])
        self.db.execute.assert_not_called()
        self.assertTrue(self.propose(sql, sql.replace("rank", "`rank`"))[0])

    def test_nested_grants_are_owned_by_each_step(self):
        from postsqlfix.temporal.repair_monitor import TemporalRepairMonitor

        q = "SELECT x.bad FROM t x"
        errors = self.errors(q)
        errors[0].context["menu"] = [{"sites": [1]}]
        m = TemporalRepairMonitor(q, errors)
        step = m.record_step(0, q, errors)
        errors[0].context["menu"][0]["sites"].append(2)
        self.assertEqual(step.error_objects[0].context["menu"], [{"sites": [1]}])
        self.assertTrue(m.current_diagnostics(errors))
        step.error_objects[0].context["menu"][0]["sites"].append(3)
        self.assertFalse(m.current_diagnostics(errors))
        with self.assertRaisesRegex(ValueError, "stale"):
            m.accept_transition({}, None, "SELECT x.a FROM t x", [])
        self.assertFalse(m.resolved)

    def test_cross_round_identity_and_retirement_are_branch_local(self):
        from postsqlfix.repair.bounded_recovery import fork

        first = "SELECT x.old_col, x.foo, x.bar FROM t x"
        partial = "SELECT x.a, x.foo, x.bar FROM t x"
        self.assertTrue(self.propose(first, partial)[0])
        parent = self.loop
        child = fork(parent)
        before = parent.monitor.ledger_stamp()
        child.monitor.steps[-1].error_objects[0].context["binding_key"] = ("other",)
        child.monitor.steps[0].error_objects.clear()
        child.monitor.resolved.clear()
        self.assertEqual(parent.monitor.ledger_stamp(), before)
        self.assertFalse(self.propose(partial, "SELECT x.a, x.OLD_COL, x.b FROM t x")[0])
        self.assertTrue(self.propose(partial, "SELECT x.a, x.b, x.b FROM t x")[0])

    def test_grant_drift_during_execution_rejects_before_commit(self):
        sql = "SELECT a AS rank FROM t"

        def drift(candidate):
            self.loop.monitor.steps[-1].error_objects[0].context.clear()
            return [(1,)], None

        self.db.execute.side_effect = drift
        ok, details = self.propose(sql, "SELECT a AS `rank` FROM t")
        self.assertFalse(ok)
        self.assertIn("changed", details["reason"])
        self.assertFalse(self.loop.monitor.resolved)
        self.assertEqual(len(self.loop.monitor.steps), 1)
        self.assertIsNone(self.loop.last_verified_execution)

    def test_lost_retirements_cannot_enable_recurrence(self):
        first = "SELECT x.old_col, x.foo, x.bar FROM t x"
        partial = "SELECT x.a, x.foo, x.bar FROM t x"
        regressed = "SELECT x.a, x.OLD_COL, x.b FROM t x"
        self.assertTrue(self.propose(first, partial)[0])
        m = self.loop.monitor
        m.resolved.clear()
        self.assertIsNotNone(m.assess(self.errors(partial), self.errors(regressed), {})[2])
        with self.assertRaises(ValueError):
            m.accept_transition({}, None, regressed, self.errors(regressed))
        self.assertEqual(m.steps[-1].sql, partial)

    def test_dormant_lift_lock_cannot_be_erased(self):
        from postsqlfix.temporal.repair_monitor import TemporalRepairMonitor

        initial = "SELECT x.bad, x.foo FROM t x"
        carried = "SELECT x.moved FROM t x"
        old, new = self.errors(initial), self.errors(carried)
        m = TemporalRepairMonitor(initial, old)
        m.record_step(0, initial, old)
        aliases = m.candidate_lift_bindings([(old[0], new[0])], new)
        m.accept_transition(aliases, None, carried, new)
        with self.assertRaisesRegex(ValueError, "lock"):
            m.record_step(2, "SELECT x.a FROM t x", [], aliases={})
        del m._lift_bindings[violation_key(old[0])]
        with self.assertRaises(ValueError):
            m.accept_transition(m._lift_bindings.copy(), None, "SELECT x.a FROM t x", [])
        self.assertEqual(m.steps[-1].sql, carried)
