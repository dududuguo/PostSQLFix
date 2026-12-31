from collections import Counter
from contextlib import redirect_stdout
from copy import deepcopy
from hashlib import sha256
from io import StringIO
from unittest import TestCase
from unittest.mock import Mock

from postsqlfix.core.cqs import FormalSchema
from postsqlfix.repair.bounded_recovery import Bills, Recovery, fork, state_key
from postsqlfix.repair.repair_context import RepairContext
from postsqlfix.repair.repair_orchestrator import RepairOrchestrator


class Engine:
    def execute(self, sql):
        return (None, "1054") if "bad" in sql else ([(1, 2)], None)


class RecoveryTests(TestCase):
    def setUp(self):
        cols = {"t": {"item_good", "price_good", "other"}}
        self.s = FormalSchema(set(cols), cols, {}, [], {})
        self.q = "SELECT x.item_bad,x.price_bad FROM t x"
        self.p = self.q.replace("x.item_bad", "x.other")
        self.row = dict(
            base=self.q,
            question="test",
            db="db",
            postsqlfix=self.q,
            base_error="1054",
            postsqlfix_error="1054",
            repair_audit=dict(
                published=False,
                stop="state_limit",
                accepted=1,
                per_state=5,
                initial_keys=2,
                attempts=6,
                state_attempts=5,
                partial_sql=self.p,
                events=[dict(state=0, attempt=1, accepted=True, kind="llm", sql=self.p)]
                + [dict(state=1, attempt=i, accepted=False, kind="llm") for i in range(1, 6)],
            ),
        )
        self.row["repair_audit"]["events"][0]["source"] = sha256(self.q.encode()).hexdigest()

    def test_untrusted_rejection_still_costs_but_does_not_block(self):
        baseline = Recovery(self.s, Engine()).run(self.row)
        a = self.row["repair_audit"]
        first = a["events"][0]
        a["events"].insert(0, dict(first, accepted=False, sql=baseline["trace"][0]["sql"]))
        first["attempt"] = 2
        a["attempts"] += 1
        result = Recovery(self.s, Engine()).run(self.row)
        self.assertEqual(result["status"], "rows")
        self.assertEqual(result["spent"], baseline["spent"] + 1)
        self.assertEqual(result["trace"][0]["attempt"], 3)

    def test_invalid_archive(self):
        for field, value in [("attempts", 6.0), ("accepted", True), ("rejected", 1), ("k_max", -1)]:
            row = deepcopy(self.row)
            row["repair_audit"][field] = value
            self.assertEqual(Recovery(self.s, Engine()).run(row)["status"], "ineligible")
        del self.row["repair_audit"]["events"][0]["source"]
        self.assertEqual(Recovery(self.s, Engine()).run(self.row)["status"], "prefix_changed")

    def test_depth_overflow_before_replay(self):
        a = self.row["repair_audit"]
        a.update(accepted=2, attempts=2, state_attempts=0)
        a["events"] = a["events"][:2]
        db = Mock()
        self.assertEqual(
            Recovery(self.s, db, max_iterations=1).run(self.row)["status"], "prefix_changed"
        )
        db.execute.assert_not_called()

    def test_frame_identity_is_not_a_budget_key(self):
        a, b = object(), object()
        edge = Recovery._edge
        self.assertNotEqual(edge(a, self.q, "fk"), edge(b, self.q, "fk"))
        self.assertNotEqual(edge(a, self.q, "fk"), edge(a, self.q, "dialect"))
        self.assertNotEqual(
            edge(a, self.q, "fk"), edge(a, self.q.replace("item_bad", "`item_bad`"), "fk")
        )
        self.assertEqual(edge(a, self.q, "fk"), edge(a, self.q, "fk"))

    def test_restore_and_accounting(self):
        before = deepcopy(self.row)
        result = Recovery(self.s, Engine()).run(self.row)
        self.assertEqual(result["status"], "rows")
        self.assertNotIn(self.p, result["path"])
        self.assertEqual([x["attempt"] for x in result["trace"]], [2, 1])
        self.assertEqual([x["retired"] for x in result["trace"]], [1, 2])
        self.assertEqual(result["spent"], 8)
        self.assertEqual(self.row, before)

    def test_repeated_same_frame_candidate_is_free_and_does_not_hide_next(self):
        class Repeated(Recovery):
            def _options(self, parent):
                if len(parent.monitor.steps) == 1:
                    for _ in range(2):
                        yield "fk", "SELECT x.item_bad,x.price_bad FROM t x WHERE 1=1"
                yield from super()._options(parent)

        result = Repeated(self.s, Engine()).run(self.row)
        self.assertEqual(result["status"], "rows")
        self.assertEqual([e["attempt"] for e in result["trace"]], [2, 3, 1])
        self.assertEqual([e["accepted"] for e in result["trace"]], [False, True, True])
        self.assertEqual(result["spent"], 9)

    def test_no_budget_refund(self):
        self.assertEqual(Recovery(self.s, Engine(), k_max=6).run(self.row)["status"], "no_room")
        for kw in [dict(k_max=7), dict(max_extra=1)]:
            r = Recovery(self.s, Engine(), **kw).run(self.row)
            self.assertEqual(r["spent"], 7)
            self.assertNotIn("sql", r)
        b = Bills(2, 6, 5, Counter({"parent": 1}), 1)
        self.assertTrue(b.debit("parent"))
        self.assertTrue(b.debit("sibling"))
        self.assertFalse(b.debit("parent"))
        self.assertEqual(b.spent, 3)

    def test_quote_repair_is_a_new_state_but_spacing_is_not(self):
        a = state_key("SELECT x.rank FROM t x")
        b = state_key("SELECT x.`rank` FROM t x")
        self.assertNotEqual(a, b)
        self.assertEqual(a, state_key("SELECT  x.rank  FROM t x"))
        charges = Bills(1, 4, 3, Counter({a: 1}), 1)
        self.assertTrue(charges.debit(b))
        self.assertFalse(charges.debit(a))

    def test_parent_at_limit_stays_closed(self):
        audit = self.row["repair_audit"]
        audit["events"] = [
            dict(state=0, attempt=i, accepted=False, kind="llm") for i in range(1, 5)
        ] + audit["events"][:2]
        audit["events"][4]["attempt"] = 5
        audit["state_attempts"] = 1
        result = Recovery(self.s, Engine()).run(self.row)
        self.assertEqual(result["trials"], 0)
        self.assertNotIn("sql", result)

    def test_abort_on_success_or_infrastructure_error(self):
        db = Mock()
        for reply in (([(1,)], None), (None, "No result returned"), (None, "timeout")):
            db.execute.return_value = reply
            self.assertEqual(Recovery(self.s, db).run(self.row)["status"], "base_changed")

    def test_stale_prefix_and_no_reuse(self):
        self.row["repair_audit"]["events"][0]["source"] = "wrong"
        r = Recovery(self.s, Engine())
        self.assertEqual(r.run(self.row)["status"], "prefix_changed")
        with self.assertRaises(RuntimeError):
            r.run(self.row)

    def test_dirty_execution_cannot_publish(self):
        db = Mock()
        db.execute.return_value = (None, "1054")
        result = Recovery(self.s, db).run(self.row)
        self.assertNotIn("sql", result)
        self.assertLessEqual(result["spent"], 10)

    def test_live_loop_does_not_inherit_a_sibling_history_or_ticket(self):
        client = Mock()
        client.fix_sql.side_effect = [self.p, "give up"]
        loop = RepairOrchestrator(Engine(), "mysql", llm_client=client, max_candidates_per_state=5)
        ctx = RepairContext("test", self.q, "db", self.s, execution_error="1054")
        with redirect_stdout(StringIO()):
            loop.repair(ctx)
            parent = loop.monitor
            prior = dict(parent.resolved)
            result = loop.recover_failed(ctx)
        self.assertEqual(result["status"], "rows")
        self.assertEqual(ctx.current_sql, self.p)
        self.assertIs(loop.monitor, parent)
        self.assertEqual(loop.monitor.resolved, prior)
        self.assertIsNone(loop.last_verified_execution)
        with self.assertRaises(ValueError):
            loop.recover_failed(ctx)
        child = fork(loop)
        child.monitor.resolved.clear()
        child.monitor._lift_bindings["a"] = "new"
        self.assertEqual(loop.monitor.resolved, prior)
        self.assertNotIn("a", loop.monitor._lift_bindings)
        self.assertEqual(client.fix_sql.call_count, 2)
