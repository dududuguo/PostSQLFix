import hashlib
import sqlite3
from contextlib import redirect_stdout
from io import StringIO
from unittest import TestCase

from postsqlfix.api.validator_api import verified_output
from postsqlfix.core.cqs import FormalSchema
from postsqlfix.repair.frame import check_frame
from postsqlfix.repair.repair_context import RepairContext
from postsqlfix.repair.repair_orchestrator import RepairOrchestrator
from postsqlfix.repair.splice import previous_drafts, propose
from postsqlfix.repair.transactions import Operation, assemble, delta, extract, net, patch
from postsqlfix.validation.validator import HierarchicalValidator


class Transactions(TestCase):
    def test_net_undo_insert_and_delete(self):
        s = {("a",): 1, ("b",): 2}
        mid = {("a",): 3, ("b",): 4}
        t = {("a",): 1, ("c",): 3}
        self.assertEqual(net(s, [mid, t]), delta(s, t))
        self.assertEqual(patch(s, net(s, [mid, t])), t)
        self.assertFalse(net(s, [mid, s]))
        self.assertIsNone(patch(mid, delta(s, t)))
        self.assertEqual(s, {("a",): 1, ("b",): 2})

    def test_atomic_reads_and_ties(self):
        s = {("a",): 1, ("b",): 2}
        d = {("a",): 3, ("b",): 4}
        a, b = delta(s, d)
        left = Operation("A", (), (a,))
        right = Operation("B", (), (b,))
        group = Operation("both", (), (a, b))
        self.assertEqual(assemble(s, [left, right], [right, left]), d)
        self.assertIsNone(assemble(s, [left], [left, right]))
        self.assertIsNone(assemble(s, [left], [left, left]))
        self.assertIsNone(extract(s, d, [left, right, group]))
        self.assertIsNone(extract(s, {("a",): 3}, [group]))
        dep = Operation("D", ((a.pos, a.old),), (b,))
        self.assertIsNone(assemble(s, [dep, left], [dep, left]))
        self.assertIsNone(assemble(s, [dep, left], [left, dep]))
        self.assertIsNone(extract(s, d, [dep, left]))
        self.assertEqual(extract(s, d, [left, group]), (group,))
        self.assertIsNone(extract(d, d, [group]))

    def setUp(self):
        cols = {"t": {"a", "b", "k"}, "u": {"id", "c"}}
        self.s = FormalSchema(set(cols), cols, {}, [], {})
        self.v = HierarchicalValidator(self.s, "mysql")
        self.q = "SELECT x.bad,x.foo FROM t x WHERE x.bad>1"
        self.good = "SELECT x.a,x.b FROM t x WHERE x.a>1"
        self.draft = self.good.replace(">1", ">2")

    def probe(self, q, *drafts):
        return propose(q, self.v.validate_sql(q).errors, self.s, drafts)

    def test_splice_no_leakage(self):
        p = self.probe(self.q, "DELETE FROM t", self.good)
        self.assertEqual(p.sql, "SELECT x.`a`,x.`b` FROM t x WHERE x.`a`>1")
        self.assertTrue(p.exact)
        self.assertEqual(len(p.operations), 2)
        self.assertEqual(self.probe(self.q, self.draft).sql, p.sql)
        self.assertIsNone(self.probe(self.q, self.good, self.q))
        self.assertIsNone(self.probe(self.q, self.good, "SELECT y.a,y.b FROM t y WHERE y.a>1"))
        self.assertIsNone(self.probe(self.q, self.good, self.q.replace("x.bad>", "x.a>")))
        self.assertIsNone(self.probe(self.q, self.q.replace("x.bad", "x.missing")))
        p = self.probe(self.q, self.good, self.q.replace("x.foo", "x.b"))
        self.assertIn("x.bad", p.sql)

    def test_group_and_binding(self):
        q = "SELECT x.bad,x.a FROM t x GROUP BY x.b"
        p = self.probe(q, "SELECT x.b,x.a FROM t x WHERE x.a>1 GROUP BY x.b,x.a")
        self.assertEqual([op.family for op in p.operations], ["binding", "group"])
        self.assertEqual(p.sql, "SELECT x.`b`,x.a FROM t x GROUP BY x.b, `x`.`a`")

    def test_mixed_group_cannot_relax_join(self):
        q = "SELECT x.a FROM t x JOIN u y ON x.bad=y.id GROUP BY x.b"
        es = self.v.validate_sql(q).errors
        for allow in (True, False):
            for changed in ("y.c", "x.unresolved", "x.k"):
                target = q.replace("x.bad", changed) + ",x.a"
                reasons = check_frame(
                    q,
                    target,
                    "mysql",
                    es,
                    allow_restructure=allow,
                    certified_lift=False,
                    schema=self.s,
                )
                self.assertEqual(bool(reasons), changed != "x.k", reasons)

    def test_never_redirect_or_erase_peer(self):
        q = "SELECT x.foo FROM t x JOIN u y ON x.bad=y.id"
        p = self.probe(q, "SELECT x.b FROM t x JOIN u y ON y.c=y.id")
        self.assertIn("x.bad=y.id", p.sql)
        self.assertIsNone(self.probe(q, q.replace("x.bad", "y.c")))
        self.assertIsNone(self.probe(q, q.replace("x.bad", "x.a").replace("u y", "u z")))
        self.assertIsNone(self.probe(q, q.replace("x.bad", "x.a").replace("y.id", "y.id"), q))
        q = "SELECT x.a FROM t x JOIN u y ON x.bad=y.foo"
        self.assertIsNone(self.probe(q, q.replace("x.bad", "x.k").replace("y.foo", "y.id")))

    def run_case(self, replies, budget, prior=None, fail=False):
        db = sqlite3.connect(":memory:")
        self.addCleanup(db.close)
        db.executescript("CREATE TABLE t(a INT,b INT,k INT);INSERT INTO t VALUES (2,3,4);")

        class Engine:
            def execute(self, sql):
                if fail:
                    return None, "Error executing SQL: invalid column"
                try:
                    rows = db.execute(sql).fetchall()
                    return rows, None if rows else "No result returned"
                except sqlite3.Error as e:
                    return None, "Error executing SQL: " + str(e)

        class Client:
            def fix_sql(self, **kw):
                return next(replies)

        engine = Engine()
        loop = RepairOrchestrator(
            engine, "mysql", llm_client=Client(), k_max=budget, max_candidates_per_state=5
        )
        ctx = RepairContext(
            "q",
            self.q,
            "db",
            self.s,
            dialect="mysql",
            execution_error="1054",
            previous_repair=prior,
        )
        with redirect_stdout(StringIO()):
            last = loop.repair(ctx).current_sql
        result, _ = verified_output(self.q, "1054", last, loop, engine)
        return result, loop

    def test_fallback_budget_and_rollback(self):
        mid = self.q.replace("bad", "not_real")
        for k, fail in [(3, False), (4, False), (4, True)]:
            sql, loop = self.run_case(iter([mid, self.draft, "give up"]), k, fail=fail)
            self.assertEqual(loop.audit["attempts"], k)
            self.assertEqual(len(loop.monitor.steps), 1 + int(k == 4 and not fail))
            if k == 4 and not fail:
                event = loop.audit["events"][-1]
                self.assertEqual((event["drafts"], event["writes"]), (2, 3))
                self.assertEqual(event["operators"], ["binding", "binding"])
                self.assertEqual(len(loop.monitor.resolved), 2)
                self.assertTrue(sql.endswith(">1"))
            else:
                self.assertEqual(sql, self.q)
                self.assertFalse(loop.monitor.resolved)
                self.assertIsNone(loop.last_verified_execution)

    def test_verified_history_uses_one_attempt(self):
        mid = self.q.replace("x.foo", "x.intermediate")
        events = [
            dict(source=hashlib.sha256(a.encode()).hexdigest(), sql=b, accepted=True)
            for a, b in [(self.q, mid), (mid, self.good)]
        ]
        prior = dict(
            base=self.q,
            question="q",
            db="db",
            postsqlfix=self.good,
            postsqlfix_error=None,
            repair_audit=dict(published=True, events=events),
        )
        sql, loop = self.run_case(iter([]), 1, prior)
        self.assertNotEqual(sql, self.q)
        self.assertEqual(loop.audit["attempts"], 1)
        self.assertEqual(loop.audit["events"][0]["origin"], "history")
        self.assertEqual(len(loop.monitor.steps), 2)
        ctx = RepairContext("q", self.q, "db", self.s, previous_repair=prior)
        ctx.validation_errors = self.v.validate_sql(self.q).errors
        self.assertEqual(previous_drafts(ctx), (mid, self.good))
        events[1]["source"] = "stale"
        self.assertFalse(previous_drafts(ctx))
        allowed = self.q.replace("x.foo", "x.b")
        events[0]["sql"] = allowed
        events[1]["source"] = hashlib.sha256(allowed.encode()).hexdigest()
        self.assertFalse(previous_drafts(ctx))
