"""Bridge.strict regressions shared by model and automatic MySQL repairs."""

import sqlite3
from contextlib import redirect_stdout
from io import StringIO
from unittest import TestCase

from postsqlfix.api.validator_api import verified_output
from postsqlfix.core.cqs import FormalSchema
from postsqlfix.repair.frame import check_frame
from postsqlfix.repair.repair_context import RepairContext
from postsqlfix.repair.repair_orchestrator import RepairOrchestrator
from postsqlfix.validation.validator import HierarchicalValidator


class BindingContractTests(TestCase):
    def setUp(self):
        cols = {"t": {"id", "u_id"}, "u": {"id", "c"}, "v": {"id", "k"}}
        self.schema = FormalSchema(set(cols), cols, {}, [], {})
        self.validator = HierarchicalValidator(self.schema, "mysql")
        self.q = "SELECT x.id FROM t x JOIN u y ON x.bad=y.id"

    def check(self, q, t):
        errors = self.validator.validate_sql(q).errors
        self.assertTrue(errors)
        outcomes = [
            check_frame(
                q, t, "mysql", errors, allow_restructure=a, certified_lift=False, schema=self.schema
            )
            for a in (False, True)
        ]
        self.assertEqual(*outcomes)
        return outcomes[0]

    def test_join_guard(self):
        q = self.q
        self.assertIn("distinct roles", self.check(q, q.replace("x.bad", "y.c"))[0])
        self.assertFalse(self.check(q, q.replace("x.bad", "x.u_id")))
        self.assertTrue(self.check(q, q.replace("x.bad", "x.not_found")))
        self.assertTrue(self.check(q, q.replace("x.bad", "id")))
        self.assertTrue(self.check(q, q.replace("x.bad", "x.u_id").replace("y.id", "y.c")))

    def test_aliases_are_roles(self):
        q = self.q.replace("u y", "t y")
        self.assertFalse(self.check(q, q.replace("x.bad", "x.u_id")))
        self.assertTrue(self.check(q, q.replace("x.bad", "y.u_id")))
        q = self.q.replace("x.bad", "m.id")
        self.assertFalse(self.check(q, q.replace("m.id", "x.id")))

    def test_no_future_or_redirect(self):
        q = self.q + " JOIN v z ON y.id=z.id"
        self.assertTrue(self.check(q, q.replace("x.bad", "z.k")))
        q = "SELECT x.id FROM t x JOIN u y ON x.u_id=y.id JOIN v z ON x.bad=z.id"
        self.assertTrue(self.check(q, q.replace("x.bad", "y.c")))
        self.assertFalse(self.check(q, q.replace("x.bad", "x.u_id")))

    def test_unchanged_single_role_condition_survives(self):
        q = self.q + " AND y.id=y.c"
        self.assertFalse(self.check(q, q.replace("x.bad", "x.u_id")))

    def test_rejection_and_retry_go_through_publication(self):
        db = sqlite3.connect(":memory:")
        self.addCleanup(db.close)
        db.executescript(
            "CREATE TABLE t(id int,u_id int);CREATE TABLE u(id int,c int);"
            "INSERT INTO t VALUES(1,10),(2,20);INSERT INTO u VALUES(10,10),(20,20);"
        )
        seen = []

        class Engine:
            def execute(self, sql):
                seen.append(sql)
                return db.execute(sql).fetchall(), None

        q = self.q
        bad = q.replace("x.bad", "y.c")
        good = q.replace("x.bad", "x.u_id")
        self.assertEqual(len(db.execute(bad).fetchall()), 4)
        for budget, expected in [(1, q), (2, good)]:
            seen.clear()
            replies = iter([bad, good])

            class Client:
                def fix_sql(self, **kw):
                    return next(replies)

            engine = Engine()
            loop = RepairOrchestrator(engine, "mysql", llm_client=Client(), k_max=budget)
            ctx = RepairContext("q", q, "fixture", self.schema, execution_error="1054")
            with redirect_stdout(StringIO()):
                result = loop.repair(ctx)
            final, _ = verified_output(q, "1054", result.current_sql, loop, engine)
            self.assertEqual(final, expected)
            self.assertNotIn(bad, seen)
            self.assertFalse(loop.audit["events"][0]["accepted"])
            self.assertEqual(loop.audit["accepted"], budget - 1)
            self.assertEqual(len(loop.monitor.steps), budget)
