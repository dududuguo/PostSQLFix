import unittest
from contextlib import redirect_stdout
from io import StringIO
from unittest.mock import Mock

from postsqlfix.core.cqs import FormalSchema
from postsqlfix.repair.mysql_hints import binding_hints
from postsqlfix.repair.repair_context import RepairContext
from postsqlfix.repair.repair_orchestrator import RepairOrchestrator
from postsqlfix.repair.scope_owner import pick_owner, scope_owner
from postsqlfix.validation.validator import HierarchicalValidator


class ScopeOwnerTests(unittest.TestCase):
    def setUp(self):
        cols = {"t": {"id", "a"}, "u": {"id", "b"}}
        self.s = FormalSchema(set(cols), cols, {}, [], {})
        self.v = HierarchicalValidator(self.s, "mysql")

    def probe(self, q):
        return scope_owner(q, self.v.validate_sql(q).errors, self.s)

    def test_all_uses_including_individually_ambiguous(self):
        q = "SELECT m.id,m.a FROM t x JOIN u y ON x.id=y.id WHERE m.a>0 AND m.a<2"
        self.assertEqual(self.probe(q).sql, q.replace("m.", "`x`."))
        self.assertIsNone(pick_owner([0, 1], [], True))
        self.assertIsNone(pick_owner([0, 1], [[0], [1]], True))

    def test_exports_and_shadow(self):
        for q in [
            "WITH d AS (SELECT b AS z FROM u) SELECT x.z FROM t x CROSS JOIN d",
            "SELECT x.z FROM t x CROSS JOIN (SELECT b AS z FROM u) d",
            "WITH d(z) AS (SELECT b FROM u) SELECT x.z FROM t x CROSS JOIN d",
        ]:
            self.assertEqual(self.probe(q).sql, q.replace("x.z", "`d`.z"))
            hints = binding_hints(q, self.v.validate_sql(q).errors, self.s)
            self.assertIn("d.z", hints)
        q = "WITH d AS (SELECT m.id FROM t m) SELECT m.id FROM d"
        self.assertEqual(self.probe(q).sql, q.replace("SELECT m.id FROM d", "SELECT `d`.id FROM d"))

    def test_blocked(self):
        for q in [
            "SELECT m.id FROM t x JOIN u y ON x.id=y.id",
            "SELECT m.a,m.b FROM t x JOIN u y ON x.id=y.id",
            "SELECT m.id FROM t x JOIN u y ON x.id=m.id",
            "SELECT u.a FROM t x",
            "SELECT x.z FROM t x CROSS JOIN (SELECT b AS z,id AS z FROM u) d",
            "SELECT x.b FROM t x CROSS JOIN (SELECT * FROM u) d",
            "SELECT x.b FROM t x CROSS JOIN (SELECT b AS z FROM u) d",
            "SELECT x.id FROM t x WHERE EXISTS(SELECT m.b FROM u y)",
            "SELECT x.id FROM t x WHERE EXISTS(SELECT x.b FROM u y)",
        ]:
            self.assertIsNone(self.probe(q), q)

    def test_sibling_roles_are_vetoes(self):
        q = "SELECT m.id FROM t x UNION ALL SELECT m.id FROM "
        self.assertIsNone(self.probe(q + "u m"))
        self.assertIsNone(self.probe(q + "t m CROSS JOIN t x"))
        self.assertIsNone(self.probe(q + "t m UNION ALL SELECT m.id FROM u m"))
        self.assertEqual(
            self.probe(q + "t m").sql, "SELECT `x`.id FROM t x UNION ALL SELECT m.id FROM t m"
        )

    def test_no_model(self):
        class Client:
            direct_roles = structured_choices = True

            def fix_sql(self, **kw):
                raise AssertionError("model invoked")

        db = Mock()
        db.execute.return_value = ([(1,)], None)
        q = "SELECT m.a FROM t x WHERE m.a>0 AND m.a<2"
        ctx = RepairContext("q", q, "db", self.s, dialect="mysql", execution_error="1054")
        loop = RepairOrchestrator(db, "mysql", llm_client=Client(), k_max=2)
        with redirect_stdout(StringIO()):
            loop.repair(ctx)
        self.assertEqual(ctx.current_sql, q.replace("m.", "`x`."))
        self.assertEqual([e["proposal"] for e in loop.audit["events"]], ["scope_owner"])
