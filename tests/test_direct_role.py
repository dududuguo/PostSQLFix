import unittest
from contextlib import redirect_stdout
from io import StringIO
from unittest.mock import Mock

from postsqlfix.analysis.mysql_lookup import LookupEdge
from postsqlfix.core.cqs import FormalSchema
from postsqlfix.repair.direct_role import direct_role
from postsqlfix.repair.repair_context import RepairContext
from postsqlfix.repair.repair_orchestrator import RepairOrchestrator
from postsqlfix.validation.validator import HierarchicalValidator


class AutoClient:
    structured_choices = direct_roles = True

    def choose_lookup(self, *args, **kw):
        raise AssertionError("deterministic path called menu")

    def fix_sql(self, **kw):
        raise AssertionError("deterministic path called model")


class DirectRoleTests(unittest.TestCase):
    def setUp(self):
        cols = {"t": {"id", "u_id", "alt"}, "u": {"id", "c"}}
        self.s = FormalSchema(set(cols), cols, {}, [], {})
        self.s.lookup_edges = (LookupEdge("t", "u_id", "u", "id", 3, 3),)
        self.q = "SELECT x.id FROM t x JOIN u y ON x.bad=y.id"

    def probe(self, q):
        errors = HierarchicalValidator(self.s, "mysql").validate_sql(q).errors
        return direct_role(q, errors, self.s)

    def test_model_free(self):
        q2 = "SELECT x.c FROM t x JOIN u y ON x.u_id=y.id WHERE x.c=2"
        for q, expect in [
            (self.q, self.q.replace("x.bad", "x.`u_id`")),
            (q2, q2.replace("x.c", "y.`c`")),
        ]:
            db = Mock()
            db.execute.return_value = ([(1,)], None)
            ctx = RepairContext(
                "question", q, "db", self.s, dialect="mysql", execution_error="1054"
            )
            loop = RepairOrchestrator(db, "mysql", llm_client=AutoClient(), k_max=2)
            with redirect_stdout(StringIO()):
                loop.repair(ctx)
            self.assertEqual(ctx.current_sql, expect)
            self.assertEqual([e["kind"] for e in loop.audit["events"]], ["auto"])

    def test_no_partial_or_competing_endpoint(self):
        edge = LookupEdge("t", "alt", "u", "id", 2, 3)
        self.s.lookup_edges += (edge,)
        self.assertIsNone(self.probe(self.q))
        self.s.lookup_edges = (edge,)
        self.assertIsNone(self.probe(self.q))

    def test_no_new_sources_or_multiple_owners(self):
        for q in [
            "SELECT x.c FROM t x",
            "SELECT x.c FROM t x JOIN u a ON x.u_id=a.id JOIN u b ON b.id=x.id",
            self.q + " OR x.id=3",
            self.q + " WHERE x.bad=3",
            "SELECT * FROM (SELECT x.c FROM t x JOIN u y ON x.u_id=y.id) a",
        ]:
            self.assertIsNone(self.probe(q), q)

    def test_execution_rejection_is_not_published(self):
        db = Mock()
        db.execute.return_value = (None, "Error executing SQL: unknown column")
        ctx = RepairContext("q", self.q, "db", self.s, dialect="mysql", execution_error="1054")
        loop = RepairOrchestrator(db, "mysql", llm_client=AutoClient(), k_max=2)
        with redirect_stdout(StringIO()):
            loop.repair(ctx)
        self.assertEqual(ctx.current_sql, self.q)
        self.assertFalse(loop.audit["accepted"])
