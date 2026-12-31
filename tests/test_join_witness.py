import unittest
from contextlib import redirect_stdout
from io import StringIO
from unittest.mock import Mock

from postsqlfix.analysis.mysql_lookup import LookupEdge
from postsqlfix.core.cqs import FormalSchema
from postsqlfix.repair.direct_role import direct_role
from postsqlfix.repair.join_witness import join_witness
from postsqlfix.repair.repair_context import RepairContext
from postsqlfix.repair.repair_orchestrator import RepairOrchestrator
from postsqlfix.validation.validator import HierarchicalValidator


class Client:
    direct_roles = structured_choices = True

    def fix_sql(self, **kw):
        raise AssertionError("unexpected generation")

    def choose_lookup(self, *a, **kw):
        raise AssertionError("unexpected choice")


class WitnessTests(unittest.TestCase):
    def setUp(self):
        cols = {"t": {"id", "u_id", "alt"}, "u": {"id", "v"}}
        self.s = FormalSchema(set(cols), cols, {}, [], {})
        self.q = "SELECT x.id FROM t x JOIN u y ON x.bad=y.id WHERE x.id>2"

    def context(self, q, **kw):
        record = dict(
            db="db",
            question="q",
            base=q,
            postsqlfix=q.replace("x.bad", "x.u_id"),
            postsqlfix_error="No result returned",
            repair_audit=dict(published=True),
        )
        record.update(kw)
        ctx = RepairContext("q", q, "db", self.s, previous_repair=record, execution_error="1054")
        ctx.validation_errors = HierarchicalValidator(self.s, "mysql").validate_sql(q).errors
        return ctx

    def test_task_frame_and_publication_are_required(self):
        q = self.q
        self.assertEqual(join_witness(self.context(q)).sql, q.replace("x.bad", "x.`u_id`"))
        for change in [
            dict(db="other"),
            dict(question="other"),
            dict(base=q + " "),
            dict(repair_audit=dict(published=False)),
            dict(postsqlfix_error="1054"),
        ]:
            self.assertIsNone(join_witness(self.context(q, **change)))
        for prior in [
            "x.u_id=y.id WHERE x.id>3",
            "x.u_id=y.v WHERE x.id>2",
            "x.unknown=y.id WHERE x.id>2",
            "y.id=y.id WHERE x.id>2",
        ]:
            self.assertIsNone(join_witness(self.context(q, postsqlfix=q.split("x.bad")[0] + prior)))
        for invalid in [
            q + " AND x.bad=1",
            q.replace(" WHERE", " OR x.id=y.id WHERE"),
            q.replace("y.id", "x.id"),
        ]:
            self.assertIsNone(join_witness(self.context(invalid)))
        ctx = self.context(q)
        ctx.previous_repair = None
        self.assertIsNone(join_witness(ctx))

    def test_real_gate_including_execution(self):
        for error in ("No result returned", "Error executing SQL: bad candidate"):
            ctx = self.context(self.q)
            db = Mock()
            db.execute.return_value = (None, error)
            loop = RepairOrchestrator(db, "mysql", llm_client=Client(), k_max=1)
            with redirect_stdout(StringIO()):
                loop.repair(ctx)
            self.assertEqual(loop.audit["attempts"], 1)
            self.assertEqual(loop.audit["events"][0]["proposal"], "prior_endpoint")
            self.assertEqual(ctx.current_sql != self.q, error == "No result returned")

    def test_passthrough_only(self):
        q = "WITH d AS (SELECT id AS uid FROM u) SELECT x.id FROM t x JOIN d ON x.u_id=d.id"
        self.assertEqual(join_witness(self.context(q)).sql, q.replace("d.id", "d.`uid`"))
        for projection in ["id AS a,id AS b", "id+1 AS uid", "*", "v AS uid", "id AS a,v AS a"]:
            self.assertIsNone(join_witness(self.context(q.replace("id AS uid", projection))))

    def test_only_preserved_left_with_full_nonnull_coverage(self):
        def probe(sql, *edges):
            self.s.lookup_edges = edges
            return direct_role(sql, self.context(sql).validation_errors, self.s)

        q = self.q.replace("JOIN", "LEFT JOIN")
        ok = LookupEdge("t", "u_id", "u", "id", 2, 3, 2)
        self.assertEqual(probe(q, ok).sql, q.replace("x.bad", "x.`u_id`"))
        self.assertIsNone(probe(self.q, ok))
        self.assertIsNone(probe(q, ok, LookupEdge("t", "alt", "u", "id", 1, 3, 2)))
        self.assertIsNone(probe(q, LookupEdge("t", "u_id", "u", "id", 1, 3, 2)))
        self.assertIsNone(probe(q, LookupEdge("u", "id", "t", "u_id", 2, 3, 2)))
