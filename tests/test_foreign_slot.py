"""FK-constrained projection after the regular JOIN menu."""

import io
import sqlite3
import unittest
from contextlib import redirect_stdout
from dataclasses import replace
from unittest.mock import Mock

from postsqlfix.analysis.mysql_extensions import profile_extensions, profile_foreign
from postsqlfix.core.cqs import FormalSchema
from postsqlfix.diagnostics.dialect.loader import load_dialect_config
from postsqlfix.repair.mysql_close import exact_plan
from postsqlfix.repair.repair_context import RepairContext
from postsqlfix.repair.repair_orchestrator import RepairOrchestrator
from postsqlfix.repair.source_extension import proposal
from postsqlfix.validation.validator import HierarchicalValidator


class ForeignSlotTests(unittest.TestCase):
    sql = "SELECT p.id,p.host FROM ports p ORDER BY p.id"
    err = "Error executing SQL: 1054 (42S22): Unknown column 'p.host' in 'field list'"
    edge = (("bindings", "port_id"), ("ports", "id"))
    rule = dict(
        sources=["ports"],
        target="bindings",
        keys=[["id", "port_id"]],
        fields=["host", "vif"],
        role="port binding",
    )

    def setUp(self):
        columns = {"ports": {"id"}, "bindings": {"port_id", "host", "vif"}}
        self.sc = FormalSchema(
            set(columns),
            columns,
            {"ports": {"id"}, "bindings": {"port_id"}},
            [self.edge],
            {(t, c): "int" for t, cols in columns.items() for c in cols},
            single_column_fks=frozenset([self.edge]),
        )
        self.cfg = load_dialect_config("mysql", profile="beaver")
        self.db = sqlite3.connect(":memory:")
        self.addCleanup(self.db.close)
        self.db.executescript("""
          CREATE TABLE ports(id int);
          CREATE TABLE bindings(port_id int,host int,vif int);
          INSERT INTO ports VALUES(1),(2),(3);
          INSERT INTO bindings VALUES(1,13,42),(2,15,40);
        """)
        self.profile()

    def profile(self, **changed):
        self.sc.source_extensions = profile_foreign(
            self.sc, self.db.cursor(), [dict(self.rule, **changed)]
        )

    def errors(self, q):
        return (
            HierarchicalValidator(self.sc, "mysql", dialect_config=self.cfg).validate_sql(q).errors
        )

    def plan(self, q=None):
        q = q or self.sql
        return proposal(q, self.errors(q), self.sc, self.cfg)

    def test_outer_rows_same_key_once(self):
        q = "WITH t AS (SELECT p.id,p.host,p.vif FROM ports p) SELECT * FROM t ORDER BY id"
        p = self.plan(q)
        self.assertIsNotNone(p)
        self.assertFalse(p.automatic)
        self.assertEqual(p.sql.count("LEFT JOIN"), 1)
        self.assertEqual(
            self.db.execute(p.sql).fetchall(), [(1, 13, 42), (2, 15, 40), (3, None, None)]
        )
        self.assertFalse(self.errors(p.sql))
        self.assertTrue(exact_plan(q, p.sql, self.errors(q), self.sc, "source_extension", self.cfg))
        self.assertFalse(
            exact_plan(
                q,
                p.sql.replace("LEFT JOIN", "JOIN"),
                self.errors(q),
                self.sc,
                "source_extension",
                self.cfg,
            )
        )

    def test_declared_direction_and_snapshot_are_independent(self):
        self.assertEqual(profile_extensions(self.sc, self.db.cursor(), [self.rule]), ())
        self.sc.foreign_keys = [self.edge[::-1]]
        self.sc.single_column_fks = frozenset(self.sc.foreign_keys)
        self.profile()
        self.assertFalse(self.plan().automatic)
        self.db.execute("INSERT INTO bindings VALUES(3,1,2)")
        self.profile()
        self.assertFalse(self.plan().automatic)
        self.db.execute("INSERT INTO bindings VALUES(3,1,2)")
        self.profile()
        self.assertEqual(self.sc.source_extensions, ())

    def test_foreign_key_is_not_inverse_uniqueness(self):
        self.sc.primary_keys["bindings"] = {"port_id", "host"}
        self.assertIsNone(self.plan())
        self.profile()
        self.assertEqual(self.sc.source_extensions, ())
        self.sc.primary_keys["bindings"] = {"port_id"}
        for metadata in (None, frozenset(), frozenset([self.edge[::-1]])):
            self.sc.single_column_fks = metadata
            self.profile()
            self.assertEqual(self.sc.source_extensions, ())

    def test_wrong_direction_stale_grants_and_unmeasured_routes(self):
        es = self.errors(self.sql)
        self.assertTrue(es[0].context["fk_paths"])
        for k, value in [
            ("fk_target", ("bindings", "vif")),
            ("fk_paths", ((self.edge,),)),
            ("fk_paths", ((self.edge[::-1], self.edge),)),
        ]:
            ee = self.errors(self.sql)
            ee[0].context[k] = value
            self.assertIsNone(proposal(self.sql, ee, self.sc, self.cfg))
        self.sc.foreign_keys = []
        self.assertIsNone(proposal(self.sql, es, self.sc, self.cfg))

    def test_reject_ambiguous_or_incomplete_evidence(self):
        first = self.sc.source_extensions[0]
        self.sc.source_extensions += (replace(first, populated=1),)
        self.assertIsNone(self.plan())
        for change in [
            dict(canonical=True),
            dict(distinct=True),
            dict(corroborate=["id", "port_id"]),
        ]:
            self.profile(**change)
            self.assertEqual(self.sc.source_extensions, ())
        self.db.execute("DELETE FROM bindings")
        self.profile()
        self.assertEqual(self.sc.source_extensions, ())

    def exercise(self, answer=1, repeat=False, mutate=False, base=None, k=5):
        calls = []

        class Choices:
            structured_choices = True

            def fix_sql(client, **kw):
                calls.append("draft")
                return self.sql if repeat else "give up"

            def choose_lookup(client, prompt, *args, **kw):
                calls.append("ordinary")
                return 0

            def choose_field(client, prompt, *args, **kw):
                calls.append("field")
                self.assertIn("port binding", prompt)
                return answer

        engine = Mock()

        def execute(q):
            if q == self.sql:
                return None, base if base is not None else self.err
            if mutate:
                self.sc.primary_keys["bindings"].add("host")
            return self.db.execute(q).fetchall(), None

        engine.execute.side_effect = execute
        loop = RepairOrchestrator(
            engine,
            "mysql",
            llm_client=Choices(),
            dialect_config=self.cfg,
            max_candidates_per_state=5,
            k_max=k,
        )
        ctx = RepairContext(
            "port binding host", self.sql, "neutron", self.sc, execution_error=base or self.err
        )
        with redirect_stdout(io.StringIO()):
            loop.repair(ctx)
        self.assertLessEqual(loop.audit["attempts"], k)
        self.assertIsNone(getattr(loop, "_role_grant", None))
        return loop, ctx, calls

    def test_priority_refusal_and_grant(self):
        for vote in (0, 1, 2, None, True):
            loop, ctx, calls = self.exercise(vote, repeat=True)
            self.assertEqual(calls[0], "draft")
            self.assertIn("ordinary", calls)
            self.assertEqual(calls[-1], "field")
            self.assertEqual(calls.count("field"), 1)
            self.assertEqual(loop.audit["attempts"], 5)
            self.assertEqual(
                ctx.current_sql != self.sql, type(vote) is int and vote == 1, loop.audit
            )
        loop, ctx, calls = self.exercise(k=1)
        self.assertNotIn("field", calls)
        self.assertEqual(ctx.current_sql, self.sql)

    def test_mutating_metadata_at_execution_cannot_commit(self):
        loop, ctx, calls = self.exercise(repeat=True, mutate=True)
        self.assertEqual(calls[-1], "field")
        self.assertIsNone(loop.last_verified_execution)
        self.assertEqual(ctx.current_sql, self.sql)
        self.assertEqual(loop.audit["accepted"], 0)

    def test_wrong_server_site(self):
        loop, ctx, calls = self.exercise(repeat=True, base=self.err.replace("p.host", "p.vif"))
        self.assertNotIn("field", calls)
        self.assertIsNone(loop.last_verified_execution)
        self.assertEqual(ctx.current_sql, self.sql)
