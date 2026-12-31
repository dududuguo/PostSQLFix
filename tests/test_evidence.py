"""Evidence suite adapters, including real SQL execution at the last fault."""

import sqlite3
from contextlib import redirect_stdout
from dataclasses import replace
from io import StringIO
from unittest import TestCase

from postsqlfix.core.cqs import FormalSchema
from postsqlfix.repair.evidence import Domain, issue, proposal
from postsqlfix.repair.repair_context import RepairContext
from postsqlfix.repair.repair_orchestrator import RepairOrchestrator
from postsqlfix.validation.validator import HierarchicalValidator


class EvidenceTests(TestCase):
    join = "SELECT x.id FROM t x JOIN u y ON x.id=y.id LEFT JOIN v z ON x.bad=z.id"
    bind = (
        "SELECT x.c,x.b FROM t x JOIN u y ON x.id=y.id JOIN v z ON y.id=z.id JOIN w m ON m.id=z.id"
    )

    def setUp(self):
        cols = {"t": {"id"}, "u": {"id", "c", "b"}, "v": {"id", "c"}, "w": {"id", "b"}}
        self.schema = FormalSchema(set(cols), cols, {}, [], {})
        self.validator = HierarchicalValidator(self.schema, "mysql")
        self.db = sqlite3.connect(":memory:")
        self.addCleanup(self.db.close)
        self.db.executescript("""
        CREATE TABLE t(id INT);
        CREATE TABLE u(id INT,c INT,b INT);
        CREATE TABLE v(id INT,c INT);
        CREATE TABLE w(id INT,b INT);
        INSERT INTO t VALUES(1),(2);
        INSERT INTO u VALUES(1,1,11),(2,NULL,22);
        INSERT INTO v VALUES(1,3),(1,4),(2,5);
        INSERT INTO w VALUES(1,8),(2,9);
        """)
        self.join_snapshot = 41
        self.sites = []
        self.results = []

    def execute(self, sql):
        rows = self.db.execute(sql).fetchall()
        self.results.append(rows)
        return rows, None

    def join_domain(self, site):
        self.sites.append(site)
        return Domain(site, (("y", "c"),), ("y", "c"), (1, None), (1, None), (1, 1, 2))

    def context(self, q):
        return RepairContext(
            "question",
            q,
            "db",
            self.schema,
            execution_error="1054",
            validation_errors=self.validator.validate_sql(q).errors,
        )

    def repair(self, q):
        loop = RepairOrchestrator(self, "mysql", llm_client=object(), k_max=1)
        ctx = self.context(q)
        with redirect_stdout(StringIO()):
            loop.repair(ctx)
        return ctx, loop

    def test_one_intersection_and_bound_read(self):
        q = self.bind + " WHERE x.id>0"
        ctx, loop = self.repair(q)
        self.assertEqual(loop.audit["events"][0]["proposal"], "shared_owner")
        self.assertEqual(ctx.current_sql, q.replace("x.c", "`y`.c").replace("x.b", "`y`.b"))
        self.assertEqual(loop.audit["accepted"], 1)

    def test_incomplete_or_ambiguous(self):
        for q in (
            self.bind.replace("x.b", "x.c"),
            self.bind.replace("x.b", "x.unknown"),
            self.bind + " JOIN u y2 ON y2.id=x.id",
            self.bind.replace("x.c", "c"),
        ):
            self.assertIsNone(proposal(self.context(q), None))

    def test_owner_cannot_preempt_mixed_repairs(self):
        q = self.bind.replace("m.id=z.id", "m.bad=z.id")
        self.assertIsNone(proposal(self.context(q), None))
        self.assertIsNotNone(proposal(self.context(self.bind), None))

    def test_redirect_and_left_multiplicity(self):
        ctx, loop = self.repair(self.join)
        self.assertEqual(loop.audit["events"][0]["proposal"], "certified_redirect")
        self.assertEqual(self.results, [[(1,), (1,), (2,)]])
        self.assertEqual(len(self.sites), 2)
        self.assertEqual(self.sites[0], self.sites[1])
        self.assertEqual(loop.monitor.steps[-1].sql, ctx.current_sql)

    def test_fresh_site_and_full_agreement(self):
        self.assertIsNone(proposal(self.context(self.join), None))
        self.assertIsNotNone(proposal(self.context(self.join), self))
        s = self.sites[0]
        d = self.join_domain(s)
        for field in (
            "snapshot",
            "engine",
            "db",
            "question",
            "initial",
            "source",
            "roles",
            "ordinal",
            "addr",
            "other",
            "old",
            "peer",
        ):
            self.assertIsNone(issue(replace(s, **{field: None}), d))
        for change in [
            dict(actual=(1, 2)),
            dict(actual=(1,)),
            dict(actual=(True, None)),
            dict(right=(3,)),
            dict(allowed=()),
            dict(allowed=(d.target, ("x", "id"))),
        ]:
            self.assertIsNone(issue(s, replace(d, **change)))
        self.assertEqual(issue(s, replace(d, actual=(1, 3))), d.target)

    def test_no_extra_predicate_or_second_bad_operand(self):
        for q in (
            self.join + " OR z.id=1",
            self.join + " AND z.id>0",
            self.join.replace("x.bad=z.id", "x.bad=z.bad"),
        ):
            self.assertIsNone(proposal(self.context(q), self))

    def test_changed_snapshot_rolls_back(self):
        original = self.execute

        def drift(q):
            self.join_snapshot += 1
            return original(q)

        self.execute = drift
        ctx, loop = self.repair(self.join)
        self.assertEqual(ctx.current_sql, self.join)
        self.assertEqual(len(loop.monitor.steps), 1)
        self.assertEqual(loop.audit["accepted"], 0)
        self.assertIn("snapshot changed", loop.audit["events"][0]["reason"])
