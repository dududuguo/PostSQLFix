import io
import sqlite3
import unittest
from contextlib import redirect_stdout
from copy import deepcopy
from unittest.mock import Mock, patch

from postsqlfix.core.cqs import FormalSchema
from postsqlfix.core.sql_parser import SQLParser
from postsqlfix.repair.frame import check_frame
from postsqlfix.repair.repair_context import RepairContext
from postsqlfix.repair.repair_orchestrator import RepairOrchestrator
from postsqlfix.temporal.identity import violation_key
from postsqlfix.validation.validator import HierarchicalValidator


class ScopeContractTests(unittest.TestCase):
    walk = (
        "WITH RECURSIVE walk(n,cost) AS (SELECT 0,1 UNION ALL "
        "SELECT old.n+1,old.cost+2 FROM walk w WHERE w.n<10) SELECT * FROM walk"
    )
    fixed = walk.replace("old.", "w.")
    first = walk.replace("old.n", "w.n")

    def setUp(self):
        self.schema = FormalSchema({"t", "u"}, {"t": {"a", "b"}, "u": {"id", "c"}}, {}, [], {})
        self.validator = HierarchicalValidator(self.schema, "mysql")
        self.db = Mock()
        self.db.execute.return_value = ([(1, 2)], None)
        self.llm = Mock()
        self.loop = RepairOrchestrator(self.db, "mysql", llm_client=self.llm)

    def errors(self, sql):
        return self.validator.validate_sql(sql).errors

    def frame(self, sql, candidate):
        return check_frame(
            sql, candidate, "mysql", self.errors(sql), allow_restructure=True, certified_lift=False
        )

    def test_alias_count_repair_cannot_change_recursion(self):
        old = self.fixed.replace("walk(n,cost)", "walk(n,cost,z)")
        self.assertFalse(self.frame(old, self.fixed))
        for change in [
            ("0,1", "5,1"),
            ("cost+2", "cost+3"),
            ("<10", "<11"),
            ("UNION ALL", "UNION"),
            ("SELECT *", "SELECT n"),
            ("walk(n,cost)", "walk(cost,n)"),
        ]:
            with self.subTest(change=change):
                self.assertTrue(self.frame(old, self.fixed.replace(*change)))

    def test_gate_rejects_batch_before_execution(self):
        with redirect_stdout(io.StringIO()):
            for bad in (
                self.fixed,
                self.first.replace("0,1", "4,1"),
                self.first.replace("<10", "<11"),
            ):
                ok, _ = self.loop._verify_repair_candidate(
                    self.walk, bad, self.errors(self.walk), SQLParser("mysql"), self.validator
                )
                self.assertFalse(ok)
                self.assertFalse(self.loop.monitor.resolved)
                self.assertEqual(len(self.loop.monitor.steps), 1)
                self.db.execute.assert_not_called()
            for old, new in [(self.walk, self.first), (self.first, self.fixed)]:
                ok, _ = self.loop._verify_repair_candidate(
                    old, new, self.errors(old), SQLParser("mysql"), self.validator
                )
                self.assertTrue(ok)
        self.assertEqual(len(self.loop.monitor.resolved), 2)
        self.db.execute.assert_called_once_with(self.fixed)

    def test_identical_terms_use_distinct_slots(self):
        old = self.walk.replace("cost+2", "n+2")
        self.assertEqual(len({violation_key(e) for e in self.errors(old)}), 2)
        ctx = RepairContext("walk", old, "db", self.schema, dialect="mysql", execution_error="1054")
        with (
            redirect_stdout(io.StringIO()),
            patch.object(self.loop, "_validate_sql", wraps=self.loop._validate_sql) as analyze,
        ):
            self.loop.repair(ctx)
        self.assertEqual(analyze.call_count, 3)
        self.db.execute.assert_called_once_with(ctx.current_sql)
        self.assertEqual(ctx.current_sql, old.replace("old.", "w."))
        self.assertEqual(self.loop.audit["accepted"], 2)
        self.assertEqual(len(self.loop.monitor.resolved), 2)
        self.llm.fix_sql.assert_not_called()

    def test_recursive_execution_on_shared_sql_subset(self):
        # Exercise the MySQL analyzer with an independent in-memory SQL executor.
        conn = sqlite3.connect(":memory:")
        self.addCleanup(conn.close)
        with self.assertRaises(sqlite3.OperationalError):
            conn.execute(self.walk)
        self.db.execute.side_effect = lambda sql: (conn.execute(sql).fetchall(), None)
        ctx = RepairContext(
            "walk", self.walk, "db", self.schema, dialect="mysql", execution_error="1054"
        )
        with redirect_stdout(io.StringIO()):
            self.loop.repair(ctx)
        self.assertEqual(self.loop.last_verified_execution, (self.fixed, None))
        self.assertEqual(
            conn.execute(ctx.current_sql).fetchall(), [(i, 1 + 2 * i) for i in range(11)]
        )
        self.assertEqual(
            set(self.loop.monitor.resolved), {("RECURSIVE_SLOT", 0), ("RECURSIVE_SLOT", 1)}
        )
        self.llm.fix_sql.assert_not_called()

    def test_qualifier_plan_requires_an_export(self):
        old = self.first.replace("old.cost", "old.missing")
        self.assertTrue(self.frame(old, self.fixed))

    def test_mixed_binding_and_grouping_preserve_sources(self):
        sql = "SELECT a,b,z FROM t GROUP BY a"
        good = "SELECT a,b,b FROM t GROUP BY a,b"
        self.assertFalse(self.frame(sql, good))
        self.assertTrue(self.frame(sql, good.replace("FROM t", "FROM t JOIN u ON t.a=u.id")))

    def test_disabled_plan_still_detects_but_cannot_commit(self):
        config = deepcopy(self.validator.dialect_config)
        config.structural_rules["repair_recursive_qualifier"] = False
        self.validator = HierarchicalValidator(self.schema, "mysql", dialect_config=config)
        self.assertEqual(len(self.errors(self.walk)), 2)
        self.assertTrue(self.frame(self.walk, self.first))
        loop = RepairOrchestrator(self.db, "mysql", dialect_config=config, llm_client=self.llm)
        ctx = RepairContext(
            "walk", self.walk, "db", self.schema, dialect="mysql", execution_error="1054"
        )
        with redirect_stdout(io.StringIO()):
            loop.repair(ctx)
        self.assertEqual(loop.audit["stop"], "no_authorized_plan")
        self.assertEqual(ctx.current_sql, self.walk)
        self.db.execute.assert_not_called()
        self.llm.fix_sql.assert_not_called()

    def test_failed_final_execution_keeps_previous_state(self):
        self.db.execute.return_value = (None, "recursion limit")
        ctx = RepairContext(
            "walk", self.walk, "db", self.schema, dialect="mysql", execution_error="1054"
        )
        with redirect_stdout(io.StringIO()):
            self.loop.repair(ctx)
        self.assertEqual(ctx.current_sql, self.first)
        self.assertIsNone(self.loop.last_verified_execution)
        self.assertEqual(set(self.loop.monitor.resolved), {("RECURSIVE_SLOT", 0)})
        self.db.execute.assert_called_once_with(self.fixed)

    def test_quoted_binder_and_repeated_qualifier_text(self):
        sql = self.walk.replace("walk w", "walk `step alias`").replace(
            "WHERE w.", "WHERE `step alias`."
        )
        ctx = RepairContext("walk", sql, "db", self.schema, dialect="mysql", execution_error="1054")
        with redirect_stdout(io.StringIO()):
            self.loop.repair(ctx)
        self.assertEqual(ctx.current_sql, sql.replace("old.", "`step alias`."))
        self.assertEqual(self.loop.audit["accepted"], 2)

    def test_duplicate_exports_and_shadowing(self):
        for sql in (
            "WITH q AS (SELECT a AS x,b AS X FROM t) SELECT q.x FROM q",
            "WITH q AS (SELECT * FROM t),r AS (SELECT q.*,q.a FROM q) SELECT r.a FROM r",
            "WITH q(x,x) AS (SELECT a,b FROM t) SELECT * FROM q",
            "SELECT d.x FROM (SELECT a AS x,b AS x FROM t) d",
        ):
            self.assertIn("DUPLICATE_EXPORT", {e.error_type for e in self.errors(sql)})
        self.assertFalse(
            self.errors("WITH q(x,y) AS (SELECT a AS x,b AS x FROM t) SELECT q.y FROM q")
        )
        self.assertFalse(self.errors("SELECT a AS x,b AS x FROM t"))
        self.assertFalse(
            self.errors(
                "WITH q AS (SELECT a AS x,a AS y FROM t), "
                "r AS (SELECT y AS z FROM q) SELECT r.z FROM r"
            )
        )
        self.assertTrue(self.errors("SELECT x.a FROM t x WHERE EXISTS (SELECT x.a FROM u x)"))
        self.assertFalse(self.errors("SELECT x.a FROM t x WHERE EXISTS (SELECT x.a FROM u y)"))

    def test_rename_cannot_capture_correlated_reference(self):
        sql = (
            "SELECT z.a FROM t z WHERE EXISTS (SELECT 1 FROM t x JOIN t x ON x.a=x.b "
            "WHERE EXISTS (SELECT z.a))"
        )
        captured = sql.replace("JOIN t x", "JOIN t z")
        self.assertFalse(self.errors(captured))
        self.assertTrue(self.frame(sql, captured))
        self.assertFalse(self.frame(sql, sql.replace("JOIN t x", "JOIN t fresh")))
        local = sql.replace("SELECT z.a)", "SELECT z.a FROM t z)")
        self.assertFalse(self.frame(local, local.replace("JOIN t x", "JOIN t z")))
