import sqlite3
from contextlib import redirect_stdout
from io import StringIO
from unittest import TestCase
from unittest.mock import Mock

from postsqlfix.api.validator_api import get_schema
from postsqlfix.repair.mysql_hints import binding_hints
from postsqlfix.repair.name_order import origin_alias
from postsqlfix.repair.repair_context import RepairContext
from postsqlfix.repair.repair_orchestrator import RepairOrchestrator
from postsqlfix.validation.validator import HierarchicalValidator


class TestNameOrder(TestCase):
    def setUp(self):
        self.schema = get_schema(
            dict(
                tables=["t", "u"],
                columns={"t": ["a", "b"], "u": ["a", "c"]},
                primary_keys={},
                foreign_keys=[],
            )
        )
        self.v = HierarchicalValidator(self.schema, "mysql")

    def patch(self, q):
        return origin_alias(q, self.v.validate_sql(q).errors, self.schema)

    def test_same_column_another_table(self):
        q = "SELECT t.a FROM t x JOIN u y ON x.b=y.a"
        self.assertEqual(self.patch(q).sql, q.replace("t.a", "`x`.a"))
        hints = binding_hints(q, self.v.validate_sql(q).errors, self.schema)
        self.assertIn("Only `x` traces to `t`", hints)
        self.assertNotIn("y.a (", hints)

    def test_unchanged_chain(self):
        q = "WITH p AS (SELECT a,b FROM t), d AS (SELECT a FROM p) SELECT t.a FROM d"
        self.assertEqual(self.patch(q).sql, q.replace("t.a", "`d`.a"))
        for bad in [
            q.replace("t.a", "t.b"),
            q.replace("SELECT a FROM p", "SELECT b AS a FROM p"),
            q.replace("SELECT a,b", "SELECT a+1 AS a,b"),
            q.replace("p AS", "p(a,b) AS"),
            q.replace("SELECT a,b", "SELECT a,missing"),
            q.replace("SELECT a,b", "SELECT *"),
        ]:
            self.assertIsNone(self.patch(bad), bad)

    def test_ambiguous_origins_are_counted_before_column_filter(self):
        for q in [
            "SELECT t.a FROM t x JOIN t y ON x.b=y.a",
            "WITH p AS (SELECT a FROM t), d AS (SELECT b FROM t) SELECT t.a FROM p CROSS JOIN d",
            "SELECT t.a FROM t x JOIN u t ON x.a=t.a",
            "SELECT x.a FROM t x WHERE EXISTS (SELECT t.a FROM t y)",
            "SELECT t.a FROM t x JOIN u y ON t.a=x.b",
            "SELECT t.a FROM u y JOIN u z ON t.a=z.a JOIN t x ON x.b=y.a",
        ]:
            self.assertIsNone(self.patch(q), q)

    def test_shadowed_source_stays_unchanged(self):
        q = "WITH p AS (SELECT t.a FROM t x) SELECT t.a FROM p JOIN u t ON t.a=p.a"
        self.assertEqual(self.patch(q).sql, q.replace("t.a", "`x`.a", 1))

    def test_automatic_join_and_filter(self):
        q = "SELECT t.a FROM t x JOIN u y ON t.b=y.a WHERE t.a>0"
        conn = sqlite3.connect(":memory:")
        self.addCleanup(conn.close)
        conn.executescript(
            "CREATE TABLE t(a,b); CREATE TABLE u(a,c); INSERT INTO t VALUES(7,2); INSERT INTO u VALUES(2,8);"
        )
        client = Mock()
        db = Mock()
        db.execute.side_effect = lambda sql: (conn.execute(sql).fetchall(), None)
        loop = RepairOrchestrator(db, "mysql", llm_client=client, k_max=1)
        ctx = RepairContext("test", q, "db", self.schema, execution_error="1054")
        with redirect_stdout(StringIO()):
            loop.repair(ctx)
        self.assertEqual(conn.execute(ctx.current_sql).fetchall(), [(7,)])
        self.assertEqual(loop.audit["events"][0]["proposal"], "origin_alias")
        self.assertEqual(loop.audit["accepted"], 1)
        client.fix_sql.assert_not_called()

    def test_unrelated_projection_label_is_not_renamed(self):
        self.assertIsNone(self.patch("WITH d AS (SELECT t.a+1 FROM t x) SELECT * FROM d"))
        self.assertIsNone(self.patch("SELECT t.a,t.missing FROM t x CROSS JOIN u y"))
        self.assertIsNone(
            self.patch("WITH c AS (SELECT t.a FROM t x UNION ALL SELECT a FROM u) SELECT * FROM c")
        )
