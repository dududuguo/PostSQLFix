import io
import sqlite3
import unittest
from collections import Counter
from contextlib import closing, redirect_stdout
from unittest.mock import Mock

from postsqlfix.core.cqs import FormalSchema
from postsqlfix.core.sql_parser import SQLParser
from postsqlfix.diagnostics.dialect.loader import load_dialect_config
from postsqlfix.repair.mysql_canonical import canonical
from postsqlfix.repair.repair_context import RepairContext
from postsqlfix.repair.repair_orchestrator import RepairOrchestrator
from postsqlfix.validation.validator import HierarchicalValidator


class CanonicalTests(unittest.TestCase):
    full = (
        "SELECT a.x AS ax,b.x AS bx FROM t a FULL OUTER JOIN u b "
        "ON a.k=b.k AND a.y=b.y ORDER BY ax,bx"
    )
    ranks = "SELECT a.k,a.y,COUNT(DISTINCT a.x) OVER (PARTITION BY a.k,a.y) AS n FROM t a"
    key = "SELECT key FROM u WHERE key='key'"
    moment = "SELECT SUM((t.x - AVG(t.x)) * (t.x - AVG(t.x))) / COUNT(*) AS v FROM t"

    def test_moment_scope(self):
        kind = "NESTED_AGGREGATE_FUNCTION"
        fixed = "SELECT (VAR_POP(t.x) * COUNT(t.x)) / COUNT(*) AS v FROM t"
        for divisor in ("*", "t.y", "t.x"):
            q = self.moment.replace("COUNT(*)", f"COUNT({divisor})")
            self.assertEqual(
                canonical(q, kind, self.cfg),
                ("centered_sum", fixed.replace("COUNT(*)", f"COUNT({divisor})")),
            )
        for q in (
            self.moment.replace("AVG(t.x)", "AVG(t.y)"),
            self.moment.replace("AVG(t.x)", "AVG(DISTINCT t.x)"),
            self.moment.replace(" * ", " + "),
            self.moment.replace(" / ", " OVER () / "),
            self.moment.replace("t.x", "t.y", 1),
        ):
            self.assertIsNone(canonical(q, kind, self.cfg))

    def test_reserved_projection(self):
        q = "SELECT RANK() OVER (ORDER BY key) AS rank FROM u WHERE key='rank'"
        self.assertEqual(
            canonical(q, "PARSE_ERROR", self.cfg),
            (
                "reserved_key",
                "SELECT RANK() OVER (ORDER BY `key`) AS `rank` FROM u WHERE `key`='rank'",
            ),
        )

    def setUp(self):
        self.cfg = load_dialect_config("mysql", profile="beaver")
        cols = {"t": {"k", "x", "y"}, "u": {"k", "x", "y", "key"}}
        self.sc = FormalSchema(
            set(cols), cols, {}, [], {(t, c): "int" for t in cols for c in cols[t]}
        )

    def test_full_bag(self):
        with closing(sqlite3.connect(":memory:")) as db:
            db.executescript("""
            CREATE TABLE t(k INT,x INT,y INT);
            CREATE TABLE u(k INT,x INT,y INT);
            INSERT INTO t VALUES(1,1,2),(1,1,2),(1,3,4),(NULL,5,3);
            INSERT INTO u VALUES(1,7,2),(1,7,2),(NULL,9,3),(1,8,NULL);
            """)
            for q in [
                self.full,
                self.full.replace(" ORDER BY", " WHERE a.x IS NULL ORDER BY"),
                self.full + " LIMIT 2",
            ]:
                rule, out = canonical(q, "MYSQL_FULL_JOIN", self.cfg)
                self.assertEqual(rule, "full_bag")
                self.assertIn("UNION ALL", out)
                self.assertEqual(Counter(db.execute(out)), Counter(db.execute(q)))
        for change in ["a.k <=> b.k", "a.k=b.k OR a.y=b.y", "a.k=a.y", "a.k > b.k"]:
            self.assertIsNone(
                canonical(
                    self.full.replace("a.k=b.k AND a.y=b.y", change), "MYSQL_FULL_JOIN", self.cfg
                )
            )
        self.assertIsNone(
            canonical(self.full.replace("a.x AS ax", "*"), "MYSQL_FULL_JOIN", self.cfg)
        )

    def test_distinct_and_nulls(self):
        with closing(sqlite3.connect(":memory:")) as db:
            db.create_function("IF", 3, lambda c, t, f: t if c else f)
            db.executescript("""
            CREATE TABLE t(k INT,x INT,y INT);
            INSERT INTO t VALUES(1,2,1),(1,2,1),(1,NULL,1),(NULL,NULL,3),
                                (2,2,2),(2,8,2),(NULL,NULL,3);
            """)
            for part, expr in [("PARTITION BY a.k,a.y", "b.k IS a.k AND b.y IS a.y"), ("", "TRUE")]:
                q = self.ranks.replace("PARTITION BY a.k,a.y", part)
                _, out = canonical(q, "MYSQL_WINDOW_DISTINCT", self.cfg)
                ref = (
                    "SELECT a.k,a.y,(SELECT COUNT(DISTINCT b.x) FROM t b WHERE "
                    + expr
                    + ") FROM t a"
                )
                self.assertEqual(Counter(db.execute(out)), Counter(db.execute(ref)))
        for q in (
            self.ranks.replace("a.y)", "a.y ORDER BY a.x)"),
            self.ranks.replace("a.y)", "a.y ROWS UNBOUNDED PRECEDING)"),
            self.ranks.replace("a.x)", "a.x+1)"),
            self.ranks.replace("COUNT", "AVG"),
        ):
            self.assertIsNone(canonical(q, "MYSQL_WINDOW_DISTINCT", self.cfg))

    def test_syntax_spans(self):
        self.assertEqual(
            canonical(self.key, "PARSE_ERROR", self.cfg),
            ("reserved_key", "SELECT `key` FROM u WHERE `key`='key'"),
        )
        for q in (
            "SELECT u.key FROM u",
            "SELECT 'key' FROM u",
            "SELECT 1; SELECT key FROM u",
            "SELECT 1 AS key",
            "SELECT `key` FROM u",
            "SELECT key FROM u /* key */",
        ):
            self.assertIsNone(canonical(q, "PARSE_ERROR", self.cfg), q)
        q = "SELECT SUM(t.x) OVER (ORDER BY t.k ROWS BETWEEN CURRENT ROW AND NEXT 2 ROWS) AS n FROM t"
        self.assertEqual(
            canonical(q, "PARSE_ERROR", self.cfg)[1], q.replace("NEXT 2 ROWS", "2 FOLLOWING")
        )
        self.assertIsNone(canonical(q, "PARSE_ERROR", load_dialect_config("mysql")))

    def test_automatic_but_charged(self):
        for q, code in [
            (self.full, "1064"),
            (self.ranks, "1235"),
            (self.key, "1064"),
            (self.moment, "1111"),
        ]:
            for old, new, ok in [
                (code, None, True),
                (code, "1055", False),
                ("1045", None, False),
                (None, None, False),
            ]:
                engine = Mock()

                def execute(text):
                    err = old if text == q else new
                    return (None, err) if err else ([(1,)], None)

                engine.execute.side_effect = execute
                client = Mock()
                client.fix_sql.return_value = "give up"
                runner = RepairOrchestrator(
                    engine, "mysql", llm_client=client, dialect_config=self.cfg, k_max=1
                )
                ctx = RepairContext("test", q, "db", self.sc, execution_error=code)
                with redirect_stdout(io.StringIO()):
                    runner.repair(ctx)
                self.assertEqual(ctx.current_sql != q, ok, (q, old, new, runner.audit))
                self.assertLessEqual(runner.audit["attempts"], 1)
                self.assertIsNone(getattr(runner, "_role_grant", None))
                if ok:
                    client.fix_sql.assert_not_called()
                    self.assertEqual(runner.audit["events"][0]["kind"], "auto")
                elif old == code:
                    v = HierarchicalValidator(self.sc, "mysql", dialect_config=self.cfg)
                    valid, _ = runner._verify_repair_candidate(
                        q,
                        "SELECT 1",
                        ctx.validation_errors,
                        SQLParser("mysql"),
                        v,
                        True,
                        closing="full_bag",
                    )
                    self.assertFalse(valid)
