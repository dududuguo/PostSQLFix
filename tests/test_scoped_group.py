import contextlib
import io
import sqlite3
import unittest
from contextlib import closing
from unittest.mock import Mock

from postsqlfix.analysis.mysql_lookup import LookupEdge
from postsqlfix.core.cqs import FormalSchema
from postsqlfix.diagnostics.dialect.loader import load_dialect_config
from postsqlfix.repair.frame import check_frame
from postsqlfix.repair.related_filter import offers
from postsqlfix.repair.repair_context import RepairContext
from postsqlfix.repair.repair_orchestrator import RepairOrchestrator
from postsqlfix.repair.scoped_group import choices
from postsqlfix.validation.validator import HierarchicalValidator


class Picker:
    structured_choices = True

    def __init__(self, pick):
        self.pick = pick
        self.prompts = []

    def choose_lookup(self, prompt, temperature, *, option_count):
        self.prompts.append(prompt)
        return self.pick

    def fix_sql(self, **kw):
        return "give up"


class ScopedTests(unittest.TestCase):
    nested = "WITH x AS (SELECT a.id, SUM(a.v) AS z FROM t a) SELECT * FROM x"
    corr = (
        "SELECT a.name, SUM(a.v), EXISTS(SELECT 1 FROM u b WHERE b.id=a.id) "
        "FROM t a GROUP BY a.name"
    )
    filt = "SELECT a.id FROM t a WHERE a.flag='Y'"
    join = "SELECT a.id FROM t a JOIN w b ON a.flag=b.flag"
    message = "Error executing SQL: 1140 (42000): In aggregated query without GROUP BY, expression #1 contains nonaggregated column 'test.a.id'"

    def setUp(self):
        cols = {"t": {"id", "name", "v", "k"}, "u": {"k", "id", "flag"}, "w": {"flag", "id"}}
        sc = FormalSchema(
            set(cols),
            cols,
            {},
            [],
            {(t, k): ("varchar(10)" if k == "flag" else "int") for t in cols for k in cols[t]},
        )
        sc.grouping_keys = {t: [] for t in cols}
        sc.related_filters = (("t", "u", "k", "flag"),)
        sc.lookup_edges = (LookupEdge("u", "k", "t", "k", 3, 4),)
        cfg = load_dialect_config("mysql", profile="beaver")
        v = HierarchicalValidator(sc, "mysql", dialect_config=cfg)
        self.sc, self.cfg, self.v = sc, cfg, v

    def plans(self, q):
        es = self.v.validate_sql(q).errors
        return choices(q, es, self.sc, self.cfg) or offers(q, es, self.sc)

    def test_owner_and_shadow(self):
        (p,) = self.plans(self.nested)
        self.assertIn("FROM t a GROUP BY `a`.`id` ) SELECT * FROM x", p.sql)
        self.assertTrue(p.confirmed(self.message))
        self.assertFalse(p.confirmed(self.message.replace("a.id", "b.id")))
        self.assertFalse(p.confirmed(self.message.replace("1140", "1055")))
        (p,) = self.plans(self.corr)
        self.assertTrue(p.sql.strip().endswith("GROUP BY a.name, `a`.`id`"))
        self.assertFalse(self.plans(self.corr.replace("b.id=a.id", "b.id=b.k")))
        self.assertFalse(self.plans(self.corr.replace("b WHERE b.id", "a WHERE a.id")))

    def test_frame(self):
        for q in (self.corr, self.nested, self.filt, self.join):
            (p,) = self.plans(q)

            def rejected(s, terminal=True, rule=p.rule):
                return check_frame(
                    q,
                    s,
                    "mysql",
                    self.v.validate_sql(q).errors,
                    allow_restructure=True,
                    certified_lift=False,
                    terminal=terminal,
                    schema=self.sc,
                    closing=(rule, self.cfg) if rule else None,
                )

            self.assertFalse(rejected(p.sql))
            self.assertTrue(rejected(p.sql, False))
            self.assertTrue(rejected(p.sql, rule=None))
            self.assertTrue(rejected(p.sql.replace("a.id", "a.v", 1)))
            self.assertTrue(rejected(p.sql + " LIMIT 1"))

    def test_binary_group_choice_binds_full_grain_and_current_request(self):
        (p,) = self.plans(self.corr)
        self.assertIn("a.name, a.id", p.binary_prompt("summary"))

        class Binary(Picker):
            def choose_group(client, prompt):
                client.prompts.append(prompt)
                if client.pick == "stale":
                    ctx.query = "different output"
                    return 1
                return client.pick

            def choose_lookup(client, *args, **kw):
                raise AssertionError("Use only the grouping ballot")

        for vote in [1, 0, True, "1", "stale", None]:
            picker = Binary(vote)
            engine = Mock()
            engine.execute.side_effect = lambda s: (
                (None, self.message) if s == self.nested else ([(1,)], None)
            )
            loop = RepairOrchestrator(
                engine, "mysql", dialect_config=self.cfg, llm_client=picker, k_max=1
            )
            ctx = RepairContext("by id", self.nested, "db", self.sc, execution_error=self.message)
            with contextlib.redirect_stdout(io.StringIO()):
                loop.repair(ctx)
            self.assertEqual(bool(loop.last_verified_execution), type(vote) is int and vote == 1)
            self.assertEqual(loop.audit["attempts"], 1)
            self.assertEqual(len(picker.prompts), 1)
            self.assertIn("Intermediate query block", picker.prompts[0])
            self.assertIn("a.id", picker.prompts[0])
            if vote == "stale":
                self.assertEqual(loop.audit["events"][-1]["reason"], "stale_state")

    def test_bag(self):
        with closing(sqlite3.connect(":memory:")) as db:
            db.executescript("""
            CREATE TABLE t(id INT,k INT); CREATE TABLE u(k INT,flag TEXT); CREATE TABLE w(flag TEXT);
            INSERT INTO t VALUES(1,2),(1,2),(2,3),(3,NULL);
            INSERT INTO u VALUES(2,'Y'),(2,'Y'),(3,'N'),(NULL,'Y');
            INSERT INTO w VALUES('Y'),('Y');
            """)
            for q, n in [(self.filt, 2), (self.join, 4)]:
                (p,) = self.plans(q)
                self.assertEqual(db.execute(p.sql).fetchall(), [(1,)] * n)

    def test_no_predicate_leak(self):
        for q in [
            self.filt + " OR a.id=4",
            self.filt.replace("WHERE", "WHERE NOT"),
            self.filt.replace("'Y'", "1"),
            self.filt.replace("a.id", "a.flag"),
            self.join.replace("JOIN", "LEFT JOIN"),
            self.join.replace("b.flag", "b.id"),
            "WITH u AS (SELECT 1 AS k) " + self.filt,
        ]:
            self.assertFalse(self.plans(q), q)
        self.sc.lookup_edges = ()
        self.assertFalse(self.plans(self.filt))

    def test_choice_and_fallback(self):
        for answer, k, receipt, ok in [
            (1, 1, self.message, True),
            (0, 2, self.message, False),
            (True, 1, self.message, False),
            (1, 1, self.message.replace("a.id", "a.v"), False),
            (1, 1, None, False),
        ]:
            db = Mock()
            db.execute.side_effect = lambda s: (
                (None, receipt) if s == self.nested and receipt else ([(1,)], None)
            )
            picker = Picker(answer)
            loop = RepairOrchestrator(
                db, "mysql", dialect_config=self.cfg, llm_client=picker, k_max=k
            )
            ctx = RepairContext("by id", self.nested, "db", self.sc, execution_error=self.message)
            with contextlib.redirect_stdout(io.StringIO()):
                loop.repair(ctx)
            self.assertEqual(ctx.current_sql != self.nested, ok, loop.audit)
            self.assertLessEqual(loop.audit["attempts"], k)
            self.assertIsNone(getattr(loop, "_role_grant", None))
