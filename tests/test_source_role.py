import io
import sqlite3
import unittest
from contextlib import closing, redirect_stdout
from unittest.mock import Mock

from postsqlfix.core.cqs import FormalSchema
from postsqlfix.core.sql_parser import SQLParser
from postsqlfix.diagnostics.dialect.loader import load_dialect_config
from postsqlfix.repair.frame import check_frame
from postsqlfix.repair.repair_context import RepairContext
from postsqlfix.repair.repair_orchestrator import RepairOrchestrator
from postsqlfix.repair.source_role import offers, profile_roles
from postsqlfix.validation.validator import HierarchicalValidator


class Picker:
    structured_choices = True

    def __init__(self, letter):
        self.letter = letter
        self.prompts = []

    def fix_sql(self, **kwargs):
        return "give up"

    def choose_lookup(self, prompt, temperature, *, option_count):
        self.prompts.append((prompt, option_count))
        return self.letter


class RoleTests(unittest.TestCase):
    q = (
        "SELECT d.code, SUM(c.total_units) AS units FROM programs c JOIN dept d "
        "ON c.department = d.code WHERE c.total_units > 0 GROUP BY d.code"
    )
    err = "Error executing SQL: 1054 (42S22): Unknown column 'c.total_units' in 'field list'"
    rules = dict(
        sources=["programs"],
        missing=["TOTAL_UNITS"],
        original_key="DEPARTMENT",
        peer_key="CODE",
        peers=["dept"],
        targets=[["catalog", "DEPT", "YEAR", "catalog by academic year"]],
    )

    def setUp(self):
        cols = {
            "programs": {"DEPARTMENT", "DEGREE"},
            "dept": {"CODE"},
            "catalog": {"SUBJECT_ID", "YEAR", "DEPT", "TOTAL_UNITS"},
        }
        self.sc = FormalSchema(
            set(cols), cols, {}, [], {(t, c): "int" for t in cols for c in cols[t]}
        )
        self.cfg = load_dialect_config("mysql", profile="beaver")
        self.val = HierarchicalValidator(self.sc, "mysql", dialect_config=self.cfg)
        self.sc.source_roles = self.profile()

    def profile(self, extra=""):
        with closing(sqlite3.connect(":memory:")) as db:
            db.executescript(
                """
                CREATE TABLE catalog(SUBJECT_ID INT,YEAR INT,DEPT INT,TOTAL_UNITS INT);
                CREATE TABLE dept(CODE INT);
                INSERT INTO catalog VALUES(1,2020,5,3),(1,2021,5,4);
                INSERT INTO dept VALUES(5);
            """
                + extra
            )

            # Count the pairs independently on SQLite.
            class Cursor:
                def execute(self, sql):
                    self.row = db.execute(
                        sql.replace(
                            "COUNT(DISTINCT SUBJECT_ID,`YEAR`)",
                            "(SELECT COUNT(*) FROM (SELECT DISTINCT SUBJECT_ID,YEAR FROM catalog))",
                        )
                    ).fetchone()

                def fetchone(self):
                    return self.row

            return profile_roles(self.sc, Cursor(), self.rules)

    def options(self, q):
        return offers(q, self.val.validate_sql(q).errors, self.sc)

    def test_protected_sites(self):
        (p,) = self.options(self.q)
        self.assertEqual(
            p.sql, self.q.replace("programs", "`catalog`").replace("c.department", "c.`DEPT`")
        )

        def frame(s, terminal=True, rule="source_role"):
            return check_frame(
                self.q,
                s,
                "mysql",
                self.val.validate_sql(self.q).errors,
                allow_restructure=True,
                certified_lift=False,
                terminal=terminal,
                schema=self.sc,
                closing=(rule, self.cfg) if rule else None,
            )

        self.assertFalse(frame(p.sql))
        self.assertTrue(frame(p.sql, False))
        self.assertTrue(frame(p.sql, rule=None))
        for s in [
            p.sql.replace("SUM", "AVG"),
            p.sql.replace("> 0", "> 2"),
            p.sql.replace("d.code", "d.other"),
            p.sql.replace("c.`DEPT`", "c.`YEAR`"),
        ]:
            self.assertTrue(frame(s))

    def test_ineligible(self):
        for s in [
            self.q.replace("JOIN", "LEFT JOIN"),
            self.q.replace("c.department", "c.degree"),
            self.q.replace("SUM(", "c.degree, SUM("),
            self.q.replace("SUM(", "c.*, SUM("),
            self.q.replace("SUM(", "c.other, SUM("),
            self.q.replace("SUM(", "(SELECT c.degree), SUM("),
            "WITH catalog AS (SELECT 1 AS dept) " + self.q,
            self.q.replace("total_units", "degree"),
        ]:
            self.assertFalse(self.options(s), s)
        for extra in [
            "INSERT INTO dept VALUES(5);",
            "DELETE FROM dept;",
            "UPDATE catalog SET TOTAL_UNITS=NULL;",
        ]:
            self.sc.source_roles = self.profile(extra)
            self.assertFalse(self.options(self.q))

    def trial(self, letter=1, receipt=err, budget=2, fail=False):
        picker = Picker(letter)
        db = Mock()
        db.execute.side_effect = lambda q: (
            (None, receipt)
            if q == self.q and receipt
            else (None, "1055")
            if fail
            else ([(1,)], None)
        )
        loop = RepairOrchestrator(
            db,
            "mysql",
            llm_client=picker,
            dialect_config=self.cfg,
            k_max=budget,
            max_candidates_per_state=5,
        )
        ctx = RepairContext(
            "catalog units by department", self.q, "db", self.sc, execution_error=self.err
        )
        with redirect_stdout(io.StringIO()):
            loop.repair(ctx)
        self.assertLessEqual(loop.audit["attempts"], budget)
        self.assertIsNone(getattr(loop, "_role_grant", None))
        return loop, ctx, picker

    def test_singleton_still_needs_choice(self):
        loop, ctx, picker = self.trial()
        self.assertEqual(ctx.current_sql, self.options(self.q)[0].sql, loop.audit)
        self.assertEqual(loop.audit["attempts"], 2)
        self.assertEqual(picker.prompts[0][1], 1)
        self.assertIn("NONE", picker.prompts[0][0])
        self.assertEqual(loop.audit["events"][-1]["proposal"], "source_role")
        for kw in [
            dict(letter=0),
            dict(letter=True),
            dict(letter=2),
            dict(budget=1),
            dict(receipt=None),
            dict(receipt=self.err.replace("c.", "x.")),
            dict(receipt="1055"),
            dict(receipt="connection timed out"),
            dict(fail=True),
        ]:
            loop, ctx, picker = self.trial(**kw)
            self.assertEqual(ctx.current_sql, self.q, (kw, loop.audit))

    def test_decline_grants_nothing(self):
        loop, ctx, _ = self.trial(letter=0, budget=5)
        ok, reason = loop._verify_repair_candidate(
            self.q,
            self.options(self.q)[0].sql,
            ctx.validation_errors,
            SQLParser("mysql"),
            self.val,
            True,
            closing="source_role",
        )
        self.assertFalse(ok)
        self.assertIn("Missing current source", reason["reason"])
