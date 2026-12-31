import io
import sqlite3
import unittest
from contextlib import closing, redirect_stdout
from unittest.mock import Mock

from postsqlfix.core.cqs import FormalSchema
from postsqlfix.core.sql_parser import SQLParser
from postsqlfix.diagnostics.dialect.loader import load_dialect_config
from postsqlfix.repair.frame import check_frame
from postsqlfix.repair.joint_aggregate import Measure, offers, profile_measures
from postsqlfix.repair.repair_context import RepairContext
from postsqlfix.repair.repair_orchestrator import RepairOrchestrator
from postsqlfix.validation.validator import HierarchicalValidator


class Picker:
    structured_choices = True

    def __init__(self, answer):
        self.answer = answer
        self.prompts = []

    def fix_sql(self, **kw):
        return "give up"

    def choose_lookup(self, prompt, temperature, *, option_count):
        self.prompts.append(prompt)
        return self.answer


class JointTests(unittest.TestCase):
    q = (
        "SELECT p.GRP, COUNT(*) AS original_n, SUM(p.V) AS original_sum, "
        "SUM(p.UNITS) AS units, COUNT(p.UNITS) AS fact_n "
        "FROM programs p WHERE p.V>0 GROUP BY p.GRP ORDER BY p.GRP"
    )
    failure = "Error executing SQL: 1054 (42S22): Unknown column 'p.UNITS' in 'field list'"

    def setUp(self):
        cols = {
            "programs": {"GRP", "COURSE", "DEPT", "V", "YR"},
            "catalog": {"SUBJECT", "YR", "CODE", "DEPT", "UNITS"},
        }
        self.sc = FormalSchema(
            set(cols), cols, {}, [], {(t, c): "int" for t in cols for c in cols[t]}
        )
        self.cfg = load_dialect_config("mysql", profile="beaver")
        self.val = HierarchicalValidator(self.sc, "mysql", dialect_config=self.cfg)
        self.sc.joint_measures = (
            Measure(
                "programs",
                "catalog",
                "UNITS",
                "SUBJECT",
                "YR",
                (("COURSE", "CODE"), ("DEPT", "DEPT")),
                5,
                3,
            ),
        )

    def plans(self, q):
        return offers(q, self.val.validate_sql(q).errors, self.sc)

    def test_bag_oracle(self):
        with closing(sqlite3.connect(":memory:")) as db:
            db.executescript("""
                CREATE TABLE programs(GRP INT, COURSE INT, DEPT INT, V INT, YR INT);
                CREATE TABLE catalog(SUBJECT INT, YR INT, CODE INT, DEPT INT, UNITS INT);
                INSERT INTO programs VALUES(NULL,1,2,4,2020),(NULL,1,2,6,2020),
                (NULL,3,2,2,2020),(1,3,2,7,2020),(1,1,2,0,2021),(2,5,9,9,2021),(3,NULL,2,1,2020);
                INSERT INTO catalog VALUES(10,2020,1,2,4),(11,2021,1,2,4),(12,2020,3,2,10),
                (13,2020,NULL,2,800),(14,2020,1,7,500);
            """)

            def execute(q):
                (plan,) = self.plans(q)
                # SQLite spelling of MySQL NULL-safe key equality.
                return db.execute(plan.sql.replace("<=>", "IS")).fetchall()

            expected = [
                (None, 3, 12, 18, 3),
                (1, 1, 7, 10, 1),
                (2, 1, 9, None, 0),
                (3, 1, 1, None, 0),
            ]
            self.assertEqual(execute(self.q), expected)
            self.assertEqual(
                execute(self.q.replace("p.V>0", "p.V>0 AND p.UNITS > 5")),
                [(None, 1, 2, 10, 1), (1, 1, 7, 10, 1)],
            )
            self.assertEqual(
                execute(self.q.replace("p.V>0", "p.V>0 AND p.UNITS IS NOT NULL")), expected[:2]
            )
            self.assertEqual(
                execute(self.q.replace("p.GRP", "p.YR")),
                [(2020, 5, 20, 14, 2), (2021, 1, 9, None, 0)],
            )

    def test_only_measured_direction(self):
        rule = dict(
            source="programs",
            keys=["COURSE", "DEPT"],
            measure="UNITS",
            identity="SUBJECT",
            targets=[["catalog", "CODE", "DEPT", "YR"]],
        )
        for row, ok in [
            ((5, 5, 3), True),
            ((5, 4, 3), False),
            ((5, 5, 0), False),
            ((5, 5, 6), False),
        ]:
            cur = Mock()
            cur.fetchone.return_value = row
            self.assertEqual(bool(profile_measures(self.sc, cur, rule)), ok)
            self.assertIn("EXISTS", cur.execute.call_args[0][0])
        self.sc.joint_measures = ()
        self.assertFalse(self.plans(self.q))

    def test_ineligible(self):
        for q in [
            self.q.replace("SUM(p.UNITS)", "SUM(DISTINCT p.UNITS)"),
            self.q.replace("p.V>0", "p.UNITS>0 OR p.V>0"),
            self.q.replace("p.V>0", "p.UNITS>0 AND p.UNITS>1"),
            self.q.replace("p.V>0", "NOT (p.UNITS>0)"),
            self.q.replace("p.V>0", "RAND()>0"),
            self.q.replace("p.V>0", "p.UNITS>p.V"),
            self.q.replace("p.V>0", "p.UNITS>0 AND p.V>0 AND p.UNITS<5"),
            self.q.replace("p.V>0", "p.V>0 AND p.UNITS>0.5"),
            self.q.replace("p.GRP", "p.UNITS"),
            self.q.replace("p.GRP", "GRP"),
            self.q.replace("GROUP BY p.GRP", "GROUP BY p.GRP WITH ROLLUP"),
            self.q.replace("SUM(p.UNITS)", "SUM(p.UNITS) OVER ()"),
            self.q.replace("SUM(p.UNITS)", "SUM(p.UNITS+1)"),
            self.q.replace(" AS units, ", ", "),
            self.q.replace("ORDER BY", "HAVING COUNT(*)>1 ORDER BY"),
        ]:
            self.assertFalse(self.plans(q), q)

    def test_no_edit_leak(self):
        (p,) = self.plans(self.q)

        def reasons(s, rule="joint_aggregate", clean=True):
            return check_frame(
                self.q,
                s,
                "mysql",
                self.val.validate_sql(self.q).errors,
                allow_restructure=True,
                certified_lift=False,
                terminal=clean,
                schema=self.sc,
                closing=(rule, self.cfg) if rule else None,
            )

        self.assertFalse(reasons(p.sql))
        self.assertTrue(reasons(p.sql, None))
        self.assertTrue(reasons(p.sql, "source_role"))
        self.assertTrue(reasons(p.sql, clean=False))
        for change in [
            p.sql.replace("SUM(p.V)", "MIN(p.V)"),
            p.sql.replace("<=>", "="),
            p.sql.replace("p.V>0", "p.V>1", 1),
            p.sql.replace("SUM(_pf_f", "AVG(_pf_f"),
        ]:
            self.assertTrue(reasons(change))

    def test_choice_only_and_live_receipt(self):
        for answer, budget, receipt, expected in [
            (1, 2, self.failure, True),
            (0, 2, self.failure, False),
            (True, 2, self.failure, False),
            (1, 1, self.failure, False),
            (1, 2, "1055", False),
            (1, 2, self.failure.replace("p.UNITS", "x.UNITS"), False),
        ]:
            client = Picker(answer)
            db = Mock()
            db.execute.side_effect = lambda q: (None, receipt) if q == self.q else ([(1,)], None)
            loop = RepairOrchestrator(
                db,
                "mysql",
                llm_client=client,
                dialect_config=self.cfg,
                k_max=budget,
                max_candidates_per_state=5,
            )
            ctx = RepairContext(
                "catalog units by group", self.q, "db", self.sc, execution_error=self.failure
            )
            with redirect_stdout(io.StringIO()):
                loop.repair(ctx)
            self.assertEqual(ctx.current_sql != self.q, expected, loop.audit)
            self.assertLessEqual(loop.audit["attempts"], budget)
            self.assertIsNone(getattr(loop, "_role_grant", None))
            if expected:
                self.assertIn("NONE", client.prompts[0])
                self.assertEqual(loop.audit["events"][-1]["proposal"], "joint_aggregate")
            elif answer == 0:
                ok, _ = loop._verify_repair_candidate(
                    self.q,
                    self.plans(self.q)[0].sql,
                    ctx.validation_errors,
                    SQLParser("mysql"),
                    self.val,
                    True,
                    closing="joint_aggregate",
                )
                self.assertFalse(ok)
