"""Offline regression cases for lookup gate."""

import io
import sqlite3
import unittest
from collections import Counter
from contextlib import closing, redirect_stdout
from dataclasses import replace
from unittest.mock import Mock

from postsqlfix.analysis.mysql_lookup import lookup_plans, profile_lookups, render_plan
from postsqlfix.core.cqs import FormalSchema
from postsqlfix.core.sql_parser import SQLParser
from postsqlfix.repair.repair_orchestrator import RepairOrchestrator
from postsqlfix.validation.validator import HierarchicalValidator


class Fixture:
    """Only SELECT statements. CTEs supply both relations on every statement."""

    def __init__(self, conn):
        self.conn = conn
        self.extra = ""
        self.calls = []

    def execute(self, sql):
        self.calls.append(sql)
        data = (
            "WITH floors(building_key,level_no,id) AS "
            "(SELECT 1,3,1 UNION ALL SELECT 1,3,2 UNION ALL SELECT 2,4,3 "
            "UNION ALL SELECT 3,6,4 UNION ALL SELECT NULL,7,5), "
            "buildings(building_key,name,id) AS (SELECT 1,'a',1 UNION ALL SELECT 2,'b',2 "
            "UNION ALL SELECT NULL,'c',3 UNION ALL SELECT NULL,'d',4 " + self.extra + ") "
        )
        cur = self.conn.cursor()
        try:
            cur.execute(sql if sql.startswith("WITH RECURSIVE") else data + sql)
            self.rows = cur.fetchall()
            return self.rows, None if self.rows else "No result returned"
        finally:
            cur.close()

    def fetchone(self):
        return self.rows[0]


class LookupGate(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.conn = sqlite3.connect(":memory:")
        cls.addClassCleanup(cls.conn.close)

    def setUp(self):
        self.db = Fixture(self.conn)
        cols = {
            "floors": {"building_key", "level_no", "id"},
            "buildings": {"building_key", "name", "id"},
        }
        self.schema = FormalSchema(
            set(cols), cols, {}, [], {(t, c): "int" for t in cols for c in cols[t]}
        )
        self.schema.lookup_edges = self.profile()
        self.validator = HierarchicalValidator(self.schema, "mysql")
        self.parser = SQLParser("mysql")
        self.loop = RepairOrchestrator(self.db, "mysql", llm_client=Mock())
        self.db.calls.clear()

    def profile(self, reachable=False):
        return profile_lookups(
            self.schema, self.db, key_suffixes=("_key",), allow_unreachable_duplicates=reachable
        )

    def errors(self, sql):
        return self.validator.validate_sql(sql).errors

    def propose(self, sql, candidate, errors=None):
        with redirect_stdout(io.StringIO()):
            return self.loop._verify_repair_candidate(
                sql,
                candidate,
                self.errors(sql) if errors is None else errors,
                self.parser,
                self.validator,
                True,
            )

    def test_left_bag_and_nulls(self):
        (edge,) = self.schema.lookup_edges
        self.assertEqual((edge.rows, edge.matched), (5, 3))
        sql = "SELECT f.level_no,f.name FROM floors f WHERE f.level_no>1"
        (plan,) = lookup_plans(self.errors(sql))
        fixed = render_plan(sql, plan)
        self.assertTrue(self.propose(sql, fixed)[0])
        self.assertEqual(
            Counter(self.db.rows), Counter([(3, "a"), (3, "a"), (4, "b"), (6, None), (7, None)])
        )
        self.assertEqual(len(self.db.execute(fixed + " AND buildings.name IS NOT NULL")[0]), 3)

    def test_literal_dot_is_not_qualification(self):
        self.schema.columns["floors"].add("f.name")
        sql = "SELECT f.name, `f.name` FROM floors f WHERE f.id=1"
        (plan,) = lookup_plans(self.errors(sql))
        fixed = render_plan(sql, plan)
        self.assertFalse(self.propose(sql, fixed.replace("`f.name`", "`buildings`.`name`"))[0])
        self.assertFalse(self.db.calls)
        # One local column and one joined column share a dotted display.
        with closing(self.conn.cursor()) as cur:
            cur.execute(
                "WITH floors AS (SELECT 1 AS id, 1 AS building_key, 'keep' AS `f.name`), "
                "buildings AS (SELECT 1 AS building_key, 'joined' AS name) " + fixed
            )
            self.assertEqual(cur.fetchall(), [("joined", "keep")])

    def test_unreachable_and_reachable_duplicates(self):
        self.db.extra = " UNION ALL SELECT 8,'x',5 UNION ALL SELECT 8,'y',6"
        self.assertFalse(self.profile())
        self.assertEqual(self.profile(True), self.schema.lookup_edges)
        self.db.extra += " UNION ALL SELECT 1,'z',7"
        self.assertFalse(self.profile(True))
        joined = self.db.execute(
            "SELECT f.id FROM floors f LEFT JOIN buildings b ON f.building_key=b.building_key"
        )[0]
        self.assertEqual(len(joined), 7)

    def test_roles_and_correlated_names(self):
        sql = "SELECT f.name FROM floors f JOIN floors g ON f.id=g.id"
        (plan,) = lookup_plans(self.errors(sql))
        self.assertEqual(plan.alias, "f")
        self.assertTrue(self.propose(sql, render_plan(sql, plan))[0])
        correlated = "SELECT f.name FROM floors f WHERE EXISTS (SELECT 1 WHERE id=1)"
        self.assertFalse(lookup_plans(self.errors(correlated)))
        local = correlated.replace("1 WHERE", "1 FROM floors g WHERE")
        (plan,) = lookup_plans(self.errors(local))
        self.assertEqual(plan.column, "name")
        self.assertIn("SELECT `buildings`.`name`", render_plan(local, plan))
        self.assertFalse(lookup_plans(self.errors(local.replace("f.name", "f.unknown"))))

    def test_local_retry_after_draft_rejection(self):
        class Model:
            structured_choices = True

            def fix_sql(self, **kwargs):
                return "SELECT 1 FROM floors f"

            def choose_lookup(self, prompt, temperature, *, option_count):
                self.prompt = prompt
                self.count = option_count
                return 1

        from postsqlfix.repair.repair_context import RepairContext

        model = Model()
        sql = "SELECT f.level FROM floors f WHERE f.level>1"
        ctx = RepairContext(
            "Which levels?", sql, "fixture", self.schema, dialect="mysql", execution_error="1054"
        )
        loop = RepairOrchestrator(self.db, "mysql", llm_client=model, max_candidates_per_state=2)
        with redirect_stdout(io.StringIO()):
            loop.repair(ctx)
        self.assertEqual(model.count, 1)
        self.assertIn("f.level -> f.level_no", model.prompt)
        self.assertEqual(ctx.current_sql.count("`f`.`level_no`"), 2)
        self.assertEqual(self.db.calls, [ctx.current_sql])
        self.assertEqual([e["accepted"] for e in loop.audit["events"]], [False, True])
        self.assertEqual(loop.audit["events"][-1]["proposal"], "local_retry")

    def test_grouped_lookup_cannot_rename_an_attribute(self):
        from postsqlfix.repair.frame import check_frame

        sql = "SELECT f.name FROM floors f"
        errors = self.errors(sql)
        (plan,) = lookup_plans(errors)
        for bad in (replace(plan, column="id"), replace(plan, extra=(("f.other", "name"),))):
            errors[0].context["lookup_plans"] = (bad,)
            self.assertFalse(lookup_plans(errors))
            self.assertTrue(
                check_frame(
                    sql,
                    render_plan(sql, bad),
                    "mysql",
                    errors,
                    allow_restructure=True,
                    certified_lift=False,
                )
            )

    def test_strict_descent_cannot_reopen_history_or_clean_state(self):
        sql = "SELECT f.name,f.zz,f.aa FROM floors f WHERE f.level_no>1"
        (plan,) = lookup_plans(self.errors(sql))
        a = render_plan(sql, plan)
        self.assertTrue(self.propose(sql, a)[0])
        m = self.loop.monitor
        retired = m.resolved.copy()
        self.assertEqual(len(retired), 1)
        revived = a.replace("f.zz", "f.name").replace("f.aa", "f.id")
        ok, reason = self.propose(a, revived)
        self.assertFalse(ok)
        self.assertIn("reintroduces", reason["reason"])
        self.assertEqual(m.resolved, retired)
        self.assertEqual(len(m.steps), 2)
        good = a.replace("f.zz", "f.level_no").replace("f.aa", "f.id")
        self.assertTrue(self.propose(a, good)[0])
        self.assertFalse(self.propose(good, good.replace("f.level_no,", "f.id,"))[0])
        self.assertEqual(len(m.resolved), 3)
        self.assertEqual(self.db.calls, [good])
        self.assertEqual(self.loop.last_verified_execution, (good, None))

    def test_same_keys_cannot_replace_authorized_plans(self):
        sql = "SELECT f.name FROM floors f"
        errors = self.errors(sql)
        (plan,) = lookup_plans(errors)
        fake = replace(plan, edge=replace(plan.edge, key="id", target_key="id"))
        errors[0].context["lookup_plans"] = (fake,)
        forged = render_plan(sql, fake)
        self.assertFalse(self.propose(sql, forged, errors)[0])
        self.assertFalse(self.db.calls)
        self.assertTrue(self.propose(sql, render_plan(sql, plan))[0])

    def test_recursive_two_steps(self):
        sql = (
            "WITH RECURSIVE walk(n,cost) AS (SELECT 0,1 UNION ALL "
            "SELECT old.n+1,old.cost+2 FROM walk w WHERE w.n<10) SELECT * FROM walk"
        )
        partial = sql.replace("old.n", "w.n")
        final = partial.replace("old.cost", "w.cost")
        self.assertFalse(self.propose(sql, final)[0])
        self.assertTrue(self.propose(sql, partial)[0])
        self.assertFalse(self.propose(partial, final.replace("<10", "<12"))[0])
        self.assertTrue(self.propose(partial, final)[0])
        self.assertEqual(self.db.calls, [final])
        self.assertEqual(sorted(self.db.rows), [(i, 1 + 2 * i) for i in range(11)])


if __name__ == "__main__":
    unittest.main()
