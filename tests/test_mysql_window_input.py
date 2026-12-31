import unittest
from copy import deepcopy

import test_mysql_close as fixture
from sqlglot import exp

from postsqlfix.core.sql_parser import parse_mysql_query
from postsqlfix.diagnostics.dialect.loader import load_dialect_config
from postsqlfix.repair.frame import check_frame
from postsqlfix.repair.mysql_close import final_plans
from postsqlfix.repair.mysql_window_input import _clauses_match

WIN = "RANK() OVER (PARTITION BY t.a ORDER BY t.b DESC)"
GROUP = (
    f"SELECT t.a,MAX({WIN}) AS hi,COUNT(*) AS n,COUNT(t.b) AS nb FROM t "
    "WHERE t.c>=0 GROUP BY t.a HAVING COUNT(*)>1 ORDER BY hi,t.a LIMIT 3"
)
COND = (
    "SELECT u.amount,MAX(CASE WHEN t.c>0 THEN " + WIN + " END) AS hi,"
    "VAR_SAMP(t.b) AS variance_b,AVG(t.b) AS mean_b FROM t "
    "LEFT JOIN u ON t.u_key=u.u_key WHERE t.a>0 GROUP BY u.amount ORDER BY u.amount"
)


class WindowInputTest(unittest.TestCase):
    def setUp(self):
        self.s = fixture.MySQLClosingTest()
        self.s.setUp()
        self.addCleanup(self.s.doCleanups)

    def plan(self, q):
        (p,) = self.s.plans(q)
        self.assertEqual(p.rule, "window_input")
        self.assertFalse(self.s.errors(p.sql))
        return p.sql

    def test_window_first_preserves_each_consumer(self):
        sql = self.plan(GROUP)
        self.assertEqual(sql.count("RANK()"), 1)
        self.assertIn("WHERE t.c >= 0) AS _psf GROUP BY", sql)
        self.assertIn("HAVING COUNT(*) > 1 ORDER BY hi", sql)
        self.assertTrue(sql.endswith("LIMIT 3"))
        self.assertEqual(
            [x.output_name for x in parse_mysql_query(sql).expressions], ["a", "hi", "n", "nb"]
        )
        sql = self.plan(COND)
        self.assertIn("LEFT JOIN u ON t.u_key = u.u_key WHERE t.a > 0", sql)
        self.assertIn("VAR_SAMP(", sql)
        self.assertNotIn("VARIANCE(", sql)

    def test_positions_and_empty_consumer(self):
        q = f"SELECT MAX({WIN}) AS last_pos,MIN({WIN}) AS first_pos,COUNT(*) AS n FROM t"
        self.assertEqual(self.plan(q).count("RANK()"), 1)
        self.assertNotIn("GROUP BY", self.plan(q + " WHERE t.a<0"))
        q = "SELECT a,SUM(CASE WHEN b>LAG(b) OVER(PARTITION BY a ORDER BY c) THEN 1 ELSE 0 END) AS n FROM t GROUP BY a"
        self.plan(q)

    def test_cte_block_ownership_and_analytic_consumer(self):
        for q in (
            "WITH g AS (" + GROUP + ") SELECT g.a,g.hi FROM g",
            "WITH p AS (SELECT t.a,t.b,t.c FROM t) " + GROUP.replace("FROM t", "FROM p AS t"),
            "WITH p AS (SELECT t.a,t.b FROM t) SELECT p.a,AVG(COUNT(*) OVER "
            "(PARTITION BY p.a)) OVER() AS avg_n FROM p ORDER BY p.a",
        ):
            with self.subTest(q=q):
                sql = self.plan(q)
                self.assertEqual(sql.count("WITH "), 1)
        legacy = "SELECT t.a, AVG(COUNT(*) OVER (PARTITION BY t.a)) OVER() AS n FROM t"
        self.assertEqual(self.s.plans(legacy)[0].rule, "window_stage")

    def test_refuse_mixed_phases_and_unresolved_roles(self):
        for q in (
            GROUP.replace("COUNT(*) AS n", "SUM(t.b) OVER () AS n"),
            GROUP.replace(WIN, "RANK() OVER (ORDER BY SUM(t.b))"),
            GROUP.replace(WIN, "AVG(SUM(t.b) OVER()) OVER()"),
            GROUP.replace("GROUP BY t.a", "GROUP BY 1"),
            GROUP.replace("GROUP BY t.a", "GROUP BY hi"),
            GROUP.replace("MAX(" + WIN + ") AS hi", "MAX(" + WIN + ")"),
            GROUP.replace("t.a,MAX", "t.*,MAX"),
            GROUP.replace("FROM t", "FROM t JOIN u USING(u_key)"),
            GROUP.replace("SELECT", "SELECT DISTINCT"),
            GROUP.replace("t.b DESC", "RAND()"),
            GROUP.replace("WHERE t.c>=0", "WHERE t.c> (SELECT MAX(u.amount) FROM u)"),
            "SELECT u.amount FROM u WHERE EXISTS (" + GROUP.replace("t.c>=0", "t.c>u.amount") + ")",
            GROUP + " /* unknown */",
            GROUP.replace("t.c>=0", "t.c>=?"),
        ):
            with self.subTest(q=q):
                self.assertFalse(self.s.plans(q))

    def test_no_authority_from_generic_config_or_stale_analysis(self):
        errors = self.s.errors(GROUP)
        self.assertFalse(final_plans(GROUP, errors, self.s.schema, load_dialect_config("mysql")))
        bad = deepcopy(errors)
        bad[0].context["scope_path"] = ("elsewhere",)
        self.assertFalse(final_plans(GROUP, bad, self.s.schema, self.s.cfg))
        for code in (None, "1054", "No result returned", "3024 Timeout"):
            loop, ctx, picker, _ = self.s.run_query(GROUP, code)
            self.assertEqual(ctx.current_sql, GROUP)
            self.assertFalse(loop.audit["events"])
            self.assertFalse(picker.calls)

    def test_exact_grant_budget_and_receipt(self):
        for code in ("3593", "3595"):
            loop, ctx, picker, _ = self.s.run_query(GROUP, code, k_max=1)
            self.assertEqual(ctx.current_sql, self.plan(GROUP))
            self.assertEqual(loop.audit["attempts"], 1)
            self.assertEqual(loop.audit["accepted"], 1)
            self.assertIsNone(loop._role_grant)
            self.assertFalse(picker.calls)
        loop, ctx, _, _ = self.s.run_query(
            GROUP, "3593", output=(None, "1055 other error"), k_max=1
        )
        self.assertEqual(ctx.current_sql, GROUP)
        self.assertEqual(loop.audit["attempts"], 1)
        self.assertEqual(loop.audit["accepted"], 0)

    def test_no_slot_or_clause_drift(self):
        q = GROUP
        p = self.plan(q)

        def grant(s):
            return not check_frame(
                q,
                s,
                "mysql",
                self.s.errors(q),
                allow_restructure=False,
                certified_lift=False,
                terminal=True,
                schema=self.s.schema,
                closing=("window_input", self.s.cfg),
            )

        self.assertTrue(grant(p))
        for old, new in (
            ("WHERE t.c >= 0", ""),
            ("COUNT(*) > 1", "COUNT(*) > 2"),
            ("GROUP BY `_psf`.`_v0`", "GROUP BY `_psf`.`_v1`"),
            ("MAX(", "MIN("),
            ("LIMIT 3", "LIMIT 1"),
            ("ORDER BY hi,", "ORDER BY n,"),
        ):
            self.assertIn(old, p)
            self.assertFalse(grant(p.replace(old, new)))

    def test_independent_readback(self):
        src = parse_mysql_query(GROUP)
        outer = parse_mysql_query(self.plan(GROUP))
        self.assertTrue(_clauses_match(src, outer))
        mutations = outer.copy()
        mutations.args["group"].expressions[0].set("this", exp.to_identifier("_v1"))
        self.assertFalse(_clauses_match(src, mutations))
        altered = outer.copy()
        altered.find(exp.Subquery).this.set("where", None)
        self.assertFalse(_clauses_match(src, altered))
        early = outer.copy()
        early.find(exp.Subquery).this.set("distinct", exp.Distinct())
        self.assertFalse(_clauses_match(src, early))
        self.assertFalse(_clauses_match(src, outer.where("1 = 0")))


if __name__ == "__main__":
    unittest.main()
