import unittest
from copy import deepcopy

import test_mysql_close as fixture

from postsqlfix.diagnostics.dialect.loader import load_dialect_config
from postsqlfix.repair.frame import check_frame
from postsqlfix.repair.mysql_close import final_plans
from postsqlfix.validation.validator import HierarchicalValidator

BAD = "ROWS BETWEEN CURRENT ROW AND 2 PRECEDING"
RANK = f"SELECT t.a, DENSE_RANK() OVER (PARTITION BY t.c ORDER BY t.b {BAD}) AS pos FROM t"
FILTER = (
    "SELECT t.a,t.b FROM t WHERE t.b>0 QUALIFY ROW_NUMBER() OVER "
    "(PARTITION BY t.a ORDER BY t.b DESC) = 1 ORDER BY t.a LIMIT 3"
)


class AnalyticClauseTest(unittest.TestCase):
    def setUp(self):
        self.s = fixture.MySQLClosingTest()
        self.s.setUp()
        self.addCleanup(self.s.doCleanups)

    def test_ranking_not_moving_aggregate(self):
        for name in ("RANK", "DENSE_RANK", "ROW_NUMBER"):
            for bad in (BAD, "ROWS BETWEEN 1 FOLLOWING AND CURRENT ROW"):
                source = RANK.replace("DENSE_RANK", name).replace(BAD, bad)
                self.assertEqual(
                    [e.error_type for e in self.s.errors(source)], ["MYSQL_RANK_FRAME"]
                )
                (plan,) = self.s.plans(source)
                self.assertEqual(plan.rule, "rank_frame")
                self.assertEqual(plan.sql, source.replace(bad, ""))
                self.assertFalse(self.s.errors(plan.sql))
        for name in ("AVG(t.c)", "SUM(t.b)", "FIRST_VALUE(t.b)", "LAG(t.b)"):
            source = RANK.replace("DENSE_RANK()", name)
            self.assertNotIn("MYSQL_RANK_FRAME", [e.error_type for e in self.s.errors(source)])
            self.assertFalse(self.s.plans(source))
        self.assertFalse(
            self.s.plans(RANK.replace(BAD, "ROWS BETWEEN 2 PRECEDING AND CURRENT ROW"))
        )

    def test_same_window_siblings_and_untouched_text(self):
        source = RANK.replace(
            "t.a,",
            f"t.a, '{BAD}' AS note, SUM(t.c) OVER (ORDER BY t.b "
            "ROWS BETWEEN 2 PRECEDING AND CURRENT ROW) AS v,",
        )
        (plan,) = self.s.plans(source)
        self.assertIn("'" + BAD + "'", plan.sql)
        self.assertEqual(plan.sql, source.replace(BAD + ") AS pos", ") AS pos"))
        self.assertFalse(
            self.s.plans(
                source.replace("2 PRECEDING AND CURRENT ROW", "CURRENT ROW AND 1 PRECEDING")
            )
        )
        self.assertFalse(self.s.plans(RANK.replace(" AS pos", "")))
        self.assertFalse(self.s.plans(RANK + " /* unknown */"))

    def test_qualify_after_window_before_order_and_limit(self):
        (plan,) = self.s.plans(FILTER)
        self.assertEqual(plan.rule, "qualify_filter")
        self.assertEqual(plan.sql.count("ROW_NUMBER()"), 1)
        self.assertTrue(
            plan.sql.index("WHERE t.b")
            < plan.sql.index("WHERE `_psf`")
            < plan.sql.rindex("ORDER BY")
        )
        self.assertTrue(plan.sql.endswith("LIMIT 3"))
        self.assertFalse(self.s.errors(plan.sql))
        source = FILTER.replace(
            "SELECT t.a,",
            "SELECT ROW_NUMBER() OVER (PARTITION BY t.a ORDER BY t.b DESC) AS rn,t.a,",
        )
        (repeated,) = self.s.plans(source)
        self.assertEqual(repeated.sql.count("ROW_NUMBER()"), 1)

    def test_qualify_inside_noncorrelated_source(self):
        for q in (f"WITH g AS ({FILTER}) SELECT g.a FROM g", f"SELECT g.a FROM ({FILTER}) g"):
            (p,) = self.s.plans(q)
            self.assertFalse(self.s.errors(p.sql))
            self.assertEqual(p.sql.count("LIMIT 3"), 1)
            self.assertNotIn("QUALIFY", p.sql)

    def test_unsupported_qualify_fails_closed(self):
        for q in (
            FILTER.replace("SELECT t.a", "SELECT DISTINCT t.a"),
            FILTER.replace("SELECT t.a,t.b", "SELECT *"),
            FILTER.replace("t.a,t.b", "t.a AS z,t.b AS z"),
            FILTER.replace("= 1", "= t.a"),
            FILTER.replace("= 1", "= 1 OR t.a=5"),
            FILTER.replace(
                "ORDER BY t.b DESC", "ORDER BY t.b DESC ROWS BETWEEN CURRENT ROW AND 2 PRECEDING"
            ),
            FILTER.replace("ORDER BY t.b DESC", "ORDER BY RAND()"),
            FILTER.replace("= 1", "= ?"),
            FILTER.replace("QUALIFY", "GROUP BY t.b QUALIFY"),
            FILTER + " /* note */",
            "SELECT u.amount FROM u WHERE EXISTS (" + FILTER.replace("t.b>0", "t.b>u.amount") + ")",
        ):
            with self.subTest(sql=q):
                self.assertFalse(self.s.plans(q))

    def test_opt_in_and_live_failure_only(self):
        plain = load_dialect_config("mysql")
        check = HierarchicalValidator(self.s.schema, "mysql", dialect_config=plain)
        for q, code in ((RANK, "3586"), (FILTER, "1064")):
            self.assertFalse(final_plans(q, check.validate_sql(q).errors, self.s.schema, plain))
            for err in ("1054", "3024 timeout", "No result returned", None):
                loop, ctx, picker, _ = self.s.run_query(q, err)
                self.assertEqual(ctx.current_sql, q)
                self.assertFalse(loop.audit["events"])
                self.assertFalse(picker.calls)
            loop, ctx, picker, _ = self.s.run_query(q, code)
            self.assertEqual(ctx.current_sql, self.s.plans(q)[0].sql)
            self.assertEqual(loop.audit["attempts"], 1)
            self.assertEqual(loop.audit["accepted"], 1)
            self.assertIsNone(loop._role_grant)
            self.assertFalse(picker.calls)

    def test_stale_slots_and_mutated_text(self):
        for sql in (RANK, FILTER):
            (p,) = self.s.plans(sql)
            errors = self.s.errors(sql)
            bad = deepcopy(errors)
            bad[0].context["scope_path"] = ("wrong",)
            self.assertFalse(final_plans(sql, bad, self.s.schema, self.s.cfg))

            def violations(out):
                return check_frame(
                    sql,
                    out,
                    "mysql",
                    errors,
                    allow_restructure=False,
                    certified_lift=False,
                    terminal=True,
                    schema=self.s.schema,
                    closing=(p.rule, self.s.cfg),
                )

            self.assertFalse(violations(p.sql))
            self.assertTrue(violations(p.sql.replace("PARTITION BY", "ORDER BY")))
            self.assertTrue(violations(p.sql + " LIMIT 9"))


if __name__ == "__main__":
    unittest.main()
