"""The MySQL frame has to distinguish sample and population variance."""

import unittest
from itertools import product

from sqlglot import exp, parse_one

from postsqlfix.core.cqs import FormalSchema
from postsqlfix.core.sql_parser import parse_mysql_query
from postsqlfix.diagnostics.dialect.loader import load_dialect_config
from postsqlfix.repair.frame import _binding_match, check_frame
from postsqlfix.repair.mysql_close import final_plans
from postsqlfix.validation.mysql_rules import apply_mysql_edits
from postsqlfix.validation.validator import HierarchicalValidator


class VarianceIdentityTests(unittest.TestCase):
    names = ("VAR_SAMP", "VARIANCE", "VAR_POP", "VARIANCE_SAMP", "VARIANCE_POP")

    def setUp(self):
        self.sc = FormalSchema(
            {"t"},
            {"t": {"id", "v"}},
            {},
            [],
            {("t", "id"): "int", ("t", "v"): "int"},
            grouping_keys={"t": []},
        )
        self.cfg = load_dialect_config("mysql", profile="beaver")
        self.validator = HierarchicalValidator(self.sc, "mysql", dialect_config=self.cfg)

    def errors(self, q):
        return self.validator.validate_sql(q).errors

    def test_identity_round_trip(self):
        for a, b in product(self.names, repeat=2):
            sql = f"SELECT {a}(t.v) AS z, {b}(t.id) OVER () AS y FROM t"
            tree = parse_mysql_query(sql.lower())
            self.assertIsInstance(tree.selects[0].this, exp.AggFunc)
            self.assertEqual(tree.copy().sql("mysql"), sql)
            self.assertTrue(_binding_match(tree, parse_mysql_query(sql), {}))
            peer = parse_mysql_query(f"SELECT {b}(t.v) AS z, {a}(t.id) OVER () AS y FROM t")
            self.assertEqual(_binding_match(tree, peer, {}), a == b)

    def test_local_column_grant_cannot_change_statistic(self):
        for fn, wrong in [
            ("VAR_SAMP", "VARIANCE"),
            ("VARIANCE", "VAR_SAMP"),
            ("VAR_POP", "VARIANCE_POP"),
        ]:
            orig = f"SELECT {fn}(t.bad) AS z FROM t"
            errors = self.errors(orig)
            self.assertEqual({e.error_type for e in errors}, {"COLUMN_NOT_FOUND"})

            def denied(q):
                return check_frame(
                    orig,
                    q,
                    "mysql",
                    errors,
                    allow_restructure=False,
                    certified_lift=False,
                    terminal=True,
                    schema=self.sc,
                    mysql_config=self.cfg,
                )

            repaired = orig.replace("t.bad", "t.v")
            self.assertFalse(denied(repaired))
            self.assertTrue(denied(repaired.replace(fn + "(", wrong + "(")))

    def test_window_preserves_outer_and_sibling(self):
        for fn in ("VAR_SAMP", "VARIANCE", "VAR_POP"):
            sql = f"SELECT t.id, {fn}(SUM(t.v)) AS spread FROM t GROUP BY t.id"
            (plan,) = final_plans(sql, self.errors(sql), self.sc, self.cfg)
            self.assertIn(f"{fn}(SUM(t.v)) OVER ()", plan.sql)
            self.assertFalse(self.errors(plan.sql))
            paired = f"SELECT t.id, {fn}(t.v) OVER () AS spread, EXP(AVG(t.v)) OVER () AS z FROM t"
            (sibling,) = final_plans(paired, self.errors(paired), self.sc, self.cfg)
            self.assertIn(f"{fn}(t.v) OVER ()", sibling.sql)
            self.assertFalse(self.errors(sibling.sql))

    def test_protocol_aliases_remain_configured_repairs(self):
        q = "SELECT VARIANCE_POP(v), VARIANCE_SAMP(v) FROM t"
        self.assertEqual(parse_mysql_query(q).sql("mysql"), q)
        self.assertEqual(
            apply_mysql_edits(q, self.errors(q)), "SELECT VAR_POP(v), VAR_SAMP(v) FROM t"
        )

    def test_quoted_and_qualified_routines_remain_routines(self):
        for name in self.names:
            q = f"SELECT `{name}`(v), r.{name}(v), '{name}(v)' FROM t"
            tree = parse_mysql_query(q)
            self.assertFalse(tree.find(exp.AggFunc))
            self.assertEqual(tree.sql("mysql"), q)

    def test_mysql_adapter_is_local(self):
        # Avoid modifying parser tables in the sqlglot dependency itself.
        q = "SELECT VAR_SAMP(v),VAR_POP(v) FROM t"
        default = parse_one(q, read="mysql").sql("mysql")
        for _ in range(3):
            parse_mysql_query(q)
        self.assertEqual(parse_one(q, read="mysql").sql("mysql"), default)
        with self.assertRaises(ValueError):
            parse_mysql_query(q + "; SELECT 1")
        with self.assertRaises(ValueError):
            parse_mysql_query("SELECT VAR_SAMP(v) INTO @v FROM t")
