import unittest

from postsqlfix.analysis.mysql_lookup import JoinKeyPlan, LookupEdge, lookup_plans, render_plan
from postsqlfix.core.cqs import FormalSchema
from postsqlfix.repair.frame import check_frame
from postsqlfix.validation.validator import HierarchicalValidator


class JoinEndpointTests(unittest.TestCase):
    def setUp(self):
        cols = {"sales": {"item_key", "cost"}, "items": {"dim_item_key", "name"}}
        edge = LookupEdge("sales", "item_key", "items", "dim_item_key", 7, 9)
        self.schema = FormalSchema(set(cols), cols, {}, [], {}, lookup_edges=(edge,))
        self.validator = HierarchicalValidator(self.schema, "mysql")
        self.prefix = "SELECT s.cost FROM sales s LEFT JOIN items i ON "

    def plans(self, sql):
        return lookup_plans(self.validator.validate_sql(sql).errors)

    def test_anchored_repair(self):
        for bad, key in (
            ("s.item_key=i.bad", "dim_item_key"),
            ("i.bad=s.item_key", "dim_item_key"),
            ("s.bad=i.dim_item_key", "item_key"),
            ("i.dim_item_key=s.bad", "item_key"),
        ):
            sql = self.prefix + "(" + bad + ") AND s.cost > 5 WHERE i.name='bad'"
            (plan,) = self.plans(sql)
            self.assertIsInstance(plan, JoinKeyPlan)
            fixed = render_plan(sql, plan)
            self.assertEqual(fixed, sql.replace(".bad", ".`" + key + "`"))
            self.assertFalse(self.validator.validate_sql(fixed).errors)
            errors = self.validator.validate_sql(sql).errors
            for candidate in (fixed, fixed.replace("LEFT", "INNER"), fixed.replace("> 5", "> 4")):
                rejected = check_frame(
                    sql, candidate, "mysql", errors, allow_restructure=True, certified_lift=False
                )
                self.assertEqual(bool(rejected), candidate != fixed)

    def test_no_unanchored_edits(self):
        for on in (
            "s.item_key=i.dim_item_key",
            "s.bad=i.bad",
            "s.cost=i.bad",
            "s.bad=s.item_key",
            "s.item_key<>i.bad",
            "s.item_key=i.bad OR s.cost=1",
            "s.item_key=i.bad WHERE i.bad=1",
            "s.item_key=COALESCE(i.bad,0)",
        ):
            self.assertFalse(self.plans(self.prefix + on), on)
        self.schema.lookup_edges = ()
        self.assertFalse(self.plans(self.prefix + "s.item_key=i.bad"))

    def test_only_one_query_block(self):
        sql = " UNION ALL ".join([self.prefix + "s.item_key=i.bad"] * 2)
        plans = self.plans(sql)
        self.assertEqual(len(plans), 2)
        for plan in plans:
            fixed = render_plan(sql, plan)
            self.assertEqual(fixed.count("i.bad"), 1)
            self.assertEqual(fixed.count("i.`dim_item_key`"), 1)

    def test_repeated_key_requires_consistent_evidence(self):
        sql = (
            "SELECT i.item_key FROM sales s JOIN items i ON s.item_key=i.item_key "
            "JOIN sales x ON x.item_key=i.item_key GROUP BY i.item_key"
        )
        (plan,) = self.plans(sql)
        fixed = render_plan(sql, plan)
        self.assertEqual(fixed.count("i.`dim_item_key`"), 4)
        self.assertFalse(
            check_frame(
                sql,
                fixed,
                "mysql",
                self.validator.validate_sql(sql).errors,
                allow_restructure=False,
                certified_lift=False,
            )
        )
        self.assertFalse(self.plans(sql.replace("x.item_key", "x.cost")))

    def test_scoped_prompt_keeps_alias_shadowing_and_omits_unrelated_columns(self):
        from postsqlfix.repair.mysql_hints import binding_hints

        sql = (
            "SELECT x.item_code FROM sales x WHERE EXISTS "
            "(SELECT x.name FROM items x WHERE x.dim_item_key > 1)"
        )
        hints = binding_hints(sql, self.validator.validate_sql(sql).errors, self.schema)
        self.assertIn("x=sales", hints)
        self.assertIn("x.item_key", hints)
        self.assertNotIn("x=items", hints)
        self.assertNotIn("x.cost", hints)
