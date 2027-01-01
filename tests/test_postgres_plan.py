import unittest

from postsqlfix import FormalSchema
from postsqlfix.core.sql_parser import SQLParser
from postsqlfix.repair.frame import check_frame
from postsqlfix.repair.postgres_plan import reconstruct
from postsqlfix.repair.repair_orchestrator import RepairOrchestrator
from postsqlfix.validation.validator import HierarchicalValidator


def catalog(*keys):
    edges = [(("u", key), ("t", "id")) for key in keys]
    return FormalSchema(
        {"t", "u"},
        {"t": {"id", "k"}, "u": {"a", "b", "k"}},
        {"t": {"id"}},
        edges,
        {},
        single_column_fks=edges,
    )


class PostgresPlan(unittest.TestCase):
    def plan(self, sql, schema):
        errors = RepairOrchestrator._validate_sql(
            None, sql, SQLParser("postgres"), HierarchicalValidator(schema, "postgres")
        )["errors"]
        fixed = reconstruct(sql, errors, schema)

        def denied(candidate):
            return check_frame(
                sql,
                candidate,
                "postgres",
                errors,
                allow_restructure=False,
                certified_lift=False,
                schema=schema,
                terminal=True,
            )

        if fixed:
            self.assertFalse(denied(fixed))
        return fixed, denied

    def test_delimiters_are_not_literal_edits(self):
        sql = "SELECT `k` FROM t WHERE 'a`b`'='a`b`'"
        fixed, denied = self.plan(sql, catalog())
        self.assertEqual(fixed, sql.replace("`k`", '"k"'))
        self.assertTrue(denied(fixed.replace("a`b`", "other")))
        for bad in (
            "SELECT `k FROM t",
            "SELECT `k` FROM t; SELECT 2",
            "SELECT k FROM t WHERE k='",
            "SELECT `k` FROM t -- `x`",
        ):
            self.assertIsNone(self.plan(bad, catalog())[0])

    def test_cast_preserves_inner_filter(self):
        sql = "SELECT ROUND(CAST((SELECT k FROM t WHERE id=1) AS FLOAT),2)"
        fixed, denied = self.plan(sql, catalog())
        self.assertIsNotNone(fixed)
        self.assertTrue(denied(fixed.replace("= 1", "= 2")))

    def test_pin_existing_endpoint_and_role(self):
        sql = "SELECT u.bad FROM u JOIN t ON u.bad=t.id WHERE t.k=2"
        fixed, denied = self.plan(sql, catalog("a"))
        self.assertEqual(fixed.count('u."a"'), 2)
        self.assertTrue(denied(fixed.replace("t.id", "t.k")))
        self.assertTrue(denied(fixed.replace("= 2", "= 3")))
        self.assertIsNone(self.plan(sql, catalog("a", "b"))[0])
        self.assertIsNone(self.plan(sql.replace("t.id", "t.k"), catalog("a"))[0])
        self.assertIsNone(self.plan(sql, catalog())[0])
        self.assertIsNone(self.plan(sql.replace("u.bad=t.id", "u.bad=t.id+1"), catalog("a"))[0])
        chain = "SELECT u.k FROM u JOIN t ON u.bad=t.id JOIN u v ON v.bad=u.k"
        self.assertIsNone(self.plan(chain, catalog("a"))[0])
