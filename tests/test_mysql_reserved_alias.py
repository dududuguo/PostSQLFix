"""Typed quotes, same-binding progress and an independent receipt per step."""

import unittest
from dataclasses import replace
from unittest.mock import Mock

import test_mysql_close as fixture

from postsqlfix.analysis.mysql_fields import Receipt
from postsqlfix.analysis.mysql_lookup import LookupEdge
from postsqlfix.core.sql_parser import parse_mysql_query
from postsqlfix.diagnostics.dialect.loader import load_dialect_config
from postsqlfix.repair.repair_context import RepairContext
from postsqlfix.repair.repair_orchestrator import RepairOrchestrator
from postsqlfix.validation.mysql_rules import apply_mysql_edits

KEYWORDS = ("TO", "OF", "BOTH", "MOD", "GROUPS")


class ReservedAliasTest(unittest.TestCase):
    def setUp(self):
        self.s = fixture.MySQLClosingTest()
        self.s.setUp()
        self.addCleanup(self.s.doCleanups)

    def rewrite(self, sql):
        return apply_mysql_edits(sql, self.s.errors(sql))

    def test_qualifier_and_declaration_are_atomic(self):
        for keyword in KEYWORDS:
            for n in (keyword, keyword.lower()):
                self.assertTrue(load_dialect_config("mysql").is_reserved_keyword(n))
                source = f"SELECT {n}.a, '{n}.b' AS note FROM t AS {n} WHERE {n}.b>0 ORDER BY {n}.a"
                target = f"SELECT `{n}`.a, '{n}.b' AS note FROM t AS `{n}` WHERE `{n}`.b>0 ORDER BY `{n}`.a"
                with self.subTest(alias=n):
                    self.assertEqual(self.rewrite(source), target)
                    self.assertIsNone(self.rewrite(target))
                    self.assertFalse(self.s.errors(target))
                    self.assertEqual(parse_mysql_query(target).expressions[0].table, n)

    def test_function_and_column_after_dot_remain_unchanged(self):
        for word in KEYWORDS:
            sql = f"SELECT MOD(t.a,2) AS {word} FROM t ORDER BY {word}"
            self.assertEqual(
                self.rewrite(sql), f"SELECT MOD(t.a,2) AS `{word}` FROM t ORDER BY `{word}`"
            )
            self.assertIsNone(self.rewrite(f"SELECT x.{word} FROM (SELECT 1 AS `{word}`) x"))
        self.assertIsNone(self.rewrite("SELECT MOD(t.a,2), TRIM(BOTH 'x' FROM 'xx') AS v FROM t"))
        self.assertIsNone(self.rewrite("SELECT t.a AS towards FROM t /* TO */"))

    def test_quote_then_confirm_preserves_active_binding(self):
        schema = self.s.schema
        edge = LookupEdge("t", "u_key", "u", "u_key", 3, 3, 3)
        schema.lookup_edges = (edge,)
        schema.lookup_confirmations = (
            Receipt(replace(edge, nonnull_rows=None), "amount", "u", 3, True),
        )
        old = "SELECT to.a,to.amount FROM t AS to"
        quoted = "SELECT `to`.a,`to`.amount FROM t AS `to`"
        db = Mock()

        def observed(sql):
            if sql == old:
                return None, "1064 (42000): syntax error near 'to'"
            if sql == quoted:
                return None, "1054 (42S22): Unknown column 'to.amount' in 'field list'"
            if "LEFT JOIN `u`" in sql and "FROM t AS `to`" in sql:
                return [(1, 2)], None
            raise AssertionError("No other edits authorized")

        db.execute.side_effect = observed
        ctx = RepairContext(
            "report", old, "test", schema, execution_error=observed(old)[1], max_iterations=2
        )
        client = fixture.Picker(0)
        loop = RepairOrchestrator(
            db,
            "mysql",
            dialect_config=self.s.cfg,
            llm_client=client,
            max_candidates_per_state=5,
            k_max=None,
        )
        loop.repair(ctx)
        self.assertFalse(client.calls)
        steps = loop.monitor.steps
        self.assertEqual(steps[1].sql, quoted)
        history = [set(loop.monitor._history_keys(x.error_objects)) for x in steps]
        self.assertEqual([len(x) for x in history], [2, 1, 0])
        self.assertTrue(history[1] < history[0])
        self.assertEqual(
            [(e["state"], e["attempt"], e["accepted"]) for e in loop.audit["events"]],
            [(0, 1, True), (1, 1, True)],
        )
        self.assertEqual(loop.audit["events"][1]["proposal"], "confirmed_lookup")


if __name__ == "__main__":
    unittest.main()
