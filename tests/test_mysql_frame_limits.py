"""Which edits the MySQL gate admits for each kind of diagnosis.

Every row uses the validator's own diagnostics and the full gate. Accepted edits
are the documented operators; each rejected edit adds one change to such an edit
or replaces it by a neighbour that the diagnosis does not cover.
"""

import io
import unittest
from contextlib import redirect_stdout
from dataclasses import replace
from unittest.mock import Mock

from postsqlfix.core.cqs import FormalSchema
from postsqlfix.core.sql_parser import SQLParser
from postsqlfix.diagnostics.dialect.loader import load_dialect_config
from postsqlfix.repair.frame import check_frame
from postsqlfix.repair.mysql_group_feedback import GroupRetry, rebuild
from postsqlfix.repair.mysql_set_order import seal
from postsqlfix.repair.repair_context import RepairContext
from postsqlfix.repair.repair_orchestrator import RepairOrchestrator
from postsqlfix.validation.validator import HierarchicalValidator


class Gate(unittest.TestCase):
    def setUp(self):
        cols = {"t": {"a", "b", "c", "u_key"}, "u": {"amount", "u_key"}}
        self.schema = FormalSchema(
            set(cols),
            cols,
            {},
            [],
            {(t, c): "int" for t in cols for c in cols[t]},
            grouping_keys={k: () for k in cols},
        )
        with redirect_stdout(io.StringIO()):
            self.cfg = load_dialect_config("mysql", profile="beaver")

    def errors(self, sql):
        with redirect_stdout(io.StringIO()):
            validator = HierarchicalValidator(self.schema, "mysql", dialect_config=self.cfg)
            loop = RepairOrchestrator(None, "mysql", dialect_config=self.cfg, llm_client=object())
            return loop._validate_sql(sql, SQLParser("mysql"), validator)["errors"]

    def gate(self, kind, query, good, bad, *, restructure=False):
        errors = self.errors(query)
        self.assertIn(kind, {e.error_type for e in errors})
        for expected, edits in ((True, good), (False, bad)):
            for old, new in edits:
                self.assertIn(old, query)
                candidate = query.replace(old, new, 1)
                with self.subTest(candidate=candidate):
                    reasons = check_frame(
                        query,
                        candidate,
                        "mysql",
                        errors,
                        allow_restructure=restructure,
                        certified_lift=False,
                        schema=self.schema,
                        mysql_config=self.cfg,
                    )
                    self.assertEqual(not reasons, expected, reasons)


class Clauses(Gate):
    def test_grouping_key(self):
        self.gate(
            "GROUP_BY_INCONSISTENCY",
            "SELECT t.a, t.b, SUM(t.c) AS s FROM t WHERE t.c > 0 GROUP BY t.a",
            [
                ("BY t.a", "BY t.a, t.b"),
                ("BY t.a", "BY t.b, t.a"),
            ],
            [
                ("BY t.a", "BY t.b"),
                ("BY t.a", "BY t.a, t.c"),
                ("BY t.a", "BY t.a, t.b, t.b"),
                ("BY t.a", "BY t.a, t.b + 1"),
                ("BY t.a", "BY t.a, 2"),
                ("BY t.a", "BY t.a, db.t.b"),
                ("BY t.a", "BY t.a, t.b WITH ROLLUP"),
                ("BY t.a", "BY t.a, t.a, t.b"),
                (" GROUP BY t.a", ""),
                ("t.c > 0 GROUP BY t.a", "t.c > 1 GROUP BY t.a, t.b"),
                ("t.a, t.b, SUM(t.c)", "t.a, SUM(t.c)"),
                ("SUM(t.c)", "SUM(t.b)"),
            ],
        )
        # A key of a grouping with subtotals decides which rows exist.
        self.gate(
            "GROUP_BY_INCONSISTENCY",
            "SELECT t.a, t.b, SUM(t.c) AS s FROM t GROUP BY t.a WITH ROLLUP",
            [],
            [("BY t.a", "BY t.a, t.b"), (" WITH ROLLUP", ", t.b")],
        )

    def test_grouping_key_with_a_wrong_column(self):
        self.gate(
            "GROUP_BY_INCONSISTENCY",
            "SELECT t.a, t.b, SUM(t.cc) AS s FROM t WHERE t.a > 0 GROUP BY t.a",
            [
                (
                    "t.cc) AS s FROM t WHERE t.a > 0 GROUP BY t.a",
                    "t.c) AS s FROM t WHERE t.a > 0 GROUP BY t.a, t.b",
                ),
            ],
            [
                (
                    "t.cc) AS s FROM t WHERE t.a > 0 GROUP BY t.a",
                    "t.c) AS s FROM t WHERE t.b > 0 GROUP BY t.a, t.b",
                ),
                (
                    "t.cc) AS s FROM t WHERE t.a > 0 GROUP BY t.a",
                    "t.c + 1) AS s FROM t WHERE t.a > 0 GROUP BY t.a, t.b",
                ),
            ],
        )

    def test_nested_aggregate_becomes_a_window(self):
        query = "SELECT t.a, AVG(SUM(t.c)) AS x FROM t WHERE t.b > 0 GROUP BY t.a"
        self.gate(
            "NESTED_AGGREGATE_FUNCTION",
            query,
            [
                ("AVG(SUM(t.c))", "AVG(SUM(t.c)) OVER ()"),
                ("AVG(SUM(t.c))", "AVG(SUM(t.c)) OVER (PARTITION BY t.a)"),
            ],
            [
                ("AVG(SUM(t.c))", "AVG(SUM(t.c)) OVER (PARTITION BY t.b)"),
                ("AVG(SUM(t.c))", "AVG(SUM(t.c)) OVER (ORDER BY t.a)"),
                ("AVG(SUM(t.c))", "SUM(AVG(t.c)) OVER ()"),
                ("AVG(SUM(t.c))", "AVG(SUM(t.b)) OVER ()"),
                ("AVG(SUM(t.c))", "AVG(t.c)"),
                ("AVG(SUM(t.c)) AS x FROM t WHERE t.b > 0", "AVG(SUM(t.c)) OVER () AS x FROM t"),
            ],
        )
        self.gate(
            "NESTED_AGGREGATE_FUNCTION",
            "SELECT AVG(SUM(t.c)) AS x FROM t",
            [("AVG(SUM(t.c))", "AVG(SUM(t.c)) OVER ()")],
            [("AVG(SUM(t.c))", "AVG(SUM(t.c)) OVER (PARTITION BY t.a)")],
        )
        for group in ("GROUP BY 1", "GROUP BY t.a WITH ROLLUP", "GROUP BY t.a + 1"):
            self.gate(
                "NESTED_AGGREGATE_FUNCTION",
                f"SELECT t.a, AVG(SUM(t.c)) AS x FROM t {group}",
                [],
                [("AVG(SUM(t.c))", "AVG(SUM(t.c)) OVER ()")],
            )


class Interfaces(Gate):
    def test_cte_header(self):
        self.gate(
            "CTE_COLUMN_ALIAS_MISMATCH",
            "WITH q (a, b) AS (SELECT t.a FROM t) SELECT q.a FROM q",
            [
                ("(a, b)", "(a)"),
            ],
            [
                ("(a, b)", "(b)"),
                ("(a, b)", ""),
                ("(a, b)", "(a, b, c)"),
                ("SELECT t.a", "SELECT t.b"),
                ("(a, b) AS (SELECT t.a FROM t)", "(a) AS (SELECT t.a FROM t WHERE t.b > 0)"),
                (
                    "(a, b) AS (SELECT t.a FROM t) SELECT q.a FROM q",
                    "(a) AS (SELECT t.a FROM t) SELECT q.a FROM q LIMIT 1",
                ),
            ],
        )
        self.gate(
            "CTE_COLUMN_ALIAS_MISMATCH",
            "WITH q (a) AS (SELECT t.a, t.b FROM t) SELECT q.a FROM q",
            [
                ("(a)", "(a, b)"),
                ("(a)", "(a, other)"),
            ],
            [("(a)", "(b, a)"), ("(a)", "(a, a)"), ("(a)", "(a, A)"), ("(a)", "(a, b, c)")],
        )

    def test_set_padding(self):
        self.gate(
            "SET_ARITY_MISMATCH",
            "SELECT t.a, t.b FROM t UNION ALL SELECT u.u_key FROM u",
            [
                ("u.u_key", "u.u_key, NULL"),
            ],
            [
                ("u.u_key", "NULL, u.u_key"),
                ("u.u_key", "u.u_key, 0"),
                ("u.u_key", "u.u_key, u.amount"),
                ("u.u_key", "u.u_key, NULL, NULL"),
                ("t.a, t.b", "t.a"),
                ("u.u_key", "u.amount, NULL"),
                ("UNION ALL SELECT u.u_key", "UNION SELECT u.u_key, NULL"),
                ("UNION ALL SELECT u.u_key FROM u", ""),
            ],
        )
        self.gate(
            "SET_ARITY_MISMATCH",
            "SELECT t.a, NULL FROM t UNION ALL SELECT u.u_key FROM u",
            [("t.a, NULL", "t.a"), ("u.u_key", "u.u_key, NULL")],
            [("t.a, NULL", "NULL")],
        )
        self.gate(
            "SET_ARITY_MISMATCH",
            "WITH q (x, y) AS (SELECT t.a, t.b FROM t UNION SELECT u.u_key FROM u) SELECT q.x FROM q",
            [("u.u_key", "u.u_key, NULL")],
            [
                ("t.a, t.b", "t.a"),
                ("u.u_key FROM u) SELECT q.x", "u.u_key, NULL FROM u) SELECT q.y"),
            ],
        )

    def test_global_order_reads_the_same_positions(self):
        query = "SELECT t.aa, t.bb FROM t UNION ALL SELECT u.u_key, u.amount FROM u ORDER BY aa, bb DESC"
        self.gate(
            "COLUMN_NOT_FOUND",
            query,
            [
                ("t.aa, t.bb", "t.a AS aa, t.b AS bb"),
                ("t.aa, t.bb", "t.a AS `aa`, t.b AS `bb`"),
            ],
            [
                ("t.aa, t.bb", "t.a, t.b"),
                ("t.aa, t.bb", "t.a AS bb, t.b AS aa"),
                ("t.aa, t.bb", "t.a AS aa, t.b"),
                ("t.aa, t.bb", "t.a + 1 AS aa, t.b AS bb"),
                ("t.aa, t.bb", "t.a AS aa, t.b AS cc"),
            ],
        )
        errors = self.errors(query)
        for same in (
            "",
            "SELECT",
            "SELECT t.a FROM t",
            query.replace("t.aa, t.bb", "t.a, t.b") + " LIMIT",
            query.replace("t.aa, t.bb", "t.a, t.b").replace("DESC", "ASC"),
            query.replace("t.aa, t.bb", "t.*"),
        ):
            self.assertEqual(seal(query, same, errors), same)
        for unordered in (query.split(" ORDER")[0], query.replace("aa, bb DESC", "1")):
            plain = unordered.replace("t.aa, t.bb", "t.a, t.b")
            self.assertEqual(seal(unordered, plain, self.errors(unordered)), plain)


class Sources(Gate):
    def test_duplicate_alias(self):
        query = "SELECT x.a, x.amount FROM t x JOIN u x ON x.u_key = x.u_key WHERE x.b > 0"
        fixed = "SELECT x.a, y.amount FROM t x JOIN u y ON x.u_key = y.u_key WHERE x.b > 0"
        self.gate(
            "DUPLICATE_ALIAS",
            query,
            [(query, fixed), (query, fixed.replace("u y", "u AS y"))],
            [
                (query, fixed.replace("t x", "t z").replace("x.", "z.")),
                (query, fixed.replace("u y", "u").replace("y.", "u.")),
                (query, fixed.replace("JOIN u y", "JOIN t y")),
                (query, fixed.replace("y.amount", "y.u_key")),
                (query, fixed.replace("> 0", "> 1")),
                (query, fixed.replace("y.amount", "w.amount")),
                (query, fixed.replace("JOIN", "LEFT JOIN")),
            ],
        )
        # The new name must not be captured by an inner block.
        inner = (
            "SELECT x.a FROM t x JOIN u x ON x.u_key = x.u_key "
            "WHERE EXISTS (SELECT 1 FROM t y WHERE y.b = x.amount)"
        )
        self.gate(
            "DUPLICATE_ALIAS",
            inner,
            [
                (
                    inner,
                    "SELECT x.a FROM t x JOIN u z ON x.u_key = z.u_key "
                    "WHERE EXISTS (SELECT 1 FROM t y WHERE y.b = z.amount)",
                ),
            ],
            [
                (
                    inner,
                    "SELECT x.a FROM t x JOIN u y ON x.u_key = y.u_key "
                    "WHERE EXISTS (SELECT 1 FROM t y WHERE y.b = y.amount)",
                ),
            ],
        )

    def test_missing_table(self):
        query = "SELECT tt.a FROM tt WHERE tt.b > (SELECT AVG(tt.b) FROM tt)"
        self.gate(
            "TABLE_NOT_FOUND",
            query,
            [
                (query, query.replace("tt", "t")),
                (query, query.replace("FROM tt", "FROM t AS tt")),
            ],
            [
                (query, query.replace("FROM tt", "FROM t")),
                (query, query.replace("tt", "zz")),
                (query, query.replace("FROM tt", "FROM db.t AS tt")),
                ("SELECT tt.a FROM tt", "SELECT t.a FROM t"),
                (query, query.replace("tt", "t").replace("AVG", "MAX")),
                (query, query.replace("tt", "t").replace("t.a", "t.b")),
                (query, "SELECT x.a FROM t x WHERE x.b > (SELECT AVG(x.b) FROM t x)"),
            ],
            restructure=True,
        )
        # A qualifier may not move to another declaration.
        nested = "SELECT tt.a FROM tt WHERE EXISTS (SELECT 1 FROM t WHERE t.a = tt.b)"
        self.gate(
            "TABLE_NOT_FOUND",
            nested,
            [(nested, nested.replace("FROM tt", "FROM t AS tt"))],
            [(nested, nested.replace("tt", "t"))],
            restructure=True,
        )

    def test_ambiguous_column(self):
        self.gate(
            "COLUMN_AMBIGUOUS",
            "SELECT u_key FROM t JOIN u ON t.u_key = u.u_key",
            [
                ("SELECT u_key", "SELECT t.u_key"),
                ("SELECT u_key", "SELECT u.u_key"),
            ],
            [
                ("SELECT u_key", "SELECT t.a"),
                ("SELECT u_key", "SELECT db.t.u_key"),
                ("SELECT u_key", "SELECT t.*"),
                ("SELECT u_key", "SELECT zz.u_key"),
                ("SELECT u_key", "SELECT t.u_key + 0"),
                ("SELECT u_key FROM t JOIN", "SELECT t.u_key FROM t LEFT JOIN"),
            ],
        )

    def test_one_punctuation_mark(self):
        for query, good, bad in (
            (
                "SELECT t.a FROM t WHERE (t.b > 1",
                [
                    "SELECT t.a FROM t WHERE (t.b > 1)",
                    "SELECT t.a FROM t WHERE t.b > 1",
                    "SELECT t.a FROM t WHERE (t.b > 1);",
                ],
                [
                    "SELECT t.a FROM t WHERE (t.c > 1)",
                    "SELECT t.a FROM t",
                    "SELECT t.a FROM t WHERE ((t.b > 1))",
                    "SELECT t.a FROM t WHERE (t.b > 1) LIMIT 1",
                    "SELECT t.a FROM t WHERE (t.b > 1",
                ],
            ),
            (
                "SELECT t.a t.b FROM t",
                ["SELECT t.a, t.b FROM t"],
                [
                    "SELECT t.a, t.c FROM t",
                    "SELECT t.a FROM t",
                    "SELECT t.b, t.a FROM t",
                    "SELECT t.a, t.b FROM t, u",
                ],
            ),
        ):
            errors = self.errors(query)
            for expected, candidates in ((True, good), (False, bad)):
                for candidate in candidates:
                    with self.subTest(candidate=candidate):
                        self.assertEqual(
                            not check_frame(
                                query,
                                candidate,
                                "mysql",
                                errors,
                                allow_restructure=False,
                                certified_lift=False,
                                schema=self.schema,
                            ),
                            expected,
                        )

    def test_engine_error_without_a_diagnosis_authorizes_no_draft(self):
        """SQLGlot accepts the trailing comma, so only the engine reports it."""
        query = "SELECT t.a, FROM t"
        failure = (
            "Error executing SQL: 1064 (42000): You have an error in your SQL syntax near 'FROM t'"
        )
        self.assertFalse(self.errors(query))
        for draft in ("SELECT t.a FROM t", "SELECT t.b FROM t", "SELECT 1 FROM t"):
            db, model = Mock(), Mock(spec=["fix_sql"])
            db.execute.side_effect = lambda sql: (None, failure) if sql == query else ([(1,)], None)
            model.fix_sql.return_value = draft
            context = RepairContext("question", query, "test", self.schema, execution_error=failure)
            with redirect_stdout(io.StringIO()):
                loop = RepairOrchestrator(db, "mysql", llm_client=model, dialect_config=self.cfg)
                loop.repair(context)
            self.assertEqual((context.current_sql, loop.audit["accepted"]), (query, 0), draft)


class GroupFeedback(Gate):
    """The engine message selects one read of the proposal. It never supplies SQL."""

    @staticmethod
    def message(code, slot, column):
        tail = (
            "contains nonaggregated column '%s'; this is incompatible with sql_mode=only_full_group_by"
            % column
        )
        if code == 1140:
            return f"1140 (42000): In aggregated query without GROUP BY, expression #{slot} of SELECT list {tail}"
        return (
            f"1055 (42000): Expression #{slot} of SELECT list is not in GROUP BY clause and {tail}"
        )

    def limits(self, base, message, expected, good=(), bad=()):
        def plan(sql, *messages):
            return rebuild(GroupRetry(sql, messages or (message,)), self.schema, self.cfg)

        self.assertEqual(" ".join(plan(base).split()), expected)
        for wanted, edits in ((True, good), (False, bad)):
            for old, new in edits:
                self.assertIn(old, base)
                with self.subTest(sql=base.replace(old, new)):
                    self.assertEqual(bool(plan(base.replace(old, new))), wanted)
        return plan

    def test_existing_group(self):
        base = "SELECT t.a, t.b, SUM(t.c) AS s FROM t GROUP BY t.a"
        plan = self.limits(
            base,
            self.message(1055, 2, "db.t.b"),
            base + ", t.b",
            good=[
                ("SELECT t.a", "SELECT t.a AS k"),
                ("FROM t", "FROM t WHERE t.c > 0"),
            ],
            bad=[
                ("GROUP BY t.a", "GROUP BY 1"),
                ("GROUP BY t.a", "GROUP BY t.a WITH ROLLUP"),
                (" GROUP BY t.a", ""),
                ("GROUP BY t.a", "GROUP BY t.b"),
                ("t.b,", "b,"),
                ("t.b,", "t.b + 1,"),
                ("SELECT t.a", "SELECT DISTINCT t.a"),
                ("t.a, t.b", "t.b, t.a"),
                ("t.a, t.b", "t.*, t.b"),
                ("FROM t", "FROM t WHERE t.c > ?"),
                ("SELECT t.a", "SELECT /* c */ t.a"),
                ("t.b,", "db.t.b,"),
                ("FROM t", "FROM"),
            ],
        )
        for wrong in (
            self.message(1055, 9, "db.t.b"),
            self.message(1055, 2, "db.t.c"),
            self.message(1055, 2, "db.x.b"),
            self.message(1140, 2, "db.t.b"),
            "2013 (HY000): Lost connection",
            None,
        ):
            self.assertIsNone(plan(base, wrong), wrong)
        self.assertIsNone(rebuild(GroupRetry(base, ()), self.schema, self.cfg))
        self.assertIsNone(
            rebuild(GroupRetry(base, (self.message(1055, 2, "db.t.b"),)), None, self.cfg)
        )
        with redirect_stdout(io.StringIO()):
            default = load_dialect_config("mysql")
        self.assertIsNone(
            rebuild(GroupRetry(base, (self.message(1055, 2, "db.t.b"),)), self.schema, default)
        )
        three = "SELECT t.a, t.b, t.c, COUNT(*) AS n FROM t GROUP BY t.a"
        both = plan(three, self.message(1055, 2, "db.t.b"), self.message(1055, 3, "db.t.c"))
        self.assertEqual(" ".join(both.split()), three + ", t.b, t.c")

    def test_union_arm(self):
        base = "SELECT t.a, SUM(t.c) AS s FROM t UNION ALL SELECT u.u_key, u.amount FROM u"
        self.limits(
            base,
            self.message(1140, 1, "db.t.a"),
            base.replace("FROM t UNION", "FROM t GROUP BY t.a UNION"),
            good=[
                ("FROM u", "FROM u ORDER BY a"),
                ("FROM u", "FROM u LIMIT 3"),
                ("FROM t UNION", "FROM t, t x UNION"),
            ],
            bad=[
                ("UNION ALL", "UNION"),
                ("SUM(t.c)", "t.c"),
                ("FROM t", "FROM t HAVING SUM(t.c) > 1"),
                ("SUM(t.c)", "SUM(t.c) OVER ()"),
                ("SUM(t.c) AS s", "SUM(t.c) + t.b AS s"),
                ("FROM u", "FROM u UNION ALL SELECT 1, 2"),
            ],
        )
        right = "SELECT u.u_key, u.amount FROM u UNION ALL SELECT t.a, SUM(t.c) AS s FROM t"
        self.limits(right, self.message(1140, 1, "db.t.a"), right + " GROUP BY t.a")
        self.limits(
            right + " ORDER BY u_key",
            self.message(1140, 1, "db.t.a"),
            right + " GROUP BY t.a ORDER BY u_key",
        )
        alone = "SELECT t.a, SUM(t.c) AS s FROM t"
        self.assertIsNone(
            rebuild(GroupRetry(alone, (self.message(1140, 1, "db.t.a"),)), self.schema, self.cfg)
        )

    def test_folded_alias(self):
        base = "SELECT T.a, T.b, SUM(T.c) AS s FROM t T GROUP BY T.a"
        message = (self.message(1055, 2, "db.t.b"),)
        self.assertIsNone(rebuild(GroupRetry(base, message), self.schema, self.cfg))
        self.schema = replace(self.schema, lower_case_table_names=1)
        self.assertTrue(rebuild(GroupRetry(base, message), self.schema, self.cfg))


if __name__ == "__main__":
    unittest.main()
