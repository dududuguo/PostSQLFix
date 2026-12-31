"""Decision tables for the static rules: which faults a statement has, and where they stop.

MySQL expectations follow the 8.0 manual (ONLY_FULL_GROUP_BY handling, window
function concepts, HAVING and ORDER BY name resolution). No engine is used.
"""

import io
import unittest
from contextlib import redirect_stdout

from postsqlfix.core.cqs import FormalSchema
from postsqlfix.core.sql_parser import SQLParser
from postsqlfix.diagnostics.dialect.loader import load_dialect_config
from postsqlfix.repair.repair_orchestrator import RepairOrchestrator
from postsqlfix.validation.validator import HierarchicalValidator


class Table(unittest.TestCase):
    dialect, profile = "mysql", "beaver"

    def setUp(self):
        cols = {"t": {"a", "b", "c", "u_key"}, "u": {"amount", "u_key"}, "v": {"note", "v_id"}}
        self.schema = FormalSchema(
            set(cols),
            cols,
            {"t": {"a"}},
            [],
            {(t, c): "int" for t in cols for c in cols[t]},
            grouping_keys={"t": ({"a"},), "u": (), "v": ()},
        )
        with redirect_stdout(io.StringIO()):
            self.cfg = load_dialect_config(
                self.dialect, **({"profile": self.profile} if self.profile else {})
            )

    def kinds(self, sql):
        with redirect_stdout(io.StringIO()):
            validator = HierarchicalValidator(self.schema, self.dialect, dialect_config=self.cfg)
            loop = RepairOrchestrator(
                None, self.dialect, dialect_config=self.cfg, llm_client=object()
            )
            found = loop._validate_sql(sql, SQLParser(self.dialect), validator)
        return {e.error_type for e in found["errors"] + found["warnings"]}

    def table(self, kind, faulty, clean):
        """clean statements may have other faults, but not this one."""
        for expected, statements in ((True, faulty), (False, clean)):
            for sql in statements:
                with self.subTest(sql=sql):
                    self.assertEqual(kind in self.kinds(sql), expected, self.kinds(sql))


class MySQLBlocks(Table):
    def test_inputs_of_an_implicit_group(self):
        self.table(
            "MYSQL_GROUP_INPUT",
            [
                "SELECT t.b, COUNT(*) FROM t",
                "SELECT t.b + 1, MAX(t.c) FROM t",
                "SELECT b, SUM(c) FROM t WHERE c > 1",
                "SELECT t.b, SUM(t.c) FROM t JOIN u ON t.u_key = u.u_key",
                "SELECT q.b, COUNT(*) FROM (SELECT t.b FROM t) q",
                "SELECT COUNT(*), (SELECT MAX(u.amount) FROM u WHERE u.u_key = t.b) FROM t",
                "SELECT t.b, SUM(t.c) FROM t WHERE EXISTS (SELECT 1 FROM u)",
            ],
            [
                "SELECT COUNT(*) FROM t",
                "SELECT t.b FROM t",
                "SELECT ANY_VALUE(t.b), COUNT(*) FROM t",
                "SELECT t.b, COUNT(*) FROM t WHERE t.b = 1",
                "SELECT t.b, COUNT(*) FROM t WHERE t.a = 1",
                "SELECT t.b, COUNT(*) FROM t WHERE t.b IN (1)",
                "SELECT SUM(t.c) FROM t ORDER BY t.b",
                "SELECT 1, COUNT(*) FROM t",
                "SELECT q.b, COUNT(*) FROM (SELECT 1 AS b) q",
                "SELECT COUNT(*), (SELECT MAX(t.b) FROM t) FROM t",
                # The rules below give no verdict; MySQL decides.
                "SELECT t.b, COUNT(*) FROM t WHERE t.b + 0 = 1",
                "SELECT t.b, COUNT(*) FROM db.t",
                "SELECT t.b, COUNT(*) FROM t WHERE t.b = (SELECT MAX(u.amount) FROM u)",
            ],
        )

    def test_inputs_after_grouping(self):
        self.table(
            "MYSQL_GROUP_INPUT",
            [
                "SELECT t.b, ROUND(AVG(t.c)) OVER (), COUNT(*) FROM t",
                "SELECT t.b, COUNT(*) FROM t GROUP BY t.b ORDER BY t.c",
                "SELECT t.b, SUM(t.c) OVER () FROM t GROUP BY t.b",
            ],
            [
                "SELECT t.b, COUNT(*) FROM t GROUP BY t.b ORDER BY t.b",
                "SELECT t.a, t.c FROM t GROUP BY t.a ORDER BY t.b",
                "SELECT t.b, COUNT(*) AS n FROM t GROUP BY t.b ORDER BY n",
                "SELECT t.b AS c, COUNT(*) FROM t GROUP BY t.b ORDER BY c",
                "SELECT t.b, SUM(SUM(t.c)) OVER () FROM t GROUP BY t.b",
                "SELECT t.b, ROUND(AVG(t.c)) OVER () FROM t",
            ],
        )
        self.table(
            "GROUP_BY_INCONSISTENCY",
            [
                "SELECT t.b, t.c, COUNT(*) FROM t GROUP BY t.b",
                "SELECT t.b + t.c FROM t GROUP BY t.b",
                "SELECT t.b, u.amount FROM t JOIN u ON t.u_key = u.u_key GROUP BY t.b",
                "SELECT t.b FROM t GROUP BY t.b WITH ROLLUP UNION SELECT t.b FROM t GROUP BY t.c",
            ],
            [
                "SELECT t.b, t.c FROM t GROUP BY t.a",
                "SELECT t.b + 1 FROM t GROUP BY t.b + 1",
                "SELECT t.b + 1 AS x FROM t GROUP BY x",
                "SELECT t.b, COUNT(*) FROM t GROUP BY 1",
                "SELECT t.b, t.c FROM t WHERE t.c = 1 GROUP BY t.b",
                "SELECT t.b, ANY_VALUE(t.c) FROM t GROUP BY t.b",
                "SELECT t.u_key, u.u_key FROM t JOIN u ON t.u_key = u.u_key GROUP BY t.u_key",
            ],
        )

    def test_having_reads_exposed_columns(self):
        self.table(
            "MYSQL_HAVING_INPUT",
            [
                "SELECT t.a FROM t HAVING t.b > 1",
                "SELECT t.b, COUNT(*) FROM t GROUP BY t.b HAVING t.c > 1",
                "SELECT t.b FROM t GROUP BY t.b HAVING SUM(t.c) > t.c",
                "SELECT COUNT(*) FROM t HAVING t.b > 1",
                "SELECT t.a FROM t HAVING b > 1",
            ],
            [
                "SELECT t.b FROM t HAVING t.b > 1",
                "SELECT COUNT(*) FROM t GROUP BY t.b HAVING t.b > 1",
                "SELECT t.b AS x FROM t HAVING x > 1",
                "SELECT t.b AS x FROM t HAVING t.b > 1",
                "SELECT * FROM t HAVING t.b > 1",
                "SELECT COUNT(*) FROM t HAVING SUM(t.b) > 1",
                "SELECT t.a FROM t HAVING db.t.b > 1",
                "SELECT t.a FROM db.t HAVING t.b > 1",
                "SELECT q.a FROM (SELECT t.a FROM t) q HAVING q.a > 1",
            ],
        )

    def test_window_phase(self):
        rank = "RANK() OVER (ORDER BY t.b)"
        self.table(
            "MYSQL_WINDOW_LOCATION",
            [
                f"SELECT t.a FROM t WHERE {rank} = 1",
                f"SELECT t.a FROM t GROUP BY {rank}",
                f"SELECT t.a FROM t HAVING {rank} = 1",
                f"SELECT t.a FROM t JOIN u ON {rank} = u.u_key",
            ],
            [
                f"SELECT {rank} FROM t",
                f"SELECT t.a FROM t ORDER BY {rank}",
                f"SELECT q.r FROM (SELECT {rank} AS r FROM t) q WHERE q.r = 1",
            ],
        )
        self.table(
            "MYSQL_WINDOW_ALIAS",
            [
                f"SELECT {rank} AS r FROM t HAVING r = 1",
                f"SELECT {rank} AS r FROM t GROUP BY r",
            ],
            [
                f"SELECT {rank} AS r FROM t ORDER BY r",
                f"SELECT {rank} AS b FROM t GROUP BY b",
                "SELECT t.b AS r FROM t HAVING r = 1",
            ],
        )
        self.table(
            "MYSQL_WINDOW_NESTED",
            [
                f"SELECT SUM({rank}) FROM t",
                f"SELECT SUM({rank}) OVER () FROM t",
                "SELECT MAX(ABS(SUM(t.b) OVER ())) FROM t",
            ],
            [
                f"SELECT {rank} + 1 FROM t",
                "SELECT SUM(SUM(t.b)) OVER () FROM t",
                f"SELECT ANY_VALUE(1), {rank} FROM t",
            ],
        )
        self.table(
            "MYSQL_WINDOW_DISTINCT",
            [
                "SELECT COUNT(DISTINCT t.b) OVER () FROM t",
                "SELECT SUM(DISTINCT t.b) OVER (PARTITION BY t.a) FROM t",
            ],
            ["SELECT COUNT(DISTINCT t.b) FROM t", "SELECT COUNT(t.b) OVER () FROM t"],
        )
        self.table(
            "MYSQL_SCALAR_OVER",
            ["SELECT ROUND(AVG(t.b)) OVER () FROM t", "SELECT ABS(t.b) OVER () FROM t"],
            ["SELECT ROUND(AVG(t.b) OVER ()) FROM t"],
        )

    def test_aggregate_phase(self):
        self.table(
            "MYSQL_AGGREGATE_LOCATION",
            [
                "SELECT t.a FROM t WHERE SUM(t.b) > 1",
                "SELECT t.a FROM t GROUP BY MAX(t.b)",
                "SELECT t.a FROM t JOIN u ON MAX(t.b) = u.u_key",
            ],
            [
                "SELECT t.a FROM t GROUP BY t.a HAVING SUM(t.b) > 1",
                "SELECT t.a FROM t WHERE t.b > (SELECT AVG(u.amount) FROM u)",
                # The aggregate may belong to the outer block.
                "SELECT t.a FROM t GROUP BY t.a HAVING EXISTS (SELECT 1 FROM u WHERE u.amount = SUM(t.b))",
            ],
        )
        self.table(
            "MYSQL_GROUP_ALIAS",
            ["SELECT SUM(t.b) AS s FROM t GROUP BY s"],
            ["SELECT t.b + 1 AS s FROM t GROUP BY s", "SELECT SUM(t.b) AS c FROM t GROUP BY c"],
        )
        self.table(
            "MYSQL_NESTED_AGGREGATE",
            ["SELECT STDDEV(SUM(t.b)) FROM t", "SELECT SUM(GROUP_CONCAT(t.b)) FROM t"],
            ["SELECT STDDEV(t.b) FROM t", "SELECT STDDEV((SELECT SUM(u.amount) FROM u)) FROM t"],
        )
        self.table(
            "MYSQL_SCALAR_ARITY",
            ["SELECT (SELECT u.u_key, u.amount FROM u LIMIT 1) FROM t"],
            [
                "SELECT (SELECT u.u_key FROM u LIMIT 1) FROM t",
                "SELECT (SELECT 1 UNION SELECT 2) FROM t",
            ],
        )

    def test_rollup_spelling(self):
        self.table(
            "MYSQL_ROLLUP_SYNTAX",
            [
                "SELECT t.b FROM t GROUP BY ROLLUP(t.b)",
                "SELECT t.b FROM t GROUP BY ROLLUP(t.b, t.c)",
                "SELECT t.b FROM t GROUP BY t.a, ROLLUP(t.b)",
            ],
            ["SELECT t.b FROM t GROUP BY t.b WITH ROLLUP"],
        )

    def test_names(self):
        self.table(
            "COLUMN_AMBIGUOUS",
            [
                "SELECT u_key FROM t JOIN u ON t.u_key = u.u_key",
                "SELECT t.a FROM t JOIN u ON t.u_key = u.u_key WHERE u_key > 1",
            ],
            [
                "SELECT u_key FROM t JOIN u USING (u_key)",
                "SELECT u_key FROM t NATURAL JOIN u",
                "SELECT t.u_key FROM t JOIN u ON t.u_key = u.u_key ORDER BY u_key",
                "SELECT t.a AS u_key FROM t JOIN u ON t.u_key = u.u_key ORDER BY u_key",
            ],
        )
        self.table(
            "JOIN_SOURCE_NOT_VISIBLE",
            ["SELECT t.a FROM t JOIN u ON v.v_id = u.u_key JOIN v ON v.v_id = t.a"],
            ["SELECT t.a FROM t JOIN u ON t.u_key = u.u_key JOIN v ON v.v_id = u.u_key"],
        )
        self.table(
            "TABLE_NOT_IN_FROM",
            ["SELECT v.note FROM t", "SELECT t.a FROM t x"],
            [
                "SELECT x.a FROM t x",
                "SELECT t.a FROM t WHERE EXISTS (SELECT 1 FROM u WHERE u.u_key = t.b)",
            ],
        )


class SQLiteStructure(Table):
    dialect, profile = "sqlite", None

    def test_with_clause(self):
        self.table(
            "CTE_COLUMN_ALIAS_MISMATCH",
            [
                "WITH q(x, y) AS (SELECT a FROM t) SELECT x FROM q",
                "WITH q(x) AS (SELECT a, b FROM t UNION SELECT 1, 2) SELECT x FROM q",
            ],
            [
                "WITH q(x) AS (SELECT a FROM t) SELECT x FROM q",
                "WITH q(x) AS (SELECT * FROM t) SELECT x FROM q",
                "WITH q AS (SELECT a FROM t) SELECT a FROM q",
            ],
        )
        self.table(
            "CTE_UNUSED",
            ["WITH q AS (SELECT a FROM t) SELECT b FROM t"],
            [
                "WITH q AS (SELECT a FROM t) SELECT a FROM q",
                "WITH q AS (SELECT u_key FROM t) SELECT u.amount FROM u JOIN q ON q.u_key = u.u_key",
                "WITH q AS (SELECT a FROM t), r AS (SELECT a FROM q) SELECT a FROM r",
            ],
        )
        self.table(
            "CTE_NAME_CONFLICT",
            ["WITH q AS (SELECT a FROM t), q AS (SELECT b FROM t) SELECT * FROM q"],
            ["WITH q AS (SELECT a FROM t), r AS (SELECT b FROM t) SELECT q.a FROM q, r"],
        )

    def test_set_operations(self):
        self.table(
            "SET_ARITY_MISMATCH",
            ["SELECT a, b FROM t UNION SELECT amount FROM u"],
            [
                "SELECT a FROM t UNION SELECT amount FROM u",
                "SELECT * FROM t UNION SELECT amount FROM u",
            ],
        )
        self.table(
            "INVALID_SET_OPERATOR_STRUCTURE",
            [
                "SELECT a FROM t ORDER BY a UNION SELECT amount FROM u",
                "SELECT a FROM t LIMIT 1 UNION SELECT amount FROM u",
            ],
            [
                "SELECT a FROM t UNION SELECT amount FROM u ORDER BY a LIMIT 1",
                "SELECT a FROM t UNION SELECT 1 UNION SELECT 2",
            ],
        )

    def test_aggregates_and_division(self):
        self.table(
            "NESTED_AGGREGATE_FUNCTION",
            ["SELECT AVG(COUNT(a)) FROM t", "SELECT MAX(1 + SUM(a)) FROM t"],
            ["SELECT AVG(a) FROM t", "SELECT AVG((SELECT COUNT(*) FROM u)) FROM t"],
        )
        self.table(
            "INVALID_AGGREGATE_USAGE",
            ["SELECT a FROM t ORDER BY SUM(b)"],
            ["SELECT a FROM t GROUP BY a ORDER BY SUM(b)", "SELECT a FROM t ORDER BY b"],
        )
        self.table(
            "DIVISION_BY_ZERO_RISK",
            [
                "SELECT a / b FROM t",
                "SELECT a / 0 FROM t",
                "SELECT a / NULLIF(b, 1) FROM t",
                "SELECT CASE WHEN a = 1 THEN a / b END FROM t",
            ],
            [
                "SELECT a / 2 FROM t",
                "SELECT a / 0.5 FROM t",
                "SELECT a / NULLIF(b, 0) FROM t",
                "SELECT a + b FROM t",
                "SELECT CASE WHEN b = 0 THEN NULL ELSE a / b END FROM t",
                "SELECT CASE WHEN 0 <> b THEN a / b END FROM t",
            ],
        )

    def test_names(self):
        self.table(
            "COLUMN_NOT_FOUND",
            ["SELECT t.aa FROM t", "SELECT q.b FROM (SELECT a FROM t) q", "SELECT zzz FROM t"],
            [
                "SELECT t.A FROM t",
                "SELECT q.a FROM (SELECT a FROM t) q",
                "SELECT rowid_a FROM (SELECT a AS rowid_a FROM t) q",
            ],
        )
        self.table(
            "COLUMN_AMBIGUOUS",
            ["SELECT u_key FROM t JOIN u ON t.u_key = u.u_key"],
            [
                "SELECT u_key FROM t JOIN u USING (u_key)",
                "SELECT t.u_key FROM t JOIN u ON t.u_key = u.u_key",
            ],
        )
        self.table(
            "TABLE_NOT_FOUND",
            ["SELECT 1 FROM tt", "SELECT 1 FROM t JOIN missing ON 1 = 1"],
            [
                "SELECT 1 FROM t",
                "WITH tt AS (SELECT 1) SELECT * FROM tt",
                "SELECT * FROM (SELECT 1) tt",
            ],
        )


class PostgresGrouping(Table):
    dialect, profile = "postgres", None

    def test_projection_is_grouped(self):
        self.table(
            "GROUP_BY_INCONSISTENCY",
            [
                "SELECT t.b, t.c FROM t GROUP BY t.b",
                "SELECT t.a, t.b, COUNT(*) FROM t GROUP BY t.c",
                "WITH q AS (SELECT t.b, t.c FROM t GROUP BY t.b) SELECT q.b FROM q",
            ],
            [
                "SELECT t.b, COUNT(*) FROM t GROUP BY t.b",
                "SELECT t.b FROM t",
                "SELECT t.b, SUM(t.c) AS total FROM t GROUP BY t.b",
            ],
        )


if __name__ == "__main__":
    unittest.main()
