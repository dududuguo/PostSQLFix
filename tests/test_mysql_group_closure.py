"""Offline regression cases for mysql group closure."""

import io
import unittest
from contextlib import redirect_stdout
from unittest.mock import patch

from compare_grouping_mysql import FIXTURE, SCHEMA, TESTS, diagnosed

import postsqlfix.validation.mysql_grouping as grouping
from postsqlfix.api.validator_api import verified_output
from postsqlfix.core.cqs import FormalSchema
from postsqlfix.core.sql_parser import parse_mysql_query
from postsqlfix.diagnostics.dialect.loader import load_dialect_config
from postsqlfix.repair.repair_context import RepairContext
from postsqlfix.repair.repair_orchestrator import RepairOrchestrator
from postsqlfix.validation.bindings import scope_sources
from postsqlfix.validation.mysql_grouping import _closure, _row_facts


class ReusedCTE(unittest.TestCase):
    def test_shared_producer_is_analyzed_once_per_traversal(self):
        levels = 11
        sql = (
            "WITH x0 AS (SELECT a,b FROM t)"
            + "".join(
                f",x{i} AS (SELECT p.a,p.b FROM x{i - 1} p JOIN x{i - 1} q ON p.a=q.a)"
                for i in range(1, levels + 1)
            )
            + f" SELECT b FROM x{levels} GROUP BY a"
        )
        with patch.object(grouping, "_source_facts", wraps=grouping._source_facts) as calls:
            self.assertFalse(diagnosed(sql))
            self.assertLessEqual(calls.call_count, 2 * levels + 2)
        cols = {"t": {"a", "b"}}
        self.assertTrue(diagnosed(sql, FormalSchema(set(cols), cols, {}, [], {})))

    def test_nullable_consumer_does_not_share_the_preserved_alias(self):
        sql = (
            "WITH x AS (SELECT a,b,k FROM t) SELECT {} FROM x p "
            "LEFT JOIN x q ON p.a=q.k GROUP BY p.a"
        )
        self.assertFalse(diagnosed(sql.format("p.b")))
        self.assertTrue(diagnosed(sql.format("q.b")))


class DecisionTable(unittest.TestCase):
    KIND = "JOIN", "LEFT JOIN", "RIGHT JOIN"
    ON_U = (
        "u.k = t.b",
        "u.k = 1",
        "u.k = t.b AND t.a > u.m",
        "u.m = t.b",
        "t.b = 1",
        "u.k = t.b AND RAND() < 2",
    )
    ON_W = (
        "w.i = u.m",
        "w.i = t.b",
        "w.i = 1",
        "w.i = u.k AND w.j > t.b",
        "u.m = 1",
        "w.i = u.m AND RAND() < 2",
    )
    WHERE = "TRUE", "u.m > t.b", "w.i = t.a", "t.b = 1", "w.i IS NULL"
    GROUP = "t.a", "t.b", "u.k", "u.m", "w.i", "w.j", "t.b, u.m", "t.a, w.i"
    COLUMNS = "t.a", "t.b", "u.k", "u.m", "w.i", "w.j"

    def test_every_decision(self):
        cols = {"t": {"a", "b"}, "u": {"k", "m"}, "s": {"i", "j"}}
        schema = FormalSchema(
            set(cols), cols, {"t": {"a"}, "u": {"k"}}, [], {}, grouping_keys={k: () for k in cols}
        )
        lines = (TESTS / "fixtures/group-dependencies.tsv").read_text(encoding="utf8").splitlines()
        self.assertEqual(len(lines), 1620)
        for line in lines:
            first, second, on_u, on_w, where, *masks = map(int, line.split("\t"))
            sql = (
                f"SELECT 1 FROM t {self.KIND[first]} u ON {self.ON_U[on_u]} {self.KIND[second]} "
                f"(SELECT i, MAX(j) AS j FROM s GROUP BY i) w ON {self.ON_W[on_w]} "
                f"WHERE {self.WHERE[where]}"
            )
            tree = parse_mysql_query(sql)
            scopes, _ = scope_sources(tree)
            sources = next(scopes[s] for s in scopes if s.expression is tree)
            _, facts = _row_facts(tree, sources, schema)
            for keys, mask in zip(self.GROUP, masks, strict=True):
                known = _closure(facts, [tuple(k.split(".")) for k in keys.split(", ")])
                expected = {
                    tuple(c.split(".")) for i, c in enumerate(self.COLUMNS) if mask >> i & 1
                }
                self.assertEqual({c for c in known if c[1]}, expected, (sql, keys))


class Observed(unittest.TestCase):
    def test_recorded_statements(self):
        accepted = rejected = 0
        for line in FIXTURE.read_text(encoding="utf8").splitlines():
            code, sql = line.split("\t")
            if code == "1055":
                rejected += 1
                self.assertTrue(diagnosed(sql), sql)
            else:
                accepted += 1
                # Known gaps: OR over several columns of one role rejects NULL,
                # and MySQL takes ROW_NUMBER() as fixed by the rest of the row.
                if diagnosed(sql):
                    self.assertRegex(sql, r" OR |COALESCE|ROW_NUMBER")
        self.assertGreater(min(accepted, rejected), 300)

    def test_boundaries(self):
        left = "SELECT {} FROM t LEFT JOIN u ON {} GROUP BY {}"
        right = "SELECT {} FROM t {} JOIN u ON {} RIGHT JOIN w ON {} GROUP BY {}"
        for accepted, rejected in [
            # The constant needs every column of t that ON reads.
            (
                left.format("u.m", "u.k = 1", "t.b"),
                left.format("u.m", "u.k = 1 AND t.b = 1", "t.c"),
            ),
            (
                left.format("u.m", "u.k = 1 AND t.b > u.n", "t.b"),
                left.format("u.m", "u.k = 1 AND t.b > u.n", "t.c"),
            ),
            (
                left.format("u.m", "u.k = t.k AND u.m > 0", "t.k"),
                left.format("u.m", "u.k = t.k + 0", "t.k"),
            ),
            # Nothing goes back to the preserved side.
            (left.format("u.k", "u.k = t.k", "t.k"), left.format("t.k", "u.k = t.k", "u.k")),
            (
                left.format("u.m", "u.k = t.k", "t.a"),
                left.format("u.m", "u.k = t.k AND RAND() < 2", "t.a"),
            ),
            # WHERE that rejects NULL leaves the matches only.
            (
                left.format("t.k", "u.k = t.k WHERE u.m > 0", "u.k"),
                left.format("t.k", "u.k = t.k WHERE u.m IS NULL", "u.k"),
            ),
            # A constant survives a RIGHT JOIN only from an inner join.
            (
                right.format("u.m", "", "u.k = 1", "w.i = t.b", "w.id"),
                right.format("u.m", "LEFT", "u.k = 1", "w.i = t.b", "w.id"),
            ),
            (
                right.format("t.b", "", "u.k = t.k", "w.i = t.b", "w.i"),
                right.format("t.b", "", "u.k = t.k AND RAND() < 2", "w.i = t.b", "w.i"),
            ),
            # The group with a NULL key looks like an unmatched row.
            (
                "SELECT u.n FROM (SELECT m, SUM(n) AS n FROM u GROUP BY m) u JOIN w ON w.i > 1 GROUP BY u.m",
                "SELECT u.n FROM w LEFT JOIN (SELECT m, SUM(n) AS n FROM u GROUP BY m) u ON w.i > 1 GROUP BY u.m",
            ),
        ]:
            with self.subTest(accepted=accepted):
                self.assertFalse(diagnosed(accepted))
            with self.subTest(rejected=rejected):
                self.assertTrue(diagnosed(rejected))

    def test_derived_tables(self):
        """The constant m of each producer, used on either side of a join."""
        inner = "SELECT d.m FROM t JOIN ({}) d ON d.k > t.k GROUP BY t.a"
        left = "SELECT d.m FROM t LEFT JOIN ({}) d ON d.k = t.k GROUP BY t.a"
        for producer, fixed, survives in (
            ("SELECT k, m FROM u WHERE m = 1", True, True),
            ("SELECT k, m + 1 AS m FROM u WHERE m = 1", True, True),
            ("SELECT DISTINCT n AS k, m FROM u WHERE m = 1", False, False),
            ("SELECT n AS k, m FROM u WHERE m = 1 LIMIT 3", False, False),
            ("SELECT MAX(k) AS k, 1 AS m FROM u", False, False),
            ("SELECT n AS k, m FROM u HAVING m = 1", False, False),
            ("SELECT 1 AS k, 2 AS m UNION SELECT 1, 2", False, False),
            # The other column of these is never NULL.
            ("SELECT 1 AS k, 2 AS m", False, True),
            ("SELECT ROW_NUMBER() OVER (ORDER BY n) AS k, m FROM u WHERE m = 1", False, True),
        ):
            with self.subTest(producer=producer):
                self.assertEqual(diagnosed(inner.format(producer)), not fixed)
                self.assertEqual(diagnosed(left.format(producer)), not survives)
        self.assertFalse(
            diagnosed(
                "SELECT d.k FROM t JOIN (SELECT MAX(k) AS k, 1 AS m FROM u) d ON d.k > t.k GROUP BY d.m"
            )
        )

    def test_join_syntax(self):
        for sql, expected in (
            ("SELECT u.m FROM t JOIN u USING (k) GROUP BY k", False),
            ("SELECT u.m FROM t LEFT JOIN u USING (k) GROUP BY k", False),
            ("SELECT u.m FROM t LEFT JOIN u USING (k) GROUP BY t.a", False),
            ("SELECT t.k FROM t LEFT JOIN u USING (k) GROUP BY u.k", True),
            ("SELECT t.k FROM t RIGHT JOIN u USING (k) GROUP BY u.k", False),
            ("SELECT u.m FROM t NATURAL LEFT JOIN u GROUP BY t.a", False),
            ("SELECT t.k FROM t NATURAL LEFT JOIN u GROUP BY u.k", True),
            (
                "SELECT w.i FROM (t JOIN u ON u.k = t.k) LEFT JOIN w ON w.id = u.m GROUP BY t.a",
                False,
            ),
            (
                "SELECT w.i FROM t LEFT JOIN (u JOIN w ON w.id = u.m) ON u.k = t.k GROUP BY w.id",
                False,
            ),
            (
                "SELECT t.b FROM t LEFT JOIN (u JOIN w ON w.id = u.m) ON u.k = t.k GROUP BY u.k",
                True,
            ),
            ("SELECT u.m FROM t, u LEFT JOIN w ON w.id = u.m WHERE t.k = u.k GROUP BY t.a", False),
            ("SELECT u.m FROM t LEFT JOIN u ON u.k = t.k AND u.n < NOW() GROUP BY t.a", False),
            ("SELECT u.m FROM t LEFT JOIN u ON u.k = t.k AND u.n < UUID() GROUP BY t.a", True),
        ):
            with self.subTest(sql=sql):
                self.assertEqual(diagnosed(sql), expected)

    def test_unqualified_names(self):
        for sql, expected in (
            ("SELECT m FROM t LEFT JOIN u ON n = b AND u.k = 1 GROUP BY b", False),
            ("SELECT m FROM t LEFT JOIN u ON n = b AND u.k = 1 GROUP BY c", True),
            ("SELECT b FROM t JOIN u ON b = m LEFT JOIN w ON i = n GROUP BY m", False),
        ):
            self.assertEqual(diagnosed(sql), expected, sql)


class Published(unittest.TestCase):
    """A diagnosis of a valid grouping used to hold back the right column repair."""

    class Engine:
        def execute(self, sql):
            if "zz" in sql:
                return (
                    None,
                    "Error executing SQL: 1054 (42S22): Unknown column 't.zz' in 'field list'",
                )
            return [(1, 1, 1)], None

    class Model:
        def __init__(self, answer):
            self.answer = answer

        def fix_sql(self, **_):
            return self.answer

    def test_correct_repair_is_returned(self):
        schema = FormalSchema(
            SCHEMA.tables,
            SCHEMA.columns,
            SCHEMA.primary_keys,
            [],
            {(t, c): "int" for t, cs in SCHEMA.columns.items() for c in cs},
            grouping_keys=SCHEMA.grouping_keys,
        )
        for body in (
            "t.b, SUM(t.zz) FROM t LEFT JOIN u ON t.k = u.k WHERE t.b IN (1) GROUP BY t.k",
            "t.b, u.m, SUM(t.zz) FROM t LEFT JOIN u ON u.k = 1 GROUP BY t.b",
            "u.m, SUM(t.zz) FROM t LEFT JOIN u ON t.k = u.k WHERE u.m = t.b GROUP BY t.b",
            "t.k, u.m, SUM(t.zz) FROM t JOIN (SELECT k, m FROM u WHERE m = 1) u ON t.k = u.k GROUP BY u.k",
        ):
            sql = "SELECT " + body
            repaired, engine = sql.replace("zz", "c"), self.Engine()
            error = engine.execute(sql)[1]
            for profile in (None, "beaver"):
                with self.subTest(sql=sql, profile=profile), redirect_stdout(io.StringIO()):
                    config = load_dialect_config(
                        "mysql", **({"profile": profile} if profile else {})
                    )
                    loop = RepairOrchestrator(
                        engine, "mysql", llm_client=self.Model(repaired), dialect_config=config
                    )
                    context = RepairContext("q", sql, "psf", schema, execution_error=error)
                    final, _ = verified_output(
                        sql, error, loop.repair(context).current_sql, loop, engine
                    )
                    self.assertEqual(final, repaired)


if __name__ == "__main__":
    unittest.main()
