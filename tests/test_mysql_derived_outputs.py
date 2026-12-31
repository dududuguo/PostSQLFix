"""Offline regression cases for mysql derived outputs."""

import io
import unittest
from contextlib import redirect_stdout

from compare_grouping_mysql import COLUMNS, DERIVED_FIXTURE, SCHEMA, diagnosed, rendered

from postsqlfix.api.validator_api import verified_output
from postsqlfix.core.cqs import FormalSchema
from postsqlfix.core.sql_parser import parse_mysql_query
from postsqlfix.diagnostics.dialect.loader import load_dialect_config
from postsqlfix.repair.repair_context import RepairContext
from postsqlfix.repair.repair_orchestrator import RepairOrchestrator
from postsqlfix.validation.bindings import scope_sources
from postsqlfix.validation.mysql_grouping import CONSTANT, LOOSE, SAFE, _closure, _source_facts


class DecisionTable(unittest.TestCase):
    def test_scalar_any_value_does_not_collapse_the_producer(self):
        for term in ("ANY_VALUE(a)", "ANY_VALUE(b)", "ABS(ANY_VALUE(a))", "SUM(a) OVER ()"):
            producer = f"SELECT b,c,{term} AS v FROM t"
            for sql in (
                f"SELECT d.c FROM ({producer}) d GROUP BY d.b",
                f"WITH d AS ({producer}) SELECT d.c FROM d GROUP BY d.b",
            ):
                self.assertTrue(diagnosed(sql), sql)
        self.assertFalse(
            diagnosed("SELECT d.c FROM (SELECT a,c,ANY_VALUE(b) AS v FROM t) d GROUP BY d.a")
        )
        self.assertFalse(
            diagnosed(
                "SELECT d.c FROM (SELECT ANY_VALUE(b) AS b, SUM(c) AS c FROM t) d GROUP BY d.b"
            )
        )

    def test_every_decision(self):
        count = 0
        for sql, cols, digits in rendered():
            tree = parse_mysql_query(f"SELECT 1 FROM ({sql}) q")
            scopes, _ = scope_sources(tree)
            source = next(scopes[s] for s in scopes if s.expression is tree)["q"]
            facts = _source_facts("q", source, SCHEMA, {})[1]
            sides = [[c] for c in cols] + [[x for x in cols if x != c] for c in cols]
            for side, row in zip(sides, digits):
                strongest = {}
                for grade in (LOOSE, CONSTANT, SAFE):
                    for _, col in _closure(
                        [f for f in facts if f[2] >= grade], [("q", c) for c in side]
                    ):
                        strongest[col] = grade + 1
                found = "".join("-" if c in side else str(strongest.get(c, 0)) for c in cols)
                self.assertEqual(found, row, (sql, side))
                count += 1
        self.assertEqual(count, 1277 * 6)


class Observed(unittest.TestCase):
    def test_recorded_statements(self):
        extra = 0
        for line in DERIVED_FIXTURE.read_text(encoding="utf8").splitlines():
            code, sql = line.split("\t")
            found = diagnosed(sql)
            if code == "1055":
                self.assertTrue(found, sql)
            else:
                extra += found
        # What is left is unsound, or a statement that MySQL alone accepts.
        self.assertLessEqual(extra, 21)

    def check(self, reported, statements):
        for sql in statements:
            with self.subTest(sql=sql):
                self.assertEqual(diagnosed(sql), reported)

    def test_accepted(self):
        self.check(
            False,
            [
                f"SELECT q.x FROM ({q}) q GROUP BY q.{k}"
                for k, q in (
                    ("a", "SELECT a, b + 1 AS x FROM t"),
                    ("b", "SELECT b, UPPER(b) AS x FROM t"),
                    ("a", "SELECT a, SUM(c) OVER (PARTITION BY b) AS x FROM t"),
                    ("a", "SELECT a, (SELECT MAX(m) FROM u WHERE u.k = t.b) AS x FROM t"),
                    ("b", "SELECT b, SUM(k) AS x FROM t WHERE c = 1 GROUP BY b, c"),
                    ("a", "SELECT a, b, SUM(k) AS x FROM t GROUP BY a, b"),
                    ("b", "SELECT b, SUM(k) AS x FROM t GROUP BY 1"),
                    ("y", "SELECT b + 1 AS y, SUM(k) AS x FROM t GROUP BY y"),
                    ("b", "SELECT p.b, SUM(p.c) AS x FROM (SELECT b, c FROM t) p GROUP BY p.b"),
                    ("i", "SELECT i, id AS x FROM w WHERE j = 1"),
                    ("a", "SELECT a, b AS x FROM t HAVING a > 1"),
                    ("a", "SELECT t.a, u.m + 1 AS x FROM t LEFT JOIN u ON t.k = u.k"),
                    ("b", "SELECT p.b, p.y + 1 AS x FROM (SELECT b, b * 2 AS y FROM t) p"),
                )
            ],
        )
        self.check(
            False,
            [
                "SELECT q.x FROM w LEFT JOIN (SELECT b, b + 1 AS x FROM t) q ON w.i > 1 GROUP BY q.b",
                "SELECT q.x FROM w LEFT JOIN (SELECT a, COALESCE(b, 0) AS x FROM t) q ON w.i > 1 GROUP BY q.a",
                "SELECT u.m FROM (SELECT a, b + 1 AS x FROM t) q JOIN u ON u.k = q.x GROUP BY q.a",
            ],
        )

    def test_rejected(self):
        self.check(
            True,
            [
                f"SELECT q.x FROM ({q}) q GROUP BY q.{k}"
                for k, q in (
                    ("y", "SELECT b + 1 AS y, b AS x FROM t"),
                    ("b", "SELECT b, b + c AS x FROM t"),
                    ("b", "SELECT b, MAX(c) OVER (PARTITION BY c) AS x FROM t"),
                    ("b", "SELECT b, SUM(k) AS x FROM t GROUP BY b, c"),
                    ("y", "SELECT b + 1 AS y, SUM(k) AS x FROM t GROUP BY b"),
                    ("b", "SELECT b, b + 1 AS y, SUM(k) AS x FROM t GROUP BY b, b + 1"),
                    ("b", "SELECT b, SUM(k) AS x FROM t GROUP BY b WITH ROLLUP"),
                    ("a", "SELECT a, b AS x FROM t UNION SELECT k, m FROM u"),
                )
            ],
        )
        # NULL in b also comes from the rows that the outer join adds.
        self.check(
            True,
            [
                f"SELECT q.x FROM w LEFT JOIN ({q}) q ON w.i > 1 GROUP BY q.b"
                for q in (
                    "SELECT b, COALESCE(b, 0) AS x FROM t",
                    "SELECT DISTINCT b, b + 1 AS x FROM t",
                    "SELECT b, SUM(k) AS x FROM t GROUP BY b",
                    "SELECT b, b + 1 AS x FROM t HAVING b > 1",
                )
            ],
        )

    def test_conditions_on_computed_outputs(self):
        """MySQL keeps the outer join unless the output itself rejects NULL."""
        outer = "SELECT w.i FROM w LEFT JOIN (SELECT a, {} AS x FROM t) q ON w.i = q.a WHERE q.x = 1 GROUP BY q.a"
        self.check(
            False,
            [
                outer.format(e)
                for e in ("b", "b + 1", "CONCAT(b, 'x')", "(SELECT MAX(m) FROM u WHERE u.k = t.b)")
            ],
        )
        soft = (
            "COALESCE(b, 0)",
            "CASE WHEN b > 1 THEN 1 END",
            "CONCAT_WS('-', b)",
            "1",
            "NOW()",
            "(SELECT MAX(m) FROM u)",
        )
        self.check(True, [outer.format(e) for e in soft])
        self.check(False, [outer.replace("SELECT a", "SELECT DISTINCT a").format(e) for e in soft])

    def test_equalities_with_an_output_that_reads_nothing(self):
        join = "SELECT u.m FROM (SELECT a, {} AS x FROM t) q JOIN u ON u.k = q.x GROUP BY q.a"
        self.check(True, [join.format(e) for e in ("NOW()", "CURDATE()", "(SELECT MAX(m) FROM u)")])
        self.check(False, [join.format(e) for e in ("1", "b", "COALESCE(b, 0)")])
        # Grouping by the output itself was the case that went unreported.
        join = join.replace("GROUP BY q.a", "GROUP BY q.x")
        self.check(True, [join.format(e) for e in ("NOW()", "(SELECT MAX(m) FROM u)")])
        self.check(False, [join.format("b")])

    def test_window_inputs(self):
        """Rows equal on PARTITION BY and ORDER BY share the default frame."""
        query = "SELECT q.x FROM (SELECT b, c, {} AS x FROM t) q GROUP BY {}"
        self.check(
            False,
            [
                query.format(*p)
                for p in (
                    ("RANK() OVER (ORDER BY b)", "q.b"),
                    ("COUNT(*) OVER (PARTITION BY b)", "q.b"),
                    ("SUM(b) OVER (PARTITION BY c ORDER BY b)", "q.b, q.c"),
                    ("COUNT(*) OVER () + b", "q.b"),
                    ("COUNT(*) OVER ()", "q.c"),
                )
            ],
        )
        self.check(
            True,
            [
                query.format(*p)
                for p in (
                    ("SUM(b) OVER (PARTITION BY c)", "q.c"),
                    ("COUNT(*) OVER () + b", "q.c"),
                    ("MAX(k) OVER ()", "q.b"),
                )
            ],
        )
        self.check(
            True, ["SELECT q.x FROM (SELECT b, COUNT(*) OVER () AS x FROM t) q JOIN u GROUP BY u.m"]
        )

    def test_subquery_in_the_select_list(self):
        """EXPLAIN shows a stored table if the item also reads the row. Its
        filter then no longer fixes q.c for the whole query."""
        query = "SELECT q.{} FROM (SELECT a, b, c, {} AS x FROM t WHERE c = 1) q JOIN u GROUP BY {}"
        reads = (
            "(SELECT MAX(m) FROM u WHERE n = b)",
            "(SELECT MAX(m) FROM u WHERE u.k = t.b)",
            "b IN (SELECT m FROM u)",
            "(SELECT MAX(m) FROM u) + b",
            "(SELECT MAX(m) FROM u WHERE RAND() < 1)",
        )
        plain = (
            "(SELECT MAX(m) FROM u)",
            "(SELECT MAX(m) FROM u) + 1",
            "1 IN (SELECT m FROM u)",
            "COALESCE(b, (SELECT 1))",
        )
        self.check(True, [query.format("c", e, "u.m") for e in reads])
        self.check(False, [query.format("c", e, "u.m") for e in plain])
        self.check(False, [query.format("x", e, "q.b") for e in reads[:4]])
        self.check(False, [query.format("x", e, "u.m") for e in plain[:3]])
        # The names of a CTE are not resolved here. Only common facts remain.
        cte = "WITH e AS (SELECT m, n FROM u) " + query.format(
            "{}", "(SELECT MAX(m) FROM e WHERE n = b)", "{}"
        )
        self.check(True, [cte.format("c", "u.m")])
        self.check(False, [cte.format("x", "q.a")])

    def test_rows_added_by_an_outer_join(self):
        """An output that is never NULL tells these rows from the others."""
        query = "SELECT q.{} FROM w LEFT JOIN (SELECT {} FROM t) q ON w.i > 1 GROUP BY {}"
        self.check(
            False,
            [
                query.format(*p)
                for p in (
                    ("l", "a, 1 AS l", "q.a"),
                    ("l", "COALESCE(b, 0) AS n, 1 AS l", "q.n"),
                    ("u", "a, (SELECT MAX(m) FROM u) AS u", "q.a"),
                    ("s", "DISTINCT b, b + 1 AS s, COALESCE(c, 0) AS n", "q.b, q.n"),
                    ("l", "DISTINCT b, 1 AS l, COALESCE(c, 0) AS n", "q.n"),
                )
            ],
        )
        self.check(
            True,
            [
                query.format(*p)
                for p in (
                    ("n", "b, COALESCE(b, 0) AS n, 1 AS l", "q.b, q.l"),
                    ("s", "DISTINCT b, b + 1 AS s, COALESCE(c, 0) AS n", "q.b"),
                    ("l", "DISTINCT b, 1 AS l", "q.b"),
                    ("s", "DISTINCT b, b + 1 AS s, COALESCE(b, c) AS n", "q.b, q.n"),
                )
            ],
        )
        # MySQL does not see it for COALESCE in a table that it merges.
        self.check(
            True,
            [
                "SELECT q.x FROM w LEFT JOIN (SELECT p.n, COALESCE(p.n, 1) AS x FROM "
                "(SELECT COALESCE(b, 0) AS n FROM t) p) q ON w.i > 1 GROUP BY q.n"
            ],
        )

    def test_unsound_dependencies_are_not_followed(self):
        """MySQL accepts these although two rows of a group can differ."""
        self.check(
            True,
            [
                f"SELECT q.x FROM ({q}) q GROUP BY q.{k}"
                for k, q in (
                    ("b", "SELECT b, ROW_NUMBER() OVER (ORDER BY a) AS x FROM t"),
                    ("b", "SELECT b, RAND() AS x FROM t"),
                    ("b", "SELECT b, ROW_NUMBER() OVER (ORDER BY b) AS x FROM t"),
                    (
                        "b",
                        "SELECT b, COUNT(*) OVER (ORDER BY b ROWS UNBOUNDED PRECEDING) AS x FROM t",
                    ),
                    ("s", "SELECT ANY_VALUE(b) AS x, SUM(k) AS s FROM t GROUP BY c"),
                )
            ],
        )
        self.check(
            True,
            ["SELECT q.l FROM w LEFT JOIN (SELECT b, 1 AS l FROM t) q ON w.i > 1 GROUP BY q.b"],
        )
        # This literal is NULL on some rows of the inner outer join.
        inner = "SELECT w.i, q.l FROM w LEFT JOIN (SELECT a, 1 AS l FROM t) q ON q.a = w.j"
        self.check(
            True,
            [
                f"SELECT p.l FROM ({inner}) p GROUP BY p.i",
                f"SELECT p.l FROM w LEFT JOIN ({inner}) p ON p.i = w.i GROUP BY p.i",
            ],
        )


class Published(unittest.TestCase):
    """The right column repair used to be held back by the grouping report."""

    class Engine:
        def execute(self, sql):
            if "zz" in sql:
                return (
                    None,
                    "Error executing SQL: 1054 (42S22): Unknown column 'q.zz' in 'field list'",
                )
            return [(1, 1)], None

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
            {(t, c): "int" for t, cs in COLUMNS.items() for c in cs},
            grouping_keys=SCHEMA.grouping_keys,
        )
        for sql in (
            "SELECT q.x, SUM(q.zz) FROM (SELECT a, b + 1 AS x, c FROM t) q GROUP BY q.a",
            "SELECT q.b, q.s, COUNT(q.zz) FROM (SELECT a AS c, b, SUM(k) AS s FROM t GROUP BY a, b) q GROUP BY q.c",
        ):
            fixed, engine = sql.replace("zz", "c"), self.Engine()
            error = engine.execute(sql)[1]
            with self.subTest(sql=sql), redirect_stdout(io.StringIO()):
                loop = RepairOrchestrator(
                    engine,
                    "mysql",
                    llm_client=self.Model(fixed),
                    dialect_config=load_dialect_config("mysql", profile="beaver"),
                )
                context = RepairContext("q", sql, "psf", schema, execution_error=error)
                final, _ = verified_output(
                    sql, error, loop.repair(context).current_sql, loop, engine
                )
                self.assertEqual(final, fixed)


if __name__ == "__main__":
    unittest.main()
