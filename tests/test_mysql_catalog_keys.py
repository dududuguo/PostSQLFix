"""Offline regression cases for mysql catalog keys."""

import io
import unittest
from contextlib import redirect_stdout
from dataclasses import replace

import compare_implicit_group_mysql as implicit
from compare_catalog_keys_mysql import COLUMNS, FIXTURE, KNOWN, SCHEMA, reference_cases
from compare_grouping_mysql import diagnosed

from postsqlfix.analysis.mysql_catalog import generated_columns, unique_keys
from postsqlfix.api.validator_api import verified_output
from postsqlfix.diagnostics.dialect.loader import load_dialect_config
from postsqlfix.repair.repair_context import RepairContext
from postsqlfix.repair.repair_orchestrator import RepairOrchestrator

IMPLICIT_ACCEPTED = (
    "SELECT t.x, COUNT(*) FROM t JOIN z ON z.i + 1 = 2 WHERE t.b = 1",
    "SELECT t.b, COUNT(*) FROM t JOIN z ON z.i + 1 = 2 WHERE t.c = 1",
    "SELECT t.x, COUNT(*) FROM t JOIN z ON z.i = t.k WHERE t.b = 1",
    "SELECT t.b, COUNT(*) FROM t JOIN z ON z.i = t.k WHERE t.c = 1",
    "SELECT t.x, COUNT(*) FROM t WHERE t.b = 1 AND (t.k = 1 OR t.k = 2)",
    "SELECT w.l, COUNT(*) FROM w JOIN z ON z.i = w.j",
    "SELECT t.b, COUNT(*) FROM t WHERE t.c = 1 AND (t.k = 1 OR t.k = 2)",
)
IMPLICIT_REJECTED = (
    "SELECT t.k, COUNT(*) FROM t JOIN z ON z.i = t.k WHERE t.b = 1",
    "SELECT t.b, COUNT(*) FROM t JOIN z ON z.i = t.k WHERE t.x > 1",
    "SELECT t.b, COUNT(*) FROM t",
    "SELECT u.n, COUNT(*) FROM u JOIN z ON z.i = u.m",
    "SELECT t.k, COUNT(*) FROM t WHERE t.x = 1",
)


class DecisionTable(unittest.TestCase):
    def test_every_decision(self):
        count = 0
        for sql, determined in reference_cases():
            self.assertEqual(diagnosed(sql, SCHEMA), not determined, sql)
            count += 1
        self.assertEqual(count, 6120)


class Catalog(unittest.TestCase):
    def test_prefix_primary_cannot_return_via_column_metadata(self):
        schema = replace(
            SCHEMA,
            primary_keys={"p": {"s"}},
            grouping_keys={"p": []},
            nullable_keys={},
            unused_indexes={"p": {"PRIMARY"}},
        )
        self.assertTrue(diagnosed("SELECT p.e FROM p GROUP BY p.s", schema))
        self.assertFalse(
            diagnosed(
                "SELECT p.e FROM p GROUP BY p.s", replace(schema, grouping_keys={"p": [{"s"}]})
            )
        )

    def test_literal_backtick_before_quoted_column(self):
        rows = [("g", "x", "concat(_utf8mb4\\'`\\',`long name`)")]
        self.assertEqual(
            generated_columns(rows, {"g": ["long name", "x"]}), {"g": {"x": {"long name"}}}
        )

    def test_legacy_positional_catalog(self):
        order, fks = {"t": ("a",)}, frozenset()
        schema = type(SCHEMA)({"t"}, {"t": {"a"}}, {}, [], {}, 0, (), {}, order, fks)
        self.assertIs(schema.column_order, order)
        self.assertIs(schema.single_column_fks, fks)
        self.assertEqual(schema.nullable_keys, {})

    def test_unique_keys(self):
        known, nullable, unused = unique_keys(
            [
                ("t", "PRIMARY", "ID", "", None),
                ("t", "both", "a", "", None),
                ("t", "both", "B", "YES", None),
                ("t", "part", "name", "", 3),
                ("t", "mixed", "a", "", None),
                ("t", "mixed", "name", "", "3"),
                ("t", "expr", None, "YES", None),
                ("v", "two", "a", "", None),
                ("v", "two", "b", "", None),
                ("v", "short", "c", "", 2),
                ("e", "expr", None, "", None),
            ]
        )
        self.assertEqual(known, {"v": [{"a", "b"}]})
        self.assertEqual(nullable, {"t": [({"id"}, set()), ({"a", "b"}, {"b"})], "e": []})
        self.assertEqual(unused, {"t": {"part", "mixed", "expr"}, "v": {"short"}, "e": {"expr"}})

    def test_generated_columns(self):
        rows = [
            ("t", "X", "(`B` + 1)"),
            ("t", "q", "concat(`x``y`,_utf8mb4\\'`c`\\')"),
            ("t", "one", "7"),
            ("t", "bare", "(b + 1)"),
            ("view", "x", "`b`"),
        ]
        self.assertEqual(
            generated_columns(rows, {"t": ["a", "b", "c", "x`y", "X"]}),
            {"t": {"x": {"b"}, "q": {"x`y", "c"}, "one": set(), "bare": {"b"}}},
        )

    def test_no_new_grant_or_report(self):
        """The keys of a table that is not fully known only withhold reports."""
        for edge in ((("t", "k"), ("u", "k")), (("u", "m"), ("p", "a`b"))):
            schema = replace(SCHEMA, foreign_keys=[edge], single_column_fks=frozenset([edge]))
            self.assertFalse(schema.supports_fk(edge))
        for sql in (
            "SELECT t.b, COUNT(*) FROM t WHERE (t.k = 1 OR t.x > 1)",
            "SELECT t.b, COUNT(*) FROM t JOIN z ON z.i + 1 = 2",
        ):
            self.assertTrue(implicit.diagnosed(sql, KNOWN), sql)
            self.assertEqual(implicit.diagnosed(sql, SCHEMA), "", sql)


class Observed(unittest.TestCase):
    def test_recorded_statements(self):
        extra = 0
        for line in FIXTURE.read_text(encoding="utf8").splitlines():
            code, sql = line.split("\t")
            found = diagnosed(sql, SCHEMA)
            if code == "1055":
                self.assertTrue(found, sql)
            else:
                extra += found
        self.assertLessEqual(extra, 17)

    def test_implicit_groups(self):
        """If g counted as known, no report on it would contradict MySQL."""
        catalog, seen = implicit.schema(full=True), 0
        for line in implicit.FIXTURE.read_text(encoding="utf8").splitlines():
            code, sql = line.split("\t")
            if implicit.diagnosed(sql, catalog):
                self.assertEqual(code, "1140", sql)
                seen += "FROM g" in sql
        self.assertGreater(seen, 100)

    def test_implicit_groups_of_a_join(self):
        for sql in IMPLICIT_ACCEPTED:
            self.assertEqual(implicit.diagnosed(sql, KNOWN), "", sql)
        for sql in IMPLICIT_REJECTED:
            self.assertTrue(implicit.diagnosed(sql, KNOWN), sql)

    def check(self, reported, statements):
        for sql in statements:
            with self.subTest(sql=sql):
                self.assertEqual(diagnosed(sql, SCHEMA), reported)

    def test_filters_that_reject_null(self):
        query = "SELECT t.b FROM t WHERE {} GROUP BY t.c"
        self.check(
            False,
            [
                query.format(c)
                for c in (
                    "t.c > 0",
                    "t.c IS NOT NULL",
                    "NOT t.c IS NULL",
                    "t.c LIKE '1%'",
                    "t.c NOT LIKE '1%'",
                    "t.c REGEXP '1'",
                    "t.c",
                    "NOT t.c",
                    "t.c IS TRUE",
                    "t.c IS FALSE",
                    "(t.c > 1) IS TRUE",
                    "t.c IN (1, 2)",
                    "t.c NOT IN (1, 2)",
                    "t.c BETWEEN 1 AND 2",
                    "t.c NOT BETWEEN 1 AND 2",
                    "3 BETWEEN t.c AND 4",
                    "t.c IN (SELECT m FROM u)",
                    "t.c = (SELECT MAX(m) FROM u)",
                    "NOT (t.c = 1 OR t.k = 1)",
                    "t.k = 1 AND t.c <> t.k",
                    "t.c = RAND()",
                )
            ],
        )
        self.check(
            True,
            [
                query.format(c)
                for c in (
                    "t.b > 0",
                    "t.c IS NULL",
                    "t.c <=> 1",
                    "t.c + 1 > 0",
                    "COALESCE(t.c, 1) = 1",
                    "(t.c = 1 OR t.k = 1)",
                    "NOT (t.c = 1 AND t.k = 1)",
                    "t.c IS NOT TRUE",
                    "(t.c > 1) = 1",
                    "1 IN (t.c, 2)",
                    "t.c > ALL (SELECT m FROM u)",
                    "t.c NOT IN (SELECT m FROM u)",
                    "t.c XOR t.k",
                )
            ],
        )
        # Accepted by MySQL, but NOT BETWEEN with a NULL bound can be TRUE.
        self.check(True, [query.format("t.k NOT BETWEEN t.c AND 3")])

    def test_filters_of_a_join(self):
        self.check(
            False,
            [
                f"SELECT n.b FROM {j} GROUP BY n.u"
                for j in (
                    "z JOIN n ON n.u = z.i",
                    "z LEFT JOIN n ON n.u = z.i",
                    "n RIGHT JOIN z ON n.u > z.i",
                    "z LEFT JOIN n ON n.a = z.i JOIN t ON t.b = n.u",
                    "z LEFT JOIN n ON n.a = z.i WHERE n.u > 0",
                    "z JOIN n ON n.u > 0 LEFT JOIN t ON t.b = n.a",
                    "(SELECT i AS u FROM z) z LEFT JOIN n USING (u)",
                )
            ],
        )
        self.check(
            True,
            [
                f"SELECT n.b FROM {j} GROUP BY n.u"
                for j in (
                    "z JOIN n ON n.a = z.i",
                    "n LEFT JOIN z ON n.u = z.i",
                    "z RIGHT JOIN n ON n.u > z.i",
                    "z LEFT JOIN n ON n.a = z.i LEFT JOIN t ON t.b = n.u",
                    "(SELECT i AS u FROM z) z RIGHT JOIN n USING (u)",
                )
            ],
        )
        self.check(True, ["SELECT n.b FROM n GROUP BY n.u HAVING n.u > 0"])
        # Every nullable part needs a filter.
        self.check(
            False,
            [
                "SELECT w.z FROM w WHERE w.i > 0 GROUP BY w.i, w.j",
                "SELECT w.id FROM w WHERE w.i = 1 GROUP BY w.j",
            ],
        )
        self.check(
            True,
            [
                "SELECT w.id FROM w GROUP BY w.i, w.j",
                "SELECT w.id FROM w WHERE w.i > 1 GROUP BY w.j",
            ],
        )
        # The row exists if each side of OR rejects some column of it.
        self.check(
            False,
            ["SELECT z.i FROM z LEFT JOIN t ON t.a = z.i WHERE (t.b = 1 OR t.k = 2) GROUP BY t.a"],
        )
        self.check(
            True,
            ["SELECT z.i FROM z LEFT JOIN t ON t.a = z.i WHERE (t.b = 1 OR z.i = 2) GROUP BY t.a"],
        )

    def test_nullable_keys_of_derived_tables(self):
        self.check(
            False,
            [
                "SELECT q.b FROM (SELECT u, b FROM n) q WHERE q.u > 0 GROUP BY q.u",
                "SELECT q.b FROM (SELECT u, b FROM n WHERE u > 0) q GROUP BY q.u",
                "SELECT q.b FROM (SELECT u, b FROM n WHERE u > 0 LIMIT 3) q GROUP BY q.u",
                "SELECT q.y FROM z LEFT JOIN (SELECT u, COALESCE(b, 0) AS y FROM n) q ON q.u = z.i GROUP BY q.u",
                "SELECT p.b FROM (SELECT q.u, q.b FROM (SELECT u, b FROM n) q) p WHERE p.u = 2 OR p.u = 3 AND p.u > 1 GROUP BY p.u, p.b",
                "SELECT q.b FROM (SELECT i, b FROM (SELECT i, j, id AS b FROM w) p WHERE j = 1) q WHERE q.i > 0 GROUP BY q.i",
                "SELECT q.b FROM (SELECT n.u, n.b FROM z LEFT JOIN n ON n.a = z.i) q WHERE q.u > 0 GROUP BY q.u",
                "SELECT q.n FROM z LEFT JOIN (SELECT k, n FROM u WHERE k = 1) q ON z.i > 1 GROUP BY q.k",
                "SELECT q.b, COUNT(*) FROM (SELECT u, b FROM n) q WHERE q.u = 1 GROUP BY q.u",
            ],
        )
        self.check(
            True,
            [
                "SELECT q.b FROM (SELECT u, b FROM n) q GROUP BY q.u",
                "SELECT q.b FROM (SELECT u, b FROM n LIMIT 3) q WHERE q.u > 0 GROUP BY q.u",
                "SELECT q.b FROM (SELECT DISTINCT u, b FROM n) q WHERE q.u > 0 GROUP BY q.u",
                "SELECT q.b FROM (SELECT u + 1 AS u, b FROM n) q WHERE q.u > 0 GROUP BY q.u",
                "SELECT q.b FROM (SELECT j AS u, z AS b FROM w WHERE i > 1) q WHERE q.u > 0 GROUP BY q.u",
            ],
        )

    def test_generated_columns(self):
        self.check(
            False,
            [
                "SELECT t.x FROM t GROUP BY t.b",
                "SELECT w.l FROM w GROUP BY w.i",
                "SELECT u.v FROM u GROUP BY u.k, u.n",
                "SELECT z.i FROM t JOIN z ON z.i = t.x GROUP BY t.b",
                "SELECT n.b FROM t LEFT JOIN n ON n.u = t.x GROUP BY t.b",
                "SELECT t.x FROM z LEFT JOIN t ON t.b = z.i GROUP BY t.a",
                "SELECT q.x FROM (SELECT b, x FROM t) q GROUP BY q.b",
                "SELECT q.x FROM (SELECT b, x FROM t LIMIT 3) q GROUP BY q.b",
                "SELECT q.y FROM (SELECT b, x + 1 AS y FROM t) q GROUP BY q.b",
                "SELECT q.l FROM (SELECT i, l FROM w LIMIT 3) q GROUP BY q.i",
                "SELECT q.l FROM (SELECT i, l FROM w) q JOIN z GROUP BY z.i",
                "SELECT q.b FROM (SELECT b, x FROM t WHERE x = 1) q GROUP BY q.b",
            ],
        )
        self.check(
            True,
            [
                "SELECT t.b FROM t GROUP BY t.x",
                "SELECT t.x FROM t GROUP BY t.b + 1",
                "SELECT u.v FROM u GROUP BY u.k",
                "SELECT t.b FROM t WHERE t.x = 1 GROUP BY t.k",
                "SELECT q.l FROM (SELECT i, l FROM w LIMIT 3) q JOIN z GROUP BY z.i",
                "WITH e AS (SELECT m, n FROM u) SELECT q.l FROM (SELECT i, l, (SELECT MAX(m) FROM e WHERE n = w.i) AS v FROM w) q "
                "JOIN z GROUP BY z.i",
                # The rows that the join adds have NULL in x whatever b means.
                "SELECT t.x FROM z LEFT JOIN t ON t.b = z.i GROUP BY t.b",
                "SELECT w.l FROM z LEFT JOIN w ON w.i = z.i GROUP BY w.i",
                "SELECT q.v FROM z LEFT JOIN (SELECT id, i, j, z AS v FROM w) q ON q.j = z.i GROUP BY q.i, q.j",
            ],
        )

    def test_names_in_strings_count_as_read(self):
        """MySQL accepts this. The catalog also lists a name from the string."""
        self.check(True, ["SELECT p.e FROM p GROUP BY p.s"])

    def test_generated_column_does_not_lead_to_a_key(self):
        """u.y is unique and read from u.m. MySQL stops at u.y."""
        self.check(
            False,
            [
                "SELECT u.y FROM u WHERE u.y > 0 GROUP BY u.m",
                "SELECT u.n FROM u WHERE u.y > 0 GROUP BY u.y",
                "SELECT z.i FROM u JOIN z ON z.i = u.y GROUP BY u.m",
                "SELECT q.s FROM (SELECT b, x, SUM(k) AS s FROM t GROUP BY b, x) q GROUP BY q.b, q.x",
                "SELECT q.x FROM (SELECT b, x, SUM(k) AS s FROM t GROUP BY b, x) q GROUP BY q.b",
            ],
        )
        self.check(
            True,
            [
                "SELECT u.n FROM u WHERE u.y > 0 GROUP BY u.m",
                "SELECT q.n FROM (SELECT m, y, n FROM u) q WHERE q.y > 0 GROUP BY q.m",
                "SELECT q.n FROM (SELECT m, y, n FROM u WHERE y > 0 LIMIT 3) q GROUP BY q.m",
                "SELECT q.s FROM (SELECT b, x, SUM(k) AS s FROM t GROUP BY b, x) q GROUP BY q.b",
            ],
        )

    def test_prefix_and_expression_keys(self):
        """MySQL uses the invisible key, not a prefix or an expression."""
        self.check(
            False,
            [
                "SELECT p.s FROM p GROUP BY p.`a``b`",
                "SELECT p.e FROM p WHERE p.`x``d``` > 0 GROUP BY p.`a``b`, p.`x``d```",
            ],
        )
        self.check(
            True,
            [
                "SELECT p.`a``b` FROM p WHERE p.s > '' GROUP BY p.s",
                "SELECT p.s FROM p GROUP BY p.`a``b` + 1",
            ],
        )


class Published(unittest.TestCase):
    """The right column repair used to be held back by the grouping report."""

    def test_correct_repair_is_returned(self):
        schema = replace(SCHEMA, types={(t, c): "int" for t, cs in COLUMNS.items() for c in cs})

        class Engine:
            def execute(self, sql):
                return (
                    (
                        None,
                        "Error executing SQL: 1054 (42S22): Unknown column 't.zz' in 'field list'",
                    )
                    if "zz" in sql
                    else ([(1, 1)], None)
                )

        for sql in (
            "SELECT t.b, SUM(t.zz) FROM t WHERE t.c > 0 GROUP BY t.c",
            "SELECT t.x, SUM(t.zz) FROM t GROUP BY t.b",
        ):
            fixed, engine = sql.replace("zz", "k"), Engine()

            class Model:
                def fix_sql(self, **_):
                    return fixed

            error = engine.execute(sql)[1]
            with self.subTest(sql=sql), redirect_stdout(io.StringIO()):
                loop = RepairOrchestrator(
                    engine,
                    "mysql",
                    llm_client=Model(),
                    dialect_config=load_dialect_config("mysql", profile="beaver"),
                )
                context = RepairContext("q", sql, "psf", schema, execution_error=error)
                final, _ = verified_output(
                    sql, error, loop.repair(context).current_sql, loop, engine
                )
                self.assertEqual(final, fixed)


if __name__ == "__main__":
    unittest.main()
