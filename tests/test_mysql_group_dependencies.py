"""Check the grouping closure against evaluation on small random databases.

A column that the validator accepts next to GROUP BY must have one value per
group in every database that satisfies the declared keys. The converse is not
claimed: a reported column may still be constant (for example under IS NULL).
SQLite evaluates the rows. It is only used for joins, filters and grouping that
agree with MySQL.
"""

import itertools
import random
import sqlite3
import unittest

from sqlglot import exp

from postsqlfix.core.cqs import FormalSchema
from postsqlfix.core.sql_parser import parse_mysql_query
from postsqlfix.validation.bindings import scope_sources
from postsqlfix.validation.mysql_grouping import group_inputs, group_issues

COLUMNS = {"t": ("a", "b", "c", "k"), "u": ("k", "m", "n")}
FROM = (
    "t",
    "t JOIN u ON t.k = u.k",
    "t JOIN u ON t.b = u.m",
    "t JOIN u ON t.k > u.k",
    "t, u",
    "t LEFT JOIN u ON t.k = u.k",
    "t LEFT JOIN u ON t.k = u.k AND t.b = 1",
    "t LEFT JOIN u ON u.k = 1",
    "t LEFT JOIN u ON t.k = u.k AND u.m = t.b",
    "t LEFT JOIN u ON t.b = u.m AND u.k = 1",
    "t LEFT JOIN u ON t.k = u.k OR t.b = 1",
    "t LEFT JOIN u ON t.k = u.k AND u.m > t.b",
    "t RIGHT JOIN u ON t.k = u.k",
    "u LEFT JOIN t ON t.a = u.k",
    "t x JOIN t ON x.k = t.a",
    "t JOIN u ON t.k = u.k JOIN t x ON x.a = u.m",
    "(SELECT b, c, MAX(k) AS mk FROM t GROUP BY b, c) t",
    "(SELECT b, c FROM t WHERE c = 1) t",
    "(SELECT b, c + 1 AS d FROM t WHERE c = 1) t",
    "(SELECT b, MAX(c) AS c FROM t GROUP BY b, k) t",
    "t JOIN (SELECT k, m FROM u WHERE m = 1) u ON t.k = u.k",
    "t LEFT JOIN (SELECT k, MAX(m) AS m FROM u GROUP BY k) u ON t.k = u.k",
)
WHERE = (
    "",
    "t.b = 1",
    "1 = t.b",
    "t.b = 1 AND t.c > 0",
    "t.b = 1 OR t.c = 1",
    "t.b IN (1)",
    "t.b IN (0, 1)",
    "t.b <=> 1",
    "t.b IS NULL",
    "NOT t.b = 1",
    "NOT t.b IN (1)",
    "t.b = t.c",
    "t.b + 1 = 2",
    "t.b BETWEEN 0 AND 1",
    "t.c = (SELECT MAX(m) FROM u)",
    "(SELECT MIN(u.m) FROM u) = t.c",
    "EXISTS (SELECT 1 FROM u)",
    "NOT EXISTS (SELECT 1 FROM u WHERE u.m = 1)",
    "u.k = 1",
    "u.m = t.b",
)
GROUP = ("t.a", "t.b", "t.b, t.c", "t.k", "u.k", "u.m", "x.a", "t.a, u.k", "t.b + 1", "")


def databases(count):
    rng = random.Random(7)

    def value():
        return rng.choice((0, 1, 2, None))

    for _ in range(count):
        con = sqlite3.connect(":memory:")
        con.execute("CREATE TABLE t (a INT NOT NULL PRIMARY KEY, b INT, c INT, k INT)")
        con.execute("CREATE TABLE u (k INT NOT NULL PRIMARY KEY, m INT, n INT)")
        con.executemany(
            "INSERT INTO t VALUES (?,?,?,?)",
            [(a, value(), value(), value()) for a in rng.sample(range(4), 4)],
        )
        con.executemany(
            "INSERT INTO u VALUES (?,?,?)", [(k, value(), value()) for k in rng.sample(range(3), 2)]
        )
        yield con


class GroupDependencies(unittest.TestCase):
    def setUp(self):
        self.schema = FormalSchema(
            set(COLUMNS),
            {t: set(c) for t, c in COLUMNS.items()},
            {"t": {"a"}, "u": {"k"}},
            [],
            {},
            grouping_keys={"t": ({"a"},), "u": ({"k"},)},
        )
        self.dbs = list(databases(16))
        self.addCleanup(lambda: [c.close() for c in self.dbs])

    def blocks(self):
        for source, where, group in itertools.product(FROM, WHERE, GROUP):
            sql = (
                "SELECT 1 FROM "
                + source
                + (f" WHERE {where}" if where else "")
                + (f" GROUP BY {group}" if group else "")
            )
            query = parse_mysql_query(sql)
            scopes, error = scope_sources(query, 0)
            self.assertIsNone(error)
            sources = next(s for scope, s in scopes.items() if scope.expression is query)
            refs = [
                (r, c)
                for r, s in sources.items()
                for c in (
                    COLUMNS[s.name] if isinstance(s, exp.Table) else s.expression.named_selects
                )
            ]
            own = [c for c in query.find_all(exp.Column) if c.find_ancestor(exp.Select) is query]
            if any((c.table, c.name) not in refs for c in own):
                continue
            query.set("expressions", [exp.column(c, table=r) for r, c in refs])
            scopes, _ = scope_sources(query, 0)
            scope, sources = next((k, s) for k, s in scopes.items() if k.expression is query)
            yield sql, query, scope, sources, refs

    def varying(self, query, refs):
        """Columns that take two values, or a value and NULL, in one group."""
        probe = query.copy()
        probe.set(
            "expressions",
            [exp.Count(this=exp.Star())]
            + [
                f(exp.column(c, table=r))
                for r, c in refs
                for f in (
                    lambda x: exp.Count(this=x),
                    lambda x: exp.Count(this=exp.Distinct(expressions=[x])),
                )
            ],
        )
        sql, found = probe.sql(dialect="sqlite"), set()
        for con in self.dbs:
            for size, *rest in con.execute(sql):
                for i, ref in enumerate(refs):
                    present, distinct = rest[2 * i : 2 * i + 2]
                    if distinct > 1 or 0 < present < size:
                        found.add(ref)
        return found

    def test_accepted_columns_have_one_value_per_group(self):
        accepted = rejected = 0
        for sql, query, scope, sources, refs in self.blocks():
            varying = self.varying(query, refs)
            deps = group_inputs(query, self.schema, sources=sources)
            known = {(r, c) for r, c in refs if deps and deps[0](exp.column(c, table=r)) in deps[1]}
            self.assertFalse(known & varying, sql)
            if query.args.get("group"):
                reported = {
                    (e.context["table"], e.context["column"])
                    for e in group_issues(scope, sources, self.schema)
                }
                self.assertLessEqual(varying, reported, sql)
                accepted += len(refs) - len(reported)
                rejected += len(varying)
        self.assertGreater(accepted, 1000)
        self.assertGreater(rejected, 1000)


if __name__ == "__main__":
    unittest.main()
