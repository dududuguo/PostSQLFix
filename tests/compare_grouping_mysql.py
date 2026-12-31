"""Offline regression cases for compare grouping mysql."""

import random
from pathlib import Path

from postsqlfix.core.cqs import FormalSchema
from postsqlfix.core.sql_parser import parse_mysql_query
from postsqlfix.validation.bindings import scope_sources
from postsqlfix.validation.mysql_grouping import group_issues

TESTS = Path(__file__).resolve().parent
FIXTURE = TESTS / "fixtures/mysql8028-grouping.tsv"
REFERENCE = TESTS / "fixtures/output-dependencies.tsv"
DERIVED_FIXTURE = TESTS / "fixtures/mysql8028-derived-grouping.tsv"

DDL = """CREATE TABLE t(a INT NOT NULL PRIMARY KEY, b INT, c INT, k INT);
CREATE TABLE u(k INT NOT NULL PRIMARY KEY, m INT, n INT);
CREATE TABLE w(id INT NOT NULL PRIMARY KEY, i INT NOT NULL, j INT NOT NULL, UNIQUE(i, j));"""
COLUMNS = {"t": {"a", "b", "c", "k"}, "u": {"k", "m", "n"}, "w": {"id", "i", "j"}}
SCHEMA = FormalSchema(
    set(COLUMNS),
    COLUMNS,
    {"t": {"a"}, "u": {"k"}, "w": {"id"}},
    [],
    {},
    grouping_keys={"t": ({"a"},), "u": ({"k"},), "w": ({"id"}, {"i", "j"})},
)
KEY = {"t": "t.a", "u": "u.k", "w": "w.id"}
SOURCES = {
    "t": [("t", "a b c k")] * 5
    + [
        ("(SELECT DISTINCT b, k, 1 AS c FROM t WHERE b = 1) t", "b k c"),
        ("(SELECT 1 AS k, 2 AS b) t", "k b"),
        ("(SELECT a, b, c, k FROM t WHERE b = 1) t", "a b c k"),
        ("(SELECT b, k, MAX(c) AS c FROM t GROUP BY b, k) t", "b k c"),
        ("(SELECT t.a, t.b, x.m AS c, x.k FROM t JOIN u x ON x.k = t.k) t", "a b c k"),
        ("(SELECT DISTINCT b, k FROM t WHERE c = 2) t", "b k"),
    ],
    "u": [("u", "k m n")] * 5
    + [
        ("(SELECT MAX(k) AS k, m, 3 AS n FROM u WHERE m = 1) u", "k m n"),
        ("(SELECT k, m FROM u WHERE m = 1 LIMIT 2) u", "k m"),
        ("(SELECT k, m FROM u WHERE m = 1) u", "k m"),
        ("(SELECT m, SUM(n) AS n FROM u GROUP BY m) u", "m n"),
        ("(SELECT k + 0 AS k, m, n FROM u WHERE n = 1) u", "k m n"),
        ("(SELECT x.k, x.m, t.b AS n FROM u x LEFT JOIN t ON t.a = x.m) u", "k m n"),
    ],
    "w": [("w", "id i j")] * 5
    + [
        ("(SELECT ROW_NUMBER() OVER (ORDER BY i) AS id, i, j FROM w WHERE j = 1) w", "id i j"),
        ("(SELECT id, i, j FROM w WHERE i = 1) w", "id i j"),
        ("(SELECT i, j FROM w LIMIT 5) w", "i j"),
        ("(SELECT i, COUNT(*) AS j FROM w GROUP BY i) w", "i j"),
    ],
}
# Derived tables whose outputs are computed, grouped, nested or materialised.
DERIVED = {
    "t": [("t", "a b c k")] * 2
    + [
        (f"({q}) t", cols)
        for q, cols in (
            ("SELECT a, b + 1 AS b, c, k FROM t", "a b c k"),
            ("SELECT a, COALESCE(b, 0) AS b, UPPER(c) AS c, k FROM t WHERE k = 1", "a b c k"),
            ("SELECT b, c, b + c AS k FROM t", "b c k"),
            ("SELECT b, b * 2 AS c, k FROM t WHERE k = b", "b c k"),
            ("SELECT a, SUM(c) OVER (PARTITION BY b) AS b, k FROM t", "a b k"),
            ("SELECT a, (SELECT MAX(m) FROM u) AS b, c FROM t", "a b c"),
            ("SELECT b, c, SUM(k) AS k FROM t WHERE c = 1 GROUP BY b, c", "b c k"),
            ("SELECT a, b, MAX(c) AS c FROM t GROUP BY a, b", "a b c"),
            ("SELECT b + 1 AS b, SUM(c) AS c FROM t GROUP BY b + 1", "b c"),
            ("SELECT b, b + 1 AS c, SUM(k) AS k FROM t GROUP BY b, b + 1", "b c k"),
            ("SELECT b, k AS c, COUNT(*) AS k FROM t GROUP BY 1, 2", "b c k"),
            (
                "SELECT q.b, q.k, SUM(q.c) AS c FROM (SELECT b, c, k + 1 AS k FROM t) q GROUP BY q.b, q.k",
                "b k c",
            ),
            (
                "SELECT q.a, q.b + 1 AS b, q.c FROM (SELECT a, b - 1 AS b, c FROM t WHERE c = 2) q",
                "a b c",
            ),
            ("SELECT DISTINCT b, b + 1 AS c, k FROM t WHERE k = 1", "b c k"),
            ("SELECT a, b + 1 AS b, 2 AS c FROM t HAVING a > 1", "a b c"),
            ("SELECT t.a, x.m + 1 AS b, x.k FROM t LEFT JOIN u x ON x.k = t.k", "a b k"),
            ("SELECT b, c, RANK() OVER (ORDER BY b) AS k FROM t", "b c k"),
            ("SELECT b, c, SUM(b) OVER (PARTITION BY c ORDER BY k) AS k FROM t", "b c k"),
            (
                "SELECT b, k, COUNT(*) OVER (PARTITION BY b ORDER BY k ROWS UNBOUNDED PRECEDING) AS c FROM t",
                "b k c",
            ),
            ("SELECT b, 1 AS c, COALESCE(k, 0) AS k FROM t", "b c k"),
            ("SELECT DISTINCT b, 1 AS c, COALESCE(k, 0) AS k FROM t", "b c k"),
            (
                "SELECT t.a, x.l AS b, x.k AS c FROM t LEFT JOIN (SELECT k, m, 1 AS l FROM u) x ON x.m = t.k",
                "a b c",
            ),
            ("SELECT b, (SELECT MAX(m) FROM u WHERE n = b) AS c, k FROM t WHERE k = 2", "b c k"),
            ("SELECT a, b, c FROM t UNION SELECT k, m, n FROM u", "a b c"),
        )
    ],
    "u": [("u", "k m n")] * 2
    + [
        (f"({q}) u", cols)
        for q, cols in (
            ("SELECT k, m + 1 AS m, CASE WHEN n > 1 THEN 1 ELSE 0 END AS n FROM u", "k m n"),
            ("SELECT m AS k, m + n AS m, n FROM u", "k m n"),
            ("SELECT m AS k, -m AS m FROM u WHERE n = 1", "k m"),
            ("SELECT k, MAX(m) AS m, COUNT(*) AS n FROM u GROUP BY k HAVING COUNT(*) > 0", "k m n"),
            ("SELECT m AS k, COUNT(*) AS m, 1 AS n FROM u GROUP BY m", "k m n"),
            ("SELECT m, n, SUM(k) AS k FROM u WHERE n = m GROUP BY m, n", "m n k"),
            (
                "SELECT q.k, q.m, q.m + 1 AS n FROM (SELECT m AS k, SUM(n) AS m FROM u GROUP BY m) q",
                "k m n",
            ),
            ("SELECT k, m + 1 AS m, n FROM u LIMIT 3", "k m n"),
            (
                "SELECT m, COUNT(*) AS k, DENSE_RANK() OVER (ORDER BY m) AS n FROM u GROUP BY m",
                "k m n",
            ),
            (
                "SELECT q.k, q.n, q.m + 1 AS m FROM (SELECT k, n, (SELECT COUNT(*) FROM w) AS m FROM u) q",
                "k m n",
            ),
            ("SELECT SUM(k) AS k, COUNT(*) AS m FROM u", "k m"),
        )
    ],
    "w": [("w", "id i j")] * 2
    + [
        (f"({q}) w", cols)
        for q, cols in (
            ("SELECT i, id FROM w WHERE j = 1", "id i"),
            ("SELECT i, j, id + 1 AS id FROM w", "id i j"),
            ("SELECT DISTINCT i, id FROM w WHERE j = 1", "id i"),
            ("SELECT i, j + 1 AS j, id FROM w", "id i j"),
            ("SELECT i, SUM(id) AS id, j FROM w GROUP BY i, j", "id i j"),
            ("SELECT i, ROW_NUMBER() OVER (ORDER BY id) AS j FROM w", "i j"),
            ("SELECT id, i, COUNT(*) OVER () AS j FROM w", "id i j"),
        )
    ],
}


def condition(rng, cols, role, where=False):
    old = [c for c in cols if c[0] != role] or cols
    new = [c for c in cols if c[0] == role] or cols
    a, b, c, d = rng.choice(new), rng.choice(old), rng.choice(cols), rng.choice(cols)
    if not where and KEY[role] in new and rng.random() < 0.35:
        a = KEY[role]
    return rng.choice(
        [f"{a} = {b}"] * 6
        + [
            f"{a} = 1",
            f"{a} IN (1)",
            f"{b} = 1",
            f"{c} = -1",
            f"{c} = TRUE",
            f"{d} = 1 + 1",
            f"{a} > {b}",
            f"{c} <> {d}",
            f"{c} + {d} > 1",
            f"{c} LIKE '1%'",
            f"{c} BETWEEN 0 AND 1",
            f"{c} IN (1, 2)",
            f"{c} IS NOT NULL",
            f"{c} IS NULL",
            f"{a} = {b} + 0",
            f"{c} <=> {d}",
            f"({a} = {b} OR {c} = 1)",
            f"NOT {c} IN (1)",
            f"NOT {c} = 2",
            f"NOT {c} BETWEEN 5 AND 6",
            f"COALESCE({c}, 1) = 1",
            f"ABS({c}) = 1",
            "RAND() < 2",
        ]
    )


def cases(count, seed, sources=SOURCES):
    """Yield one statement for each ungrouped column of a random query block."""
    rng, seen = random.Random(seed), set()
    while count > 0:
        order = rng.sample("tuw", rng.choice((2, 2, 3, 3, 3)))
        cols, body = [], ""
        for role in order:
            source, names = rng.choice(sources[role])
            cols += [f"{role}.{n}" for n in names.split()]
            if body:
                on = " AND ".join(condition(rng, cols, role) for _ in range(rng.choice((1, 1, 2))))
                kind = rng.choice(("JOIN", "LEFT JOIN", "LEFT JOIN", "RIGHT JOIN"))
                if role != "w" and {"t.k", "u.k"} <= set(cols) and rng.random() < 0.25:
                    on = ""
                body += f" {kind} {source} " + (f"ON {on}" if on else "USING (k)")
            else:
                body = source
        terms = [
            condition(rng, cols, rng.choice(order), True)
            for _ in range(rng.choice((0, 0, 1, 1, 2)))
        ]
        body += " WHERE " + " AND ".join(terms) if terms else ""
        keys = rng.sample(cols, rng.choice((1, 1, 1, 2)))
        if body in seen:
            continue
        seen.add(body)
        for col in cols:
            if col not in keys:
                count -= 1
                names = [k[2:] if k[1:] == ".k" and "USING" in body else k for k in keys]
                yield f"SELECT {col} FROM {body} GROUP BY {', '.join(names)}"


def rendered():
    """Return the derived table, its columns, and the expected dependency digits."""
    items = {
        "a": "a",
        "b": "b",
        "c": "c",
        "succ": "b + 1 AS s",
        "coalesce": "COALESCE(b, 0) AS n",
        "sum": "b + c AS p",
        "window": "SUM(b) OVER (PARTITION BY c) AS w",
        "agg": "SUM(k) AS g",
        "one": "1 AS l",
        "total": "COUNT(*) OVER () AS t",
        "rank": "RANK() OVER (ORDER BY b) AS r",
        "sub": "(SELECT MAX(m) FROM u) AS u",
        "corr": "(SELECT MAX(m) FROM u WHERE n = b) AS v",
    }
    for line in REFERENCE.read_text(encoding="utf8").splitlines():
        where, mode, outs, digits = line.split("\t")
        mode, *keys = mode.split()
        picked = [items[o] for o in outs.split()]
        sql = (
            f"SELECT {'DISTINCT ' * (mode == 'distinct')}{', '.join(picked)} FROM t"
            + ("", " WHERE c = 1", " WHERE c = b")[int(where)]
            + (f" GROUP BY {', '.join(items[k].split(' AS ')[0] for k in keys)}" if keys else "")
        )
        yield sql, [p.split()[-1] for p in picked], digits.split()


def reference_cases():
    """Each decision alone, and on the nullable side where only grade 3 holds."""
    for sql, cols, digits in rendered():
        sides = [[c] for c in cols] + [[x for x in cols if x != c] for c in cols]
        for side, row in zip(sides, digits):
            keys = ", ".join(f"q.{c}" for c in side)
            for col, digit in zip(cols, row):
                if digit != "-":
                    yield f"SELECT q.{col} FROM ({sql}) q GROUP BY {keys}", digit != "0"
                    yield (
                        f"SELECT q.{col} FROM w LEFT JOIN ({sql}) q ON w.i > 1 GROUP BY {keys}",
                        digit == "3",
                    )


def diagnosed(sql, schema=SCHEMA):
    tree = parse_mysql_query(sql)
    sources, error = scope_sources(tree)
    if error:
        raise AssertionError((error.message, sql))
    scope = next(s for s in sources if s.expression is tree)
    return bool(list(group_issues(scope, sources[scope], schema)))
