"""Offline regression cases for compare implicit group mysql."""

import random
from pathlib import Path

from postsqlfix.core.cqs import FormalSchema
from postsqlfix.core.sql_parser import parse_mysql_query
from postsqlfix.validation.mysql_blocks import block_issues

TESTS = Path(__file__).resolve().parent
FIXTURE = TESTS / "fixtures/mysql8028-implicit-group.tsv"
REFERENCE = TESTS / "fixtures/implicit-group.tsv"

DDL = """CREATE TABLE t(a INT NOT NULL PRIMARY KEY, b INT, c INT, k INT);
CREATE TABLE w(id INT NOT NULL PRIMARY KEY, i INT NOT NULL, j INT NOT NULL, h INT, UNIQUE(i, j));
CREATE TABLE v(p INT, q INT, s VARCHAR(9), d DATE);
CREATE TABLE g(a INT NOT NULL PRIMARY KEY, b INT, u INT, x INT AS (b + 1), UNIQUE(u));
CREATE TABLE x(p INT, q INT, s INT);"""
COLUMNS = {"t": "abck", "w": ("id", "i", "j", "h"), "v": "pqsd", "g": "abux", "x": "pqs"}
KEYS = {"t": ({"a"},), "w": ({"id"}, {"i", "j"}), "v": (), "g": ({"a"},), "x": ()}
RULES = {"only_full_group_by": True, "aggregate_context": True}
CONDITIONS = """{x} = 1|1 = {x}|{x} = -1|{x} = {y}|{x} = {y} + 0|{x} + 1 = 2|{x} <=> 1|{x} <=> {y}|{x} IS NULL
{x} IS NOT NULL|{x} IS TRUE|{x} > 1|1 < {x}|{x} <= 1|{x} >= 2|{x} <> 1|{x} != {y}|{x} > {y}|{x} > NULL|{x} > 1 + 1
{x} IN (1)|{x} IN (1, 2)|{x} IN (1, 1)|{x} NOT IN (1)|{x} NOT IN (1, 2)|{x} BETWEEN 0 AND 1|{x} BETWEEN 1 AND 1
NOT {x} BETWEEN 1 AND 2|{x} LIKE '1%'|{x} LIKE '1'|{x} NOT LIKE '1%'|{x} REGEXP '1'|{x}|NOT {x}|NOT NOT {x}
NOT {x} = 1|NOT {x} <> 1|NOT {x} > 1|NOT ({x} <> 1 OR {y} <> 1)|NOT ({x} > 1 AND {y} = 1)|NOT ({x} IS NOT NULL)
({x} = 1 OR {y} = 1)|({x} = 1 OR {x} = 1)|({x} = 1 OR FALSE)|({x} = 1 OR 1 = 0)|({x} = 1 OR NULL)|({x} = 1 OR {x} = 2)
({x} > 1 OR {y} < 1)|({x} IS NULL OR {y} > 1)|({x} = 1 AND {y} = 1 OR {x} = 1 AND {y} = 2)|({x} = 1 OR {x} = 1 AND {y} = 1)
ABS({x}) = 1|1 = COALESCE({x}, 1)|IFNULL({x}, 0) > 1|CASE WHEN {x} > 1 THEN 1 ELSE 0 END = 1|({x} = 1) = 1|({x} = 1) = TRUE
({x}, {y}) = (1, 2)|({x}, {y}) IN ((1, 2))|{x} = (SELECT MAX(p) FROM v)|{x} IN (SELECT p FROM v)
EXISTS (SELECT 1 FROM v WHERE v.p = {x})|{x} XOR {y}|1 = 1|TRUE|1 = 0|RAND() < 2|{x} = @z|{x} & 1 = 1|{x} = {x}
{x} = 1 + 1|{x} = NULL|LENGTH({x}) > 2|{x} IS NOT TRUE""".replace("\n", "|").split("|")
SHAPES = ["SELECT {c}, COUNT(*) FROM {t}{w}"] * 4 + [
    "SELECT MAX({o}), {c} + 1 AS e FROM {t}{w} ORDER BY {o}",
    "SELECT DISTINCT {c}, SUM({o}) FROM {t}{w} LIMIT 3",
    "SELECT {c} FROM {t}{w} HAVING COUNT({o}) > 1",
    "SELECT SUM({c}) OVER (), COUNT(*) FROM {t}{w}",
    "SELECT ANY_VALUE({c}), COUNT(*) FROM {t}{w}",
    "SELECT IF({c} > 1, MIN({o}), 2) FROM {t}{w}",
    "SELECT q.e FROM (SELECT {c} AS e, AVG({o}) FROM {t}{w}) q",
    "WITH q AS (SELECT {c} AS e, COUNT(*) FROM {t}{w}) SELECT q.e FROM q",
]


def schema(keys=KEYS, full=False):
    """full adds the nullable key and the generated column of g. The loader of
    beaver/run.py leaves such a table out of grouping_keys, so it gets no report."""
    columns = {t: set(cols) for t, cols in COLUMNS.items()}
    more = (
        {"nullable_keys": {"g": [({"u"}, {"u"})]}, "generated": {"g": {"x": {"b"}}}} if full else {}
    )
    return FormalSchema(set(columns), columns, {}, [], {}, grouping_keys=keys, **more)


def cases(count, seed):
    rng, seen = random.Random(seed), set()
    while len(seen) < count:
        table = rng.choice("tttwvggg")
        names = [f"{table}.{c}" for c in COLUMNS[table]]
        terms = [
            rng.choice(CONDITIONS).format(x=x, y=y)
            for x, y in (rng.sample(names, 2) for _ in range(rng.choice((0, 1, 1, 2, 2, 3))))
        ]
        column, other = rng.sample(names, 2)
        sql = rng.choice(SHAPES).format(
            c=column, o=other, t=table, w=" WHERE " + " AND ".join(terms) if terms else ""
        )
        if sql not in seen:
            seen.add(sql)
            yield sql


def rendered():
    """(key sets, WHERE conditions, expected bit for each of x.p, x.q and x.s)."""
    forms = {"l": "x.{} > 1", "h": "9 > x.{}", "n": "x.{} <> 5"}
    for line in REFERENCE.read_text(encoding="utf8").splitlines():
        keys, atoms, bits = line.split("\t")
        terms = []
        for kind, *cols in atoms.split():
            cols = ["pqs"[int(c)] for c in cols]
            terms.append(
                forms[kind].format(*cols)
                if kind != "r"
                else "x.{} + 1 = 2".format(*cols)
                if len(cols) == 1
                else "(x.{} = 1 OR x.{} = 1)".format(*cols)
            )
        keys = tuple({"pqs"[int(c)] for c in key} for key in keys.split() if key != "-")
        yield keys, " WHERE " + " AND ".join(terms) if terms else "", bits


def diagnosed(sql, catalog):
    kinds = {e.error_type for e in block_issues(parse_mysql_query(sql), RULES, catalog, sql)}
    return next((k for k in ("MYSQL_IMPLICIT_GROUP", "MYSQL_GROUP_INPUT") if k in kinds), "")
