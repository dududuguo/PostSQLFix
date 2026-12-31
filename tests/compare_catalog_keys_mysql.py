"""Offline regression cases for compare catalog keys mysql."""

from dataclasses import replace
from pathlib import Path

from postsqlfix.analysis.mysql_catalog import GENERATED, UNIQUE, generated_columns, unique_keys
from postsqlfix.core.cqs import FormalSchema

TESTS = Path(__file__).resolve().parent
FIXTURE = TESTS / "fixtures/mysql8028-catalog-keys.tsv"
REFERENCE = TESTS / "fixtures/catalog-keys.tsv"

DDL = """CREATE TABLE t(a INT NOT NULL PRIMARY KEY, b INT, c INT, k INT, x INT AS (b + 1), UNIQUE KEY tc (c));
CREATE TABLE u(k INT, m INT NOT NULL, n INT, y INT AS (m * 2) STORED UNIQUE, v INT AS (k + n), UNIQUE KEY uk (k));
CREATE TABLE w(id INT NOT NULL PRIMARY KEY, i INT, j INT NOT NULL, z INT AS (COALESCE(i, 0) + j), l INT AS (7),
  UNIQUE KEY wij (i, j));
CREATE TABLE z(i INT);
CREATE TABLE n(a INT, u INT, b INT, x INT AS (b + 1), UNIQUE KEY nu (u));
CREATE TABLE p(`a``b` INT NOT NULL, `x``d``` INT, s VARCHAR(20), e VARCHAR(40) AS (CONCAT(s, 'x`a``b`')),
  UNIQUE KEY p1 (s(3)), UNIQUE KEY p2 ((`a``b` + 1)), UNIQUE KEY p3 (`a``b`, s(2)), UNIQUE KEY p4 (`a``b`) INVISIBLE,
  UNIQUE KEY p5 (`x``d```, `a``b`));"""
COLUMNS = {
    "t": "a b c k x",
    "u": "k m n y v",
    "w": "id i j z l",
    "z": "i",
    "n": "a u b x",
    "p": "a`b x`d` s e",
}
COLUMNS = {table: set(names.split()) for table, names in COLUMNS.items()}
SCHEMA = FormalSchema(
    set(COLUMNS),
    COLUMNS,
    {"t": {"a"}, "w": {"id"}},
    [],
    {},
    grouping_keys={"z": []},
    unused_indexes={"p": {"p1", "p2", "p3"}},
    nullable_keys={
        "t": [({"a"}, set()), ({"c"}, {"c"})],
        "u": [({"k"}, {"k"}), ({"y"}, {"y"})],
        "w": [({"id"}, set()), ({"i", "j"}, {"i"})],
        "n": [({"u"}, {"u"})],
        "p": [({"a`b"}, set()), ({"x`d`", "a`b"}, {"x`d`"})],
    },
    # The quoted name in the string of p.e counts as read.
    generated={
        "t": {"x": {"b"}},
        "u": {"y": {"m"}, "v": {"k", "n"}},
        "w": {"z": {"i", "j"}, "l": set()},
        "n": {"x": {"b"}},
        "p": {"e": {"s", "a`b"}},
    },
)
# The same catalog with every table marked as known, which allows 1140 reports.
KNOWN = replace(SCHEMA, grouping_keys={table: [] for table in COLUMNS})
SOURCES = {
    "t": [("t", "a b c k x")] * 4
    + [
        (f"({q}) t", cols)
        for q, cols in (
            ("SELECT b, c, x FROM t", "b c x"),
            ("SELECT c, COALESCE(b, 0) AS b, k FROM t", "b c k"),
            ("SELECT c, b, x + 1 AS k FROM t WHERE c > 0", "b c k"),
            ("SELECT b, c, x FROM t LIMIT 3", "b c x"),
            ("SELECT b, x, SUM(k) AS c FROM t GROUP BY b, x", "b c x"),
            ("SELECT DISTINCT b, x, k FROM t", "b k x"),
            ("SELECT c, b, SUM(k) AS k FROM t WHERE c IS NOT NULL GROUP BY c, b", "b c k"),
            ("SELECT q.c, q.b, q.x FROM (SELECT * FROM t) q", "b c x"),
            ("SELECT q.c, q.b, q.k FROM (SELECT c, b, x AS k FROM t WHERE b = 1) q", "b c k"),
            ("SELECT t.c, t.b, x.m AS k FROM t LEFT JOIN u x ON x.k = t.k", "b c k"),
            ("SELECT x.k AS c, x.m AS b, t.k FROM t LEFT JOIN u x ON x.m = t.c", "b c k"),
        )
    ],
    "u": [("u", "k m n y v")] * 4
    + [
        (f"({q}) u", cols)
        for q, cols in (
            ("SELECT k, m, y FROM u", "k m y"),
            ("SELECT k, y, n, m FROM u WHERE y > 1", "k m n y"),
            ("SELECT k, m, y, n FROM u LIMIT 5", "k m n y"),
            ("SELECT k, n, v FROM u WHERE k = 1", "k n v"),
            ("SELECT m, y, COUNT(*) AS n FROM u GROUP BY m, y", "m n y"),
            ("SELECT k + 0 AS k, n, m FROM u", "k m n"),
            ("SELECT k, n, v + 1 AS m FROM u", "k m n"),
            ("SELECT x.k, x.n, t.b AS m FROM u x JOIN t ON t.a = x.k", "k m n"),
        )
    ],
    "w": [("w", "id i j z l")] * 4
    + [
        (f"({q}) w", cols)
        for q, cols in (
            ("SELECT i, j, z, l FROM w", "i j z l"),
            ("SELECT i, z, id FROM w WHERE j = 1", "id i z"),
            ("SELECT j, z, l FROM w WHERE i = 1", "j z l"),
            ("SELECT i, j, l FROM w LIMIT 4", "i j l"),
            ("SELECT j, l, id FROM w WHERE i > 1", "id j l"),
            ("SELECT i, l, COUNT(*) AS j FROM w GROUP BY i, l", "i j l"),
        )
    ],
}


def catalog(run):
    """The catalog fields, read as beaver/run.py does."""

    def rows(sql):
        code, out, err = run(sql.replace("%s", "'psf'"))
        if code:
            raise SystemExit(err)
        return [[None if v == "NULL" else v for v in line.split("\t")] for line in out.splitlines()]

    known, nullable, unused = unique_keys(rows(UNIQUE))
    return (
        {t: known.get(t, []) for t in COLUMNS if t not in nullable},
        nullable,
        unused,
        generated_columns(rows(GENERATED), COLUMNS),
    )


def reference_cases():
    """Each synthetic statement with its expected decision."""
    cols = "n.a", "n.u", "n.b", "n.x", "z.i"
    forms = {
        "where": "n JOIN z WHERE",
        "inner": "n JOIN z ON",
        "left": "z LEFT JOIN n ON",
        "preserved": "n LEFT JOIN z ON",
    }
    for line in REFERENCE.read_text(encoding="utf8").splitlines():
        mode, condition, keys, digits = line.split("\t")
        group = ", ".join(cols[int(k)] for k in keys.split())
        for col, digit in zip(cols, digits):
            if digit != "-":
                yield f"SELECT {col} FROM {forms[mode]} {condition} GROUP BY {group}", digit == "1"
