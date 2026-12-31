"""Minimal pairs from MySQL 8.0.28 and PostgreSQL 16.6 EXPLAIN runs."""

import unittest
from dataclasses import replace

from postsqlfix import validate
from postsqlfix.api.validator_api import get_schema


class NativeValidation(unittest.TestCase):
    schema = get_schema(
        dict(
            tables=["t", "u"],
            columns={"t": ["id", "k", "v", "label"], "u": ["id", "k", "w"]},
            primary_keys={"t": ["id"], "u": ["id"]},
            foreign_keys=[],
            types={"t": {"id": "integer", "v": "integer", "label": "character varying"}},
        )
    )

    def check_pair(self, dialect, ok, bad, code):
        self.assertFalse(validate(ok, self.schema, dialect=dialect).errors, ok)
        self.assertIn(
            code, {e.error_type for e in validate(bad, self.schema, dialect=dialect).errors}, bad
        )

    def test_relation_outputs(self):
        for d in ("postgres", "postgresql"):
            for ok, bad, code in [
                (
                    "SELECT id FROM t NATURAL JOIN u",
                    "SELECT * FROM t JOIN u USING(v)",
                    "JOIN_COLUMN_NOT_FOUND",
                ),
                (
                    "SELECT t.* FROM t UNION SELECT u.*,'x' FROM u",
                    "SELECT t.* FROM t UNION SELECT * FROM u",
                    "SET_ARITY_MISMATCH",
                ),
                (
                    "SELECT k AS x FROM t ORDER BY x",
                    "SELECT k AS x FROM t WHERE x IS NULL",
                    "COLUMN_NOT_FOUND",
                ),
                (
                    "SELECT a.column2 FROM (VALUES (1,2)) a",
                    "SELECT a.column3 FROM (VALUES (1,2)) a",
                    "COLUMN_NOT_FOUND",
                ),
                (
                    "SELECT a.v FROM t, LATERAL (SELECT t.k AS v) a",
                    "SELECT a.v FROM t, LATERAL (SELECT t.k AS w) a",
                    "COLUMN_NOT_FOUND",
                ),
                (
                    "SELECT DISTINCT ON(k) id FROM t ORDER BY k,id",
                    "SELECT DISTINCT ON(k) id FROM t ORDER BY id,k",
                    "DISTINCT_ORDER_MISMATCH",
                ),
            ]:
                with self.subTest(d=d, sql=bad):
                    self.check_pair(d, ok, bad, code)

    def test_recursive_scope(self):
        q = "WITH RECURSIVE n(x) AS (SELECT 1 UNION ALL SELECT x+1 FROM n WHERE x<4) SELECT x FROM n"
        self.check_pair(
            "postgres", q, q.replace("FROM n WHERE", "FROM missing WHERE"), "TABLE_NOT_FOUND"
        )

    def test_window_phase(self):
        self.check_pair(
            "postgres",
            "SELECT max(sum(v)) OVER () FROM t",
            "SELECT max(sum(v)) OVER (ORDER BY id) FROM t",
            "GROUP_BY_INCONSISTENCY",
        )
        for d in ("postgres", "mysql"):
            self.check_pair(
                d,
                "SELECT lag(v) OVER (ORDER BY k) FROM t",
                "SELECT lag(v) FROM t",
                "WINDOW_REQUIRED",
            )

    def test_mysql_relation_and_suffix(self):
        q = "SELECT jt.id FROM JSON_TABLE('[1]', '$[*]' COLUMNS(id INT PATH '$')) jt"
        self.check_pair("mysql", q, q.replace("jt.id", "jt.bad"), "COLUMN_NOT_FOUND")
        for suffix in [" LIMIT 4", " ORDER BY k", " HAVING sum(v)>0"]:
            self.assertFalse(
                validate(
                    "SELECT k,sum(v) FROM t GROUP BY k WITH ROLLUP" + suffix,
                    self.schema,
                    dialect="mysql",
                ).errors
            )

    def test_session_boundaries(self):
        q = "SELECT id FROM t EXCEPT SELECT id FROM u"
        for meta, expected in (
            ({}, False),
            ({"server_version": (8, 0, 28)}, True),
            ({"server_version": (8, 0, 31)}, False),
        ):
            schema = replace(self.schema, dialect_metadata=meta)
            self.assertEqual(bool(validate(q, schema, dialect="mysql").errors), expected)
        self.check_pair(
            "mysql",
            "SELECT ifnull(k,1) FROM t",
            "SELECT ifnull(k,1,2) FROM t",
            "NATIVE_FUNCTION_ARITY",
        )
        self.check_pair(
            "postgres", "SELECT lower(label) FROM t", "SELECT lower(v) FROM t", "TYPE_MISMATCH"
        )
        custom = replace(self.schema, dialect_metadata={"overloads": ["lower"]})
        self.assertFalse(validate("SELECT lower(v) FROM t", custom, dialect="postgres").errors)
