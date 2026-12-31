"""Same public validation path for live, limited and offline schemas."""

from contextlib import closing
from dataclasses import replace
import sqlite3
import unittest
from unittest.mock import MagicMock, Mock

from postsqlfix import FormalSchema, MySQLCatalog, load_dialect_config, repair_query, validate
from postsqlfix.analysis.mysql_catalog import validation_schema
from postsqlfix.api.validator_api import get_schema


class Denied(Exception):
    errno = 1142


class Cursor:
    def __init__(self, mode="ONLY_FULL_GROUP_BY", grants=True, denied=()):
        self.mode = mode
        self.grants = grants
        self.denied = denied
        self.closed = False

    def execute(self, sql, args=None):
        assert not self.closed
        self.sql = sql
        if any(s in sql for s in self.denied):
            raise Denied()

    def fetchall(self):
        q = self.sql
        if "@@SESSION.sql_mode" in q:
            return [("app", self.mode, 1)]
        if "information_schema.columns" in q:
            if "generation_expression" in q:
                return [("t", "derived", "`v` + 1")]
            return [(t, c, "int") for t, cs in
                    (("t", ["id", "k", "v", "derived"]), ("u", ["keycol", "b"]))
                    for c in cs]
        if "key_column_usage" in q:
            return [("u", "keycol", "t", "k", "fk"),
                    ("u", "b", "t", "id", "pair"), ("u", "keycol", "t", "v", "pair")]
        if "information_schema.statistics" in q:
            return [("t", "PRIMARY", "id", "", None), ("t", "uk", "k", "", None)]
        if "SHOW GRANTS" in q:
            scope = "*.*" if self.grants else "`app`.*"
            return [(f"GRANT SELECT ON {scope} TO `reader`@`localhost`",)]
        if "@@performance_schema" in q:
            return [(1,)]
        if "information_schema.routines" in q:
            return [("divide",)]
        if "user_defined_functions" in q:
            return [("extension",)]
        raise AssertionError(q)

    def close(self):
        self.closed = True


def snapshot(tables=None, **kw):
    con = Mock()
    cur = con.cursor.return_value = Cursor(**kw)
    schema = FormalSchema.from_connection(con, dialect="mysql", tables=tables)
    assert cur.closed and not con.close.called
    return schema


def codes(sql, schema, **kw):
    return {e.error_type for e in validate(sql, schema, **kw).errors}


class Defaults(unittest.TestCase):
    def test_catalog_is_automatic(self):
        s = snapshot()
        self.assertEqual(s.column_order["t"], ("id", "k", "v", "derived"))
        self.assertEqual(s.functions, {"divide", "extension"})
        self.assertEqual(s.primary_keys, {"t": {"id"}})
        self.assertFalse(codes("SELECT DIVIDE(k,v) FROM t", s))
        self.assertIn("MYSQL_UNKNOWN_FUNCTION", codes("SELECT STRFTIME('%Y',v) FROM t", s))
        self.assertFalse(codes("SELECT t.v, COUNT(*) FROM t GROUP BY t.k", s))
        legacy = MySQLCatalog("ONLY_FULL_GROUP_BY", s.unique_indexes,
                              s.generated_columns, s.functions)
        raw = FormalSchema(s.tables, s.columns, s.primary_keys, s.foreign_keys, s.types)
        for sql in ["SELECT t.v, COUNT(*) FROM t", "SELECT DIVIDE(k,v) FROM t",
                    "SELECT strftime('%Y',v) FROM t", "SELECT 1 FROM dual"]:
            self.assertEqual(codes(sql, s), codes(sql, raw, dialect="mysql", mysql_catalog=legacy))

    def test_isolated_modes(self):
        q = "SELECT t.v, COUNT(*) FROM t"
        grouped = q + " GROUP BY t.derived"
        strict, relaxed = snapshot(), snapshot(mode="")
        self.assertEqual(relaxed.dialect_config.sql_mode, frozenset())
        self.assertFalse(codes(q, relaxed, profile="beaver"))
        self.assertFalse(codes(grouped, relaxed))
        self.assertIn("MYSQL_GROUP_INPUT", codes(q, strict))
        self.assertTrue(codes(grouped, strict))
        self.assertFalse(load_dialect_config("mysql").structural_rules["only_full_group_by"])
        self.assertTrue(load_dialect_config("mysql", profile="beaver").structural_rules["only_full_group_by"])
        with self.assertRaises(ValueError):
            validate(q, strict, dialect="sqlite")

    def test_absent_is_not_unknown(self):
        q = "SELECT strftime('%Y',v) FROM t"
        for kw in ({"grants": False}, {"denied": ("user_defined_functions",)},
                   {"denied": ("SHOW GRANTS",)}, {"denied": ("routines",)}):
            s = snapshot(**kw)
            self.assertIsNone(s.functions)
            self.assertFalse(codes(q, s))
            self.assertTrue(validate(q, s).warnings)
        self.assertTrue(codes(q, replace(s, functions=frozenset())))
        for missing in ("statistics", "generation_expression"):
            s = snapshot(denied=(missing,))
            self.assertIs(validation_schema(s), s)
        with self.assertRaises(ConnectionError):
            con = MagicMock()
            con.cursor.return_value.execute.side_effect = ConnectionError("offline")
            FormalSchema.from_connection(con, dialect="mysql")

    def test_catalog_view_keeps_the_repair_snapshot(self):
        from postsqlfix.validation.validator import HierarchicalValidator

        source = snapshot()
        validator = HierarchicalValidator(source, "mysql", dialect_config=source.dialect_config)
        self.assertIs(validator.schema, source)
        self.assertTrue(validator.schema_validator.schema.group_determinants["t"])
        self.assertFalse(validator.schema.supports_fk((("u", "keycol"), ("t", "k"))))
        self.assertFalse(validator.validate_sql("SELECT v, COUNT(*) FROM t GROUP BY k").errors)

    def test_lookup_authority_survives_validation(self):
        s = snapshot()
        edge = (("u", "keycol"), ("t", "k"))
        self.assertEqual(s.single_column_fks, {edge})
        self.assertTrue(validation_schema(s).group_determinants["t"])
        for view in (s, validation_schema(s)):
            self.assertFalse(view.supports_fk(edge))
            self.assertFalse(view.supports_fk((("u", "b"), ("t", "id"))))
        self.assertFalse(codes("SELECT t.v, COUNT(*) FROM t GROUP BY t.k", s))
        self.assertFalse(s.supports_fk(edge))

    def test_scope_and_fallback(self):
        s = snapshot(tables=["U"])
        self.assertEqual(s.tables, {"u"})
        self.assertEqual(s.foreign_keys, [])
        self.assertEqual(s.unique_indexes, ())
        with self.assertRaises(ValueError):
            snapshot(tables=["missing"])
        old = get_schema(dict(tables=["t"], columns={"t": ["v"]},
                              primary_keys={}, foreign_keys=[]))
        self.assertIsNone(old.functions)
        self.assertIsNone(old.dialect_config)
        self.assertFalse(codes("SELECT v FROM t", old))
        self.assertFalse(codes("SELECT DIVIDE(v,v) FROM t", old, dialect="mysql"))
        cfg = load_dialect_config("mysql").with_sql_mode("ONLY_FULL_GROUP_BY")
        self.assertIn("MYSQL_UNKNOWN_FUNCTION", codes(
            "SELECT DIVIDE(v,v) FROM t", replace(old, dialect_config=cfg, functions=frozenset())
        ))
        db = Mock(spec=["execute"])
        db.execute.return_value = ([(1,)], None)
        self.assertEqual(repair_query("SELECT 1", executor=db, schema=s).status, "unchanged")
        db.execute.assert_called_once_with("SELECT 1")

    def test_sqlite_views_generated_columns_and_actual_connection(self):
        with closing(sqlite3.connect(":memory:")) as db:
            db.executescript("""
                CREATE TABLE a(id INTEGER PRIMARY KEY, x INT GENERATED ALWAYS AS (id+1));
                CREATE VIEW v AS SELECT x FROM a;
                CREATE TABLE b(id INT REFERENCES a(id));
            """)
            db.row_factory = sqlite3.Row
            s = FormalSchema.from_connection(db, dialect="sqlite")
            self.assertTrue(s.has_column("a", "x"))
            self.assertFalse(codes("SELECT x FROM v", s))
            self.assertTrue(s.supports_fk((("b", "id"), ("a", "id"))))
            self.assertEqual(db.execute("SELECT 1").fetchone()[0], 1)

    def test_postgres_reads_visible_constraints(self):
        con = MagicMock()
        c = con.cursor.return_value
        c.fetchall.side_effect = [
            [("t", "id", "integer"), ("t", "name", "text"), ("u", "n", "integer")],
            [("p", "t", "id", None, None, 10), ("f", "u", "n", "t", "id", 11)],
            [("sum", True), ("json_length", False)],
        ]
        s = FormalSchema.from_connection(con, dialect="postgresql")
        self.assertEqual(s.dialect_config.sqlglot_dialect, "postgres")
        self.assertTrue(s.supports_fk((("u", "n"), ("t", "id"))))
        self.assertIn("TYPE_MISMATCH", codes("SELECT SUM(name) FROM t", s))
        self.assertIsNone(s.functions)
        self.assertEqual(s.dialect_metadata["overloads"], ["json_length"])
        self.assertNotIn("json_length", s.dialect_metadata["absent_functions"])
        con.close.assert_not_called()
        c.close.assert_called_once()
