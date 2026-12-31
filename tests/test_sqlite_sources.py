"""Compare SQLite source binding with the engine, including invalid neighbors."""

import sqlite3
import unittest
from dataclasses import replace

from postsqlfix import FormalSchema, validate


class SQLiteSources(unittest.TestCase):
    def setUp(self):
        self.db = sqlite3.connect(":memory:")
        self.addCleanup(self.db.close)
        self.db.executescript("""
            CREATE TABLE customers(id,name,country,signupDate);
            CREATE TABLE orders(id,customer_id,total,status,created_at);
            CREATE TABLE items(order_id,product_id,qty,unit_price);
            CREATE TABLE compact(id PRIMARY KEY) WITHOUT ROWID;
            CREATE TABLE explicit(rowid TEXT PRIMARY KEY) WITHOUT ROWID;
            CREATE VIEW projected AS SELECT id FROM orders;
            INSERT INTO orders VALUES (3,1,10,'paid','2026-01-01');
        """)
        self.schema = FormalSchema.from_connection(self.db, dialect="sqlite")

    def compare(self, valid, invalid):
        for expected, queries in ((True, valid), (False, invalid)):
            for sql in queries:
                with self.subTest(sql=sql):
                    try:
                        self.db.execute("EXPLAIN " + sql).fetchall()
                        passed = True
                    except sqlite3.OperationalError:
                        passed = False
                    self.assertEqual(passed, expected)
                    for mode in ("standard", "strict"):
                        errors = validate(sql, self.schema, mode=mode).errors
                        self.assertEqual(not errors, passed, [e.error_type for e in errors])

    def test_native_signatures(self):
        self.db.create_function("year", 1, lambda x: x)
        self.db.create_function("custom", 2, lambda x, y: x)
        self.schema = FormalSchema.from_connection(self.db, dialect="sqlite")
        self.compare(
            [
                "SELECT year(id), custom(id,total) FROM orders",
                "SELECT json_extract(1), printf(), max(1,2)",
                "SELECT name FROM pragma_function_list",
                "SELECT * FROM orders WHERE min(total,3)>1",
            ],
            [
                "SELECT custom(id) FROM orders",
                "SELECT ifnull(1,2,3)",
                "SELECT max()",
                "SELECT unknown_fn(1)",
                "SELECT * FROM orders WHERE min(total)>1",
            ],
        )

    def test_bounded_variadic_signatures(self):
        # Replay the 3.55 catalog even when CI uses SQLite's older -1 encoding.
        signatures = {
            "iif": [("s", -4, 1)],
            "min": [("s", -3, 1), ("w", 1, 1)],
            "max": [("s", -3, 1), ("w", 1, 1)],
        }
        schema = replace(self.schema, dialect_metadata={"signatures": signatures})
        for expr in (
            "iif(id,total)",
            "iif(id,total,0)",
            "iif(id,total,0,1,2)",
            "max(id,total)",
            "min(id,total)",
            "max(id,total,0)",
        ):
            with self.subTest(expr=expr):
                self.assertFalse(validate(f"SELECT {expr} FROM orders", schema).errors)
        for expr in ("iif(id)", "min()", "max()"):
            with self.subTest(expr=expr):
                self.assertTrue(validate(f"SELECT {expr} FROM orders", schema).errors)
        for name in ("min", "max"):
            self.assertTrue(validate(f"SELECT id FROM orders WHERE {name}(total)>0", schema).errors)
            self.assertFalse(
                validate(f"SELECT id FROM orders WHERE {name}(total,1)>0", schema).errors
            )

    def test_live_conditional_and_extrema(self):
        self.compare(
            [
                "SELECT iif(total>0, max(total,1), min(total,0)) FROM orders",
                "SELECT min(total),max(total) FROM orders",
            ],
            ["SELECT iif(total) FROM orders", "SELECT max() FROM orders"],
        )

    def test_recursive_function_overrides(self):
        sql = (
            "WITH RECURSIVE n(i) AS (SELECT 1 UNION ALL SELECT max(i+1) "
            "FROM n WHERE i<3) SELECT * FROM n"
        )
        self.compare([], [sql, "SELECT concat()", "SELECT concat_ws(',')"])
        self.db.create_function("max", 1, lambda value: value)
        self.db.create_function("concat", 0, lambda: "")
        self.db.create_function("concat_ws", 1, lambda value: value)
        self.schema = FormalSchema.from_connection(self.db, dialect="sqlite")
        self.compare(
            [sql, "SELECT concat()", "SELECT concat_ws(',')"], [sql.replace("max(", "sum(")]
        )

    def test_call_phases(self):
        self.compare(
            [
                "SELECT sum(count(id)) OVER () FROM orders GROUP BY status",
                "SELECT sum(max(id,2)), max(sum(total),1) FROM orders",
                "SELECT sum(total) FILTER (WHERE id>0) OVER () FROM orders",
                "SELECT id FROM orders ORDER BY max(id,2)",
            ],
            [
                "SELECT sum(count(id)) FROM orders",
                "SELECT row_number() FROM orders",
                "SELECT id FROM orders WHERE row_number() OVER ()>0",
                "SELECT sum(row_number() OVER ()) FROM orders",
                "SELECT length(id) FILTER (WHERE id>0) FROM orders",
                "SELECT id FROM orders ORDER BY sum(count(id)) OVER ()",
            ],
        )

    def test_join_exports(self):
        self.compare(
            [
                "SELECT id FROM orders JOIN customers USING(id)",
                "SELECT id FROM orders NATURAL JOIN customers",
                "SELECT * FROM orders UNION SELECT *,1 FROM customers",
                "SELECT [k:1] FROM (SELECT id AS k, total AS k FROM orders)",
            ],
            [
                "SELECT * FROM orders JOIN customers USING(total)",
                "SELECT o.* FROM orders o UNION SELECT * FROM customers",
                "SELECT id FROM orders JOIN customers ON 1",
            ],
        )

    def test_projection_consumers(self):
        self.compare(
            [
                "SELECT * FROM orders ORDER BY 5",
                "SELECT EXISTS(SELECT id,name FROM customers)",
                "SELECT * FROM orders WHERE (id,total) IN (SELECT id,name FROM customers)",
                "SELECT id FROM orders UNION ALL SELECT name FROM customers ORDER BY name",
                "WITH x(a,b,c,d) AS (SELECT * FROM customers) SELECT a FROM x",
            ],
            [
                "SELECT * FROM orders ORDER BY 6",
                "SELECT total FROM orders GROUP BY 0",
                "SELECT (SELECT * FROM customers)",
                "SELECT * FROM orders WHERE (id,total) IN (SELECT id FROM customers)",
                "SELECT id FROM orders UNION SELECT name FROM customers ORDER BY country",
                "WITH x(a) AS (SELECT * FROM customers) SELECT a FROM x",
            ],
        )

    def test_window_derivation(self):
        self.compare(
            [
                "SELECT sum(total) OVER w FROM orders WINDOW w AS (ORDER BY id ROWS 1 PRECEDING)",
                "SELECT sum(total) OVER (w ORDER BY id) FROM orders WINDOW w AS (PARTITION BY status)",
                "SELECT sum(total) OVER (ORDER BY id GROUPS BETWEEN 2 PRECEDING AND 3 PRECEDING) FROM orders",
                "SELECT sum(total) OVER (RANGE BETWEEN UNBOUNDED PRECEDING AND CURRENT ROW) FROM orders",
            ],
            [
                "SELECT sum(total) OVER (w) FROM orders WINDOW w AS (ORDER BY id ROWS 1 PRECEDING)",
                "SELECT sum(total) OVER missing FROM orders",
                "SELECT sum(total) OVER (w ORDER BY id) FROM orders WINDOW w AS (ORDER BY total)",
                "SELECT sum(total) OVER (ORDER BY id,total RANGE 1 PRECEDING) FROM orders",
                "SELECT sum(total) OVER (ROWS BETWEEN CURRENT ROW AND 1 PRECEDING) FROM orders",
            ],
        )

    def test_reachability_and_shadowing(self):
        self.compare(
            [
                "WITH x AS (SELECT unknownfn(id) FROM ghost) SELECT * FROM orders",
                "SELECT sum(total) AS rowid FROM orders WHERE rowid",
                "SELECT total AS q FROM orders WHERE EXISTS (SELECT * FROM items WHERE q>0)",
                "WITH RECURSIVE n(i) AS (SELECT 1 UNION ALL SELECT max(i+1,1) FROM n WHERE i<3) SELECT * FROM n",
            ],
            [
                "WITH x AS (SELECT id FROM ghost), y AS (SELECT * FROM x) SELECT * FROM y",
                "SELECT total AS q,(SELECT q FROM items) FROM orders",
                "SELECT sum(total) AS q FROM orders WHERE q",
                "WITH RECURSIVE n(i) AS (SELECT 1 UNION ALL SELECT count(i) FROM n) SELECT * FROM n",
                "WITH RECURSIVE n(i) AS (SELECT 1 UNION ALL SELECT a.i FROM n a,n b) SELECT * FROM n",
            ],
        )

    def test_execution_scope_does_not_change_frame_evidence(self):
        from postsqlfix.validation.validator import HierarchicalValidator

        sql = "WITH c AS (SELECT o.unknown FROM orders o) SELECT id FROM orders"
        monitor = HierarchicalValidator(self.schema, "sqlite")
        for _ in range(2):
            self.assertFalse(validate(sql, self.schema).errors)
            self.assertIn(
                "COLUMN_NOT_FOUND", {e.error_type for e in monitor.validate_sql(sql).errors}
            )

    def test_recursive_names(self):
        anchor = "WITH RECURSIVE n(x) AS (SELECT 1 UNION ALL SELECT x+1 FROM n WHERE x<3) SELECT x FROM n"
        self.compare(
            [
                anchor,
                anchor.replace("n(x) AS (SELECT 1", "n AS (SELECT 1 AS x"),
                anchor.replace("SELECT 1", "VALUES(1)"),
                anchor.replace(" RECURSIVE", ""),
                anchor.replace("x+1 FROM n", "r.x+1 FROM n AS r"),
                "WITH a AS (SELECT id FROM orders UNION SELECT id FROM customers) SELECT id FROM a",
            ],
            [
                anchor.replace("WHERE x", "WHERE bogus"),
                anchor.replace("SELECT x FROM n", "SELECT y FROM n"),
                anchor.replace("FROM n WHERE", "FROM missing WHERE"),
                anchor.replace("SELECT 1", "SELECT id FROM missing"),
            ],
        )

    def test_sibling_cte_bindings(self):
        from itertools import permutations

        sources = [
            "a(x) AS (SELECT 1)",
            "a(x) AS (VALUES(1))",
            "a(x) AS (SELECT 1 UNION ALL SELECT x+1 FROM a WHERE x<3)",
        ]
        for source in sources:
            for definitions in permutations(
                [source, "b(y) AS (SELECT x FROM a)", "c AS (SELECT * FROM b)"]
            ):
                prefix = "WITH RECURSIVE " + ", ".join(definitions)
                self.compare([prefix + " SELECT y FROM c"], [prefix + " SELECT x FROM c"])
        self.compare(
            [
                "WITH a(x) AS (SELECT 1), b AS (SELECT x FROM a) SELECT x FROM b",
                "WITH b AS (SELECT x FROM a), a(x) AS (SELECT 1) SELECT x FROM b",
                "WITH orders(x) AS (SELECT 1), b AS (SELECT id FROM main.orders) SELECT id FROM b",
                "WITH a(x) AS (SELECT 1) SELECT * FROM (WITH b AS (SELECT y FROM a), a(y) AS (SELECT 2) SELECT y FROM b)",
            ],
            [
                "WITH a AS (SELECT * FROM b), b AS (SELECT * FROM a) SELECT * FROM b",
                "WITH a(x) AS (SELECT id FROM orders), b AS (SELECT id FROM a) SELECT id FROM b",
                "WITH b AS (SELECT * FROM a), a AS (SELECT * FROM missing) SELECT * FROM b",
            ],
        )

    def test_rowid_must_be_exported(self):
        for name in ("rowid", "oid", "_rowid_"):
            self.compare(
                [
                    f"SELECT d.{name} FROM (SELECT id AS {name} FROM orders) d",
                    f"WITH d AS (SELECT {name} FROM orders) SELECT {name} FROM d",
                ],
                [
                    f"SELECT d.{name} FROM projected d",
                    f"SELECT d.{name} FROM (SELECT * FROM orders) d",
                    f"WITH d AS (SELECT * FROM orders) SELECT {name} FROM d",
                ],
            )
            errors = validate(f"SELECT {name} FROM projected", self.schema).errors
            self.assertEqual([e.error_type for e in errors], ["COLUMN_NOT_FOUND"])
            self.assertTrue(errors[0].context["diagnostic_only"])

    def test_hidden_columns(self):
        self.compare(
            [
                "SELECT rowid FROM orders",
                "SELECT o._ROWID_,o.oid FROM orders o",
                "SELECT rowid FROM explicit",
                "SELECT rowid FROM orders,compact",
                "SELECT rowid FROM orders,explicit",
                "SELECT rowid FROM orders ORDER BY orders.rowid",
            ],
            [
                "SELECT rowid FROM compact",
                "SELECT oid FROM explicit",
                "SELECT rowid FROM projected",
                "SELECT rowid FROM orders,items",
                "SELECT rowid FROM (SELECT * FROM orders)",
                "SELECT signup_date FROM customers",
            ],
        )
        self.assertNotIn("rowid", self.schema.columns["orders"])

    def test_catalog(self):
        self.compare(
            [
                "SELECT name FROM sqlite_master",
                "SELECT m.sql FROM main.sqlite_schema m",
                "SELECT tbl_name FROM SQLITE_MASTER WHERE type='table'",
            ],
            ["SELECT mistake FROM sqlite_master", "SELECT name FROM sqlite_masters"],
        )

    def test_values(self):
        self.compare(
            [
                "SELECT column1 FROM (VALUES (1,2))",
                "SELECT v.column2 FROM (VALUES (1,2),(3,4)) v",
                "WITH a AS (VALUES(1,2)) SELECT column2 FROM a",
            ],
            [
                "SELECT column3 FROM (VALUES(1,2))",
                "SELECT v.column0 FROM (VALUES (1)) v",
                "SELECT * FROM (VALUES(1,2),(3))",
            ],
        )

    def test_functions(self):
        self.compare(
            [
                "SELECT value FROM json_each('[1,2]')",
                "SELECT j.key,j.value FROM json_each('[1]') AS j",
                "SELECT json_each.value FROM json_each('[1]')",
                "SELECT name FROM pragma_table_info('orders')",
                "SELECT p.cid,p.pk FROM pragma_table_info('orders') p",
                "SELECT fullkey FROM json_tree('[1]')",
                "SELECT j.value FROM orders o, json_each('[1]') j",
                "SELECT json FROM json_each('[1]')",
            ],
            [
                "SELECT missing FROM json_each('[1]')",
                "SELECT j.missing FROM json_each('[1]') j",
                "SELECT p.wrong FROM pragma_table_info('orders') p",
                "SELECT value FROM orders",
                "SELECT json FROM (SELECT * FROM json_each('[1]'))",
            ],
        )
