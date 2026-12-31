"""Exercise the installed wheel against one disposable CI service."""

import os
import unittest
from contextlib import closing
from unittest.mock import patch

from postsqlfix import FormalSchema, repair_query, validate
from postsqlfix.repair.llm_client import LLMClient
from postsqlfix.repair.repair_executor import CONCAT_CUT, MySQLExecutor, PostgreSQLExecutor

DDL = (
    "CREATE TABLE t(id INT PRIMARY KEY, k INT, total_amount INT, label VARCHAR(40), "
    "doubled INT GENERATED ALWAYS AS (total_amount * 2) STORED)",
    "CREATE TABLE u(id INT PRIMARY KEY, k INT, ref_id INT, FOREIGN KEY(ref_id) REFERENCES t(id))",
    "INSERT INTO t(id,k,total_amount,label) VALUES (1,7,42,'alpha'),(2,7,90,'beta')",
    "INSERT INTO u VALUES (3,7,1)",
)


class LiveDatabase(unittest.TestCase):
    def setUp(self):
        self.engine = os.environ["ENGINE"]
        cls = {"mysql": MySQLExecutor, "postgres": PostgreSQLExecutor}[self.engine]
        settings = dict(
            host="127.0.0.1",
            port=int(os.environ["DB_PORT"]),
            user="tester",
            password=os.environ["DB_PASSWORD"],
            database="postsqlfix",
        )
        self.db = self.enterContext(cls(settings))
        self.mysql = self.engine == "mysql"
        self.db.conn.autocommit = True
        self.cur = self.enterContext(closing(self.db.conn.cursor()))
        self.cur.execute("SELECT VERSION()" if self.mysql else "SHOW server_version")
        version = self.cur.fetchone()[0].split()[0].split("-")[0]
        self.assertEqual(version, os.environ["EXPECTED_VERSION"])
        self.version = tuple(map(int, version.split(".")))
        print(f"Connected to {self.engine} {version}", flush=True)
        for statement in DDL:
            self.cur.execute(statement)
        self.schema = self.snapshot()
        self.checked = 0

    def snapshot(self):
        return FormalSchema.from_connection(self.db.conn, dialect=self.engine, tables=["t", "u"])

    def check_sql(self, sql, error=None, diagnostic=None):
        # Match the server's actual failure code. A driver or connection error must fail CI.
        try:
            self.cur.execute("EXPLAIN " + sql)
            self.cur.fetchall()
        except Exception as exc:
            actual = exc.errno if self.mysql else exc.pgcode
            if error is None or actual != error:
                raise
        else:
            self.assertIsNone(error, sql)
            self.cur.execute(sql)
            self.cur.fetchall()
        for mode in ("standard", "strict"):
            errors = {e.error_type for e in validate(sql, self.schema, mode=mode).errors}
            if error is None:
                self.assertFalse(errors, (mode, sql, errors))
            else:
                self.assertIn(diagnostic, errors, (mode, sql, errors))
        self.checked += 1

    def mysql_cases(self):
        self.assertEqual(tuple(self.schema.dialect_metadata["server_version"]), self.version)
        self.assertTrue(self.schema.generated_columns)
        self.assertIn("ONLY_FULL_GROUP_BY", self.schema.dialect_config.sql_mode)
        self.check_sql("SELECT k,sum(total_amount) FROM t GROUP BY k WITH ROLLUP LIMIT 3")
        self.check_sql("SELECT ifnull(k,1,2) FROM t", 1582, "NATIVE_FUNCTION_ARITY")
        table = "JSON_TABLE('[1,2]', '$[*]' COLUMNS(id INT PATH '$')) jt"
        self.check_sql("SELECT jt.id FROM " + table)
        self.check_sql("SELECT jt.bad FROM " + table, 1054, "COLUMN_NOT_FOUND")
        for op in ("INTERSECT", "EXCEPT"):
            sql = f"SELECT id FROM t {op} SELECT id FROM u"
            if self.version < (8, 0, 31):
                self.check_sql(sql, 1064, "SET_OPERATOR_UNSUPPORTED")
            else:
                self.check_sql(sql)
        grouped = "SELECT label, sum(total_amount) FROM t GROUP BY k"
        self.check_sql(grouped, 1055, "GROUP_BY_INCONSISTENCY")
        self.cur.execute("SET SESSION sql_mode='STRICT_TRANS_TABLES'")
        strict_schema = self.schema
        self.schema = self.snapshot()
        self.assertNotIn("ONLY_FULL_GROUP_BY", self.schema.dialect_config.sql_mode)
        self.check_sql(grouped)
        self.assertIn("ONLY_FULL_GROUP_BY", strict_schema.dialect_config.sql_mode)
        self.cur.execute("SET SESSION sql_mode=DEFAULT")
        self.schema = self.snapshot()
        self.cur.execute("SET SESSION group_concat_max_len=4")
        sql = "SELECT GROUP_CONCAT(label ORDER BY id) FROM t"
        self.assertEqual(self.db.execute_candidate(sql), (None, CONCAT_CUT))
        self.cur.execute("SET SESSION group_concat_max_len=1024")
        rows, err = self.db.execute_candidate(sql)
        self.assertIsNone(err)
        self.assertEqual(rows[0][0], "alpha,beta")

    def postgres_cases(self):
        self.check_sql("SELECT DISTINCT ON(k) id FROM t ORDER BY k,id")
        self.check_sql(
            "SELECT DISTINCT ON(k) id FROM t ORDER BY id,k", "42P10", "DISTINCT_ORDER_MISMATCH"
        )
        self.check_sql("SELECT a.v FROM t,LATERAL (SELECT t.k AS v) a")
        self.check_sql("SELECT a.v FROM t,LATERAL (SELECT t.k AS w) a", "42703", "COLUMN_NOT_FOUND")
        self.check_sql("SELECT id FROM t JOIN u USING(id)")
        self.check_sql("SELECT * FROM t JOIN u USING(label)", "42703", "JOIN_COLUMN_NOT_FOUND")
        self.check_sql("SELECT t.* FROM t UNION SELECT u.* FROM u", "42601", "SET_ARITY_MISMATCH")
        self.check_sql("SELECT max(sum(total_amount)) OVER () FROM t")
        self.check_sql(
            "SELECT max(sum(total_amount)) OVER (ORDER BY id) FROM t",
            "42803",
            "GROUP_BY_INCONSISTENCY",
        )
        self.check_sql("SELECT lower(total_amount) FROM t", "42883", "TYPE_MISMATCH")
        self.cur.execute(
            "CREATE FUNCTION public.lower(integer) RETURNS integer LANGUAGE SQL AS 'SELECT $1'"
        )
        self.schema = self.snapshot()
        self.assertIn("lower", self.schema.dialect_metadata["overloads"])
        self.check_sql("SELECT lower(total_amount) FROM t")
        self.db.conn.autocommit = False

    def repair_cases(self):
        good = "SELECT total_amount FROM t WHERE id=1"
        for sql, empty in [(good, False), (good + " AND 1=0", True)]:
            result = repair_query(sql, executor=self.db, schema=self.schema)
            self.assertEqual(
                (result.status, result.sql, result.empty, result.attempts, result.model_requests),
                ("unchanged", sql, empty, 0, 0),
            )
        # Only the proposer is scripted. The monitor and every SQL execution are real.
        with patch.object(LLMClient, "fix_sql", return_value=good):
            result = repair_query(
                "SELECT totalamount FROM t WHERE id=1",
                executor=self.db,
                schema=self.schema,
                max_attempts=2,
            )
        self.assertEqual(result.status, "repaired", result)
        self.assertEqual(self.db.execute(result.sql), ([(42,)], None))

    def test_live(self):
        self.assertEqual(self.schema.primary_keys["t"], {"id"})
        self.assertTrue(self.schema.supports_fk((("u", "ref_id"), ("t", "id"))))
        self.check_sql("SELECT t.label,t.doubled FROM t JOIN u ON t.id=u.ref_id")
        self.check_sql(
            "SELECT t.missing FROM t", 1054 if self.mysql else "42703", "COLUMN_NOT_FOUND"
        )
        self.check_sql("SELECT lag(k) OVER (ORDER BY id) FROM t")
        self.check_sql("SELECT lag(k) FROM t", 1064 if self.mysql else "42809", "WINDOW_REQUIRED")
        self.check_sql("WITH a AS (SELECT id FROM t), b AS (SELECT id FROM a) SELECT * FROM b")
        if self.mysql:
            self.mysql_cases()
        else:
            self.postgres_cases()
        self.assertEqual(self.checked, 13 if self.mysql else 16)
        self.repair_cases()
        print(
            f"{self.checked} live SQL cases passed in both modes; repair, unchanged and empty paths passed"
        )


if __name__ == "__main__":
    unittest.main(verbosity=2)
