"""Exercise the installed wheel against one disposable CI service."""

import os
import unittest
from contextlib import closing
from unittest.mock import Mock, patch

from postsqlfix import FormalSchema, repair_query, validate
from postsqlfix.api.validator_api import verified_output
from postsqlfix.repair.llm_client import LLMClient
from postsqlfix.repair.repair_context import RepairContext
from postsqlfix.repair.repair_executor import CONCAT_CUT, MySQLExecutor, PostgreSQLExecutor
from postsqlfix.repair.repair_orchestrator import RepairOrchestrator

DDL = (
    "CREATE TABLE t(id INT PRIMARY KEY, k INT, total_amount INT, label VARCHAR(40), "
    "doubled INT GENERATED ALWAYS AS (total_amount * 2) STORED)",
    "CREATE TABLE u(id INT PRIMARY KEY, k INT, ref_id INT, FOREIGN KEY(ref_id) REFERENCES t(id))",
    "CREATE TABLE detail(id INT PRIMARY KEY, uid INT, qty INT, FOREIGN KEY(uid) REFERENCES u(id))",
    "INSERT INTO t(id,k,total_amount,label) VALUES (1,7,42,'alpha'),(2,7,90,'beta')",
    "INSERT INTO u VALUES (3,7,1)",
    "INSERT INTO detail VALUES (4,3,2),(5,3,3),(6,NULL,7)",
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
        self.traces = 0
        self.observations = set()

    def snapshot(self):
        return FormalSchema.from_connection(
            self.db.conn, dialect=self.engine, tables=["t", "u", "detail"]
        )

    def check_sql(self, sql, error=None, diagnostic=None):
        key = (
            sql,
            self.schema.dialect_config.sql_mode,
            tuple(self.schema.dialect_metadata.get("overloads", ())),
        )
        self.assertNotIn(key, self.observations)
        self.observations.add(key)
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

    def binding_pair(self, sql, ref):
        self.assertEqual(sql.count(ref), 1)
        with self.subTest(sql=sql):
            self.check_sql(sql)
            broken = sql.replace(ref, ref.split(".")[0] + ".missing")
            self.check_sql(broken, 1054 if self.mysql else "42703", "COLUMN_NOT_FOUND")

    def cte_cases(self):
        # Different producers export the same two-column interface. Check both
        # a legal use and a reference to a column outside the interface.
        bodies = (
            "r AS (SELECT id,k FROM t WHERE total_amount>0)",
            "a AS (SELECT id,k FROM t), r AS (SELECT * FROM a)",
            "a AS (SELECT id,k FROM t), b AS (SELECT * FROM a), r AS (SELECT * FROM b)",
            "a AS (SELECT id,k FROM t), b AS (SELECT ref_id FROM u), r AS (SELECT a.id,a.k FROM a JOIN b ON b.ref_id=a.id)",
            "r AS (SELECT t.id,t.k FROM t LEFT JOIN u ON u.ref_id=t.id WHERE u.id IS NULL)",
            "a AS (SELECT id,k FROM t), r AS (SELECT a.id,a.k FROM a WHERE EXISTS (SELECT 1 FROM u WHERE u.ref_id=a.id))",
            "r AS (SELECT id,k FROM t UNION ALL SELECT id,k FROM u)",
            "r AS (SELECT k AS id, SUM(total_amount) AS k FROM t GROUP BY k)",
            "r AS (SELECT id, ROW_NUMBER() OVER (PARTITION BY k ORDER BY id) AS k FROM t)",
            "r AS (SELECT x.id,x.k FROM (SELECT id,k FROM t) x)",
            "r(id,k) AS (SELECT ref_id, id FROM u)",
            "RECURSIVE r(id,k) AS (SELECT 1,1 UNION ALL SELECT id+1,k+1 FROM r WHERE id<3)",
        )
        for body in bodies:
            self.binding_pair(f"WITH {body} SELECT r.id FROM r", "r.id")
            self.binding_pair(f"WITH {body} SELECT * FROM r WHERE r.k>0", "r.k")
        # A declared column in the outer result cannot hide a broken input.
        for body, ref in [
            ("a AS (SELECT t.id FROM t), r AS (SELECT * FROM a)", "t.id"),
            ("a AS (SELECT t.id FROM t), r AS (SELECT a.id FROM a)", "a.id"),
            (
                "r AS (SELECT t.id FROM t WHERE EXISTS (SELECT 1 FROM u WHERE u.ref_id=t.id))",
                "u.ref_id",
            ),
            ("r AS (SELECT t.id FROM t UNION ALL SELECT u.id FROM u)", "u.id"),
            ("r AS (SELECT x.id FROM (SELECT id FROM t) x)", "x.id"),
            ("RECURSIVE r(id) AS (SELECT 1 UNION ALL SELECT r.id+1 FROM r WHERE id<3)", "r.id"),
        ]:
            self.binding_pair(f"WITH {body} SELECT * FROM r", ref)

    def join_cases(self):
        # Exercise both endpoints independently, then the projection and filter.
        relations = (
            ("t", "u", "id", "ref_id", "total_amount"),
            ("u", "detail", "id", "uid", "ref_id"),
            ("t", "t", "k", "k", "doubled"),
            ("(SELECT id,k FROM t)", "u", "id", "ref_id", "k"),
            ("t", "(SELECT ref_id,id FROM u)", "id", "ref_id", "k"),
        )
        for left, right, lk, rk, field in relations:
            for join in ("INNER", "LEFT", "RIGHT"):
                prefix = f"FROM {left} a {join} JOIN {right} b"
                edge = f"a.{lk}=b.{rk}"
                self.binding_pair(f"SELECT 1 {prefix} ON {edge}", f"a.{lk}")
                self.binding_pair(f"SELECT 1 {prefix} ON b.{rk}=a.{lk}", f"b.{rk}")
                self.binding_pair(f"SELECT a.{field} {prefix} ON {edge}", f"a.{field}")
                self.binding_pair(f"SELECT * {prefix} ON {edge} WHERE b.id IS NOT NULL", "b.id")
        for how in ("JOIN", "LEFT JOIN"):
            for lhs, rhs in (("t.id", "u.ref_id"), ("u.id", "detail.uid")):
                for ref in (lhs, rhs):
                    edge = f"{lhs}={rhs}" if ref == lhs else f"{rhs}={lhs}"
                    first = edge if lhs == "t.id" else "u.ref_id=t.id"
                    second = edge if lhs == "u.id" else "u.id=detail.uid"
                    predicate = "detail.qty>0" if lhs == "t.id" else "t.id=1"
                    self.binding_pair(
                        f"SELECT t.label,detail.qty FROM t {how} u ON {first} {how} detail ON {second} WHERE {predicate}",
                        ref,
                    )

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
        for sql in (
            "WITH a AS (SELECT k AS x FROM t UNION ALL SELECT k FROM u), "
            "b AS (SELECT x AS y, count(*) FROM a GROUP BY x) SELECT y FROM b",
            "SELECT label AS result, count(*) FROM t GROUP BY label",
            "SELECT label AS result, count(*) FROM t GROUP BY result",
            "SELECT label AS result, count(*) FROM t GROUP BY 1",
            "SELECT label FROM t WHERE id IN (SELECT ref_id FROM u) GROUP BY id",
            "SELECT k, sum(sum(total_amount)) OVER (ORDER BY k) FROM t GROUP BY k",
            "SELECT k, sum(total_amount) FILTER (WHERE id>0) FROM t GROUP BY k",
            "SELECT k+1 AS result, count(*) FROM t GROUP BY k+1",
            "SELECT t.k+1 FROM t GROUP BY k+1",
            "SELECT k FROM t GROUP BY (t.k)",
            "SELECT k, (SELECT max(id) FROM u) FROM t GROUP BY k",
        ):
            self.check_sql(sql)
        for sql in (
            "WITH t AS (SELECT id,k FROM u) SELECT id,k FROM t GROUP BY id",
            "WITH a AS (SELECT k, label FROM t GROUP BY k) SELECT * FROM a",
            "SELECT a.label FROM t a JOIN t b ON a.id=b.id GROUP BY b.id",
            "SELECT label AS k, count(*) FROM t GROUP BY k",
            "SELECT label AS result, count(*) FROM t GROUP BY 2-1",
            "SELECT k, sum(total_amount) OVER (ORDER BY k) FROM t GROUP BY k",
            "SELECT k, count(*) FROM t GROUP BY k HAVING id>0",
            "SELECT k, count(*) FROM t GROUP BY k+1",
        ):
            self.check_sql(sql, "42803", "GROUP_BY_INCONSISTENCY")
        self.check_sql(
            "WITH a AS (SELECT id FROM t UNION ALL SELECT id FROM u), "
            "b AS (SELECT missing FROM a) SELECT * FROM b",
            "42703",
            "COLUMN_NOT_FOUND",
        )
        self.check_sql(
            "WITH a AS (SELECT id FROM absent) SELECT * FROM a", "42P01", "TABLE_NOT_FOUND"
        )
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
        self.cur.execute("CREATE TABLE stock(id INT PRIMARY KEY, code INT UNIQUE, made DATE)")
        self.cur.execute(
            "CREATE TABLE sample(id INT PRIMARY KEY, sku INT REFERENCES stock(code), span TEXT)"
        )
        self.cur.execute("INSERT INTO stock VALUES (9,40,'2024-05-07'),(40,9,'2023-11-12')")
        self.cur.execute("INSERT INTO sample VALUES (1,40,'01:30.000'),(2,40,'42'),(3,NULL,NULL)")
        self.typed = FormalSchema.from_connection(
            self.db.conn, dialect="postgres", tables=["stock", "sample"]
        )
        self.db.conn.autocommit = False

    def repair_cases(self):
        if not self.mysql:
            self.postgres_receipts()
            self.postgres_plans()
            for sql, expected in (
                ("SELECT `label` FROM t WHERE id=1", [("alpha",)]),
                ("SELECT u.bad FROM u JOIN t ON u.bad=t.id WHERE t.id=1", [(1,)]),
                ("SELECT ROUND(CAST((SELECT total_amount FROM t WHERE id=1) AS FLOAT),2)", [(42,)]),
            ):
                with (
                    self.subTest(sql=sql),
                    patch.object(LLMClient, "fix_sql", return_value="give up") as proposer,
                ):
                    result = repair_query(sql, executor=self.db, schema=self.schema)
                    self.assertEqual(result.status, "repaired", result)
                    proposer.assert_not_called()
                    self.assertEqual(self.db.execute(result.sql), (expected, None))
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

    def postgres_plans(self):
        cases = (
            (
                self.schema,
                "SELECT t.label,detail.qty FROM t JOIN detail ON t.id=detail.ref_id "
                "ORDER BY detail.qty",
                [("alpha", 2), ("alpha", 3)],
            ),
            (
                self.schema,
                "SELECT parent_key, COUNT(*) FROM detail WHERE parent_key IN "
                "(SELECT parent_key FROM u WHERE k=7 UNION SELECT parent_key "
                "FROM u WHERE k=6) GROUP BY parent_key",
                [(3, 2)],
            ),
            (
                self.schema,
                "SELECT uid, MAX(SUM(qty)) AS m FROM detail WHERE uid IS NOT NULL "
                "GROUP BY uid ORDER BY m LIMIT 1",
                [(3, 5)],
            ),
            (
                self.typed,
                "SELECT s.id, p.id FROM sample s JOIN stock p ON s.stock_id=p.id ORDER BY s.id",
                [(1, 9), (2, 9)],
            ),
            (
                self.typed,
                "SELECT YEAR(made), MONTH(made) FROM stock WHERE made LIKE '2024%'",
                [(2024, 5)],
            ),
            (self.typed, "SELECT AVG(span) FROM sample", [(66,)]),
        )
        for schema, sql, rows in cases:
            with (
                self.subTest(sql=sql),
                patch.object(LLMClient, "fix_sql", return_value="give up") as propose,
            ):
                self.assertTrue(self.db.execute(sql)[1])
                result = repair_query(sql, executor=self.db, schema=schema)
                self.assertEqual(result.status, "repaired", result)
                propose.assert_not_called()
                self.assertEqual(self.db.execute(result.sql), (rows, None), result.sql)
        sql = "SELECT label FROM detail ORDER BY qty LIMIT 1"
        good = (
            "SELECT a.label FROM detail d INNER JOIN u b ON b.id=d.uid "
            "INNER JOIN t a ON a.id=b.ref_id ORDER BY d.qty LIMIT 1"
        )
        self.trace(
            sql,
            [good.replace("a.id=b.ref_id", "a.id=b.id"), good.replace("d.qty", "d.id"), good],
            [False, False, True],
            rows=[("alpha",)],
        )
        reversed_path = (
            "SELECT a.label FROM t a JOIN u b ON a.id=b.ref_id "
            "JOIN detail d ON b.id=d.uid ORDER BY d.qty LIMIT 1"
        )
        self.trace(
            sql,
            [reversed_path.replace("JOIN u", "LEFT JOIN u"), reversed_path],
            [False, True],
            rows=[("alpha",)],
        )

    def postgres_receipts(self):
        # SQLSTATEs license distinct local operators. Each action
        # must still pass normal progress, budget and publication checks.
        for sql, expected in (
            ("SELECT 5 / count(*) FROM t WHERE id=99", [(None,)]),
            ("SELECT id FROM t WHERE id=(SELECT id FROM t) ORDER BY id", [(1,), (2,)]),
        ):
            result = repair_query(sql, executor=self.db, schema=self.schema)
            self.assertEqual(
                (result.status, result.attempts, result.model_requests), ("repaired", 1, 0), result
            )
            self.assertEqual(self.db.execute(result.sql), (expected, None))
        for sql in (
            "SELECT NOT (id=(SELECT id FROM t)) FROM t",
            "SELECT id FROM t WHERE NOT (id=(SELECT id FROM t))",
            "SELECT 1/count(*),2/count(*) FROM t WHERE id=99",
        ):
            result = repair_query(sql, executor=self.db, schema=self.schema)
            self.assertEqual((result.status, result.sql), ("unresolved", sql), result)
        sql = "SELECT count(t.bad)/count(*) FROM t WHERE id=99"
        with patch.object(
            LLMClient, "fix_sql", return_value=sql.replace("t.bad", "t.id")
        ) as propose:
            limited = repair_query(sql, executor=self.db, schema=self.schema, max_attempts=1)
            self.assertEqual((limited.status, limited.sql), ("unresolved", sql))
            propose.assert_called_once()
            propose.reset_mock()
            full = repair_query(sql, executor=self.db, schema=self.schema, max_attempts=2)
            propose.assert_called_once()
            self.assertEqual((full.status, full.attempts), ("repaired", 2), full)
            self.assertEqual(self.db.execute(full.sql), ([(None,)], None))

    def trace(self, sql, drafts, decisions, rows=None, stop="success"):
        self.traces += 1
        _, err = self.db.execute(sql)
        self.assertTrue(err)
        model = Mock(spec=LLMClient)
        model.fix_sql.side_effect = drafts
        ctx = RepairContext(
            "Q",
            sql,
            "test",
            self.schema,
            execution_error=err,
            max_iterations=5,
            dialect=self.engine,
        )
        loop = RepairOrchestrator(
            self.db,
            self.engine,
            llm_client=model,
            dialect_config=self.schema.dialect_config,
            max_candidates_per_state=5,
            k_max=7,
        )
        loop.repair(ctx)
        events = loop.audit["events"]
        self.assertEqual(loop.audit["stop"], stop)
        self.assertEqual(model.fix_sql.call_count, len(decisions))
        self.assertEqual(len(events), len(decisions))
        committed = [sql]
        attempt = 1
        for event, draft, accept in zip(events, drafts, decisions):
            self.assertEqual(
                (event["state"], event["attempt"], event["accepted"]),
                (len(committed) - 1, attempt, accept),
                event,
            )
            if accept:
                committed.append(draft)
                attempt = 1
            else:
                attempt += 1
        steps = loop.monitor.steps
        self.assertEqual([s.sql for s in steps], committed)
        for prev, current in zip(steps, steps[1:]):
            self.assertLess(len(current.error_objects), len(prev.error_objects))
        output = verified_output(sql, err, ctx.current_sql, loop, self.db)
        if stop == "success":
            self.assertEqual(output, (committed[-1], None))
            self.assertEqual(self.db.execute(output[0]), (rows, None))
            self.assertEqual(
                verified_output(sql, err, output[0] + " LIMIT 1", loop, self.db), (sql, err)
            )
        else:
            self.assertEqual(output, (sql, err))
        return events

    def monitor_cases(self):
        for source, unsafe, valid, bad_count, expected in (
            ("SELECT COUNT(*) FROM t WHERE bad=id", "t.id", "k", 2, 0),
            (
                "SELECT COUNT(*) FROM t a WHERE EXISTS (SELECT 1 FROM u b WHERE b.ref_id=a.bad)",
                "b.id",
                "a.id",
                0,
                1,
            ),
        ):
            site = "a.bad" if "a.bad" in source else "bad"
            wrong, good = (source.replace(site, value) for value in (unsafe, valid))
            self.assertEqual(self.db.execute(wrong), ([(bad_count,)], None))
            with patch.object(self.db, "execute", wraps=self.db.execute) as run:
                self.trace(source, [wrong, good], [False, True], rows=[(expected,)])
                self.assertNotIn(wrong, [c.args[0] for c in run.call_args_list])
        sql = "SELECT t.xx,t.yy FROM t WHERE id=1"
        partial = sql.replace("xx", "label")
        final = partial.replace("yy", "total_amount")
        same = sql.replace("xx", "rr")
        rows = [("alpha", 42)]
        self.trace(
            sql,
            [same, partial, sql.replace("yy", "total_amount"), final],
            [False, True, False, True],
            rows,
        )
        self.trace(sql, [same] * 4 + [partial, final], [False] * 4 + [True, True], rows)
        self.trace(sql, [partial, "give up"], [True, False], stop="abstained")
        # The second draft reduces the error count from two to one but brings xx back.
        three = sql.replace("t.yy", "t.yy,t.zz")
        first = three.replace("xx", "label")
        second = first.replace("yy", "total_amount")
        last = second.replace("zz", "id")
        events = self.trace(
            three,
            [first, last.replace("label", "xx"), second, last],
            [True, False, True, True],
            [("alpha", 42, 1)],
        )
        self.assertIn("reintroduces", events[1]["reason"])
        one = "SELECT t.xx FROM t WHERE id=1"
        fixed = one.replace("xx", "label")
        wrong = fixed.replace("id=1", "id=2")
        self.trace(one, [wrong, fixed], [False, True], [("alpha",)])
        self.trace(one, [wrong] * 5 + [fixed], [False] * 5, stop="state_limit")
        join = "SELECT t.xx FROM t JOIN u ON t.id=u.ref_id WHERE u.id=3"
        fixed = join.replace("xx", "label")
        for condition in ("t.k=u.k", "t.id=t.id"):
            wrong = fixed.replace("t.id=u.ref_id", condition)
            self.assertIsNone(self.db.execute(wrong)[1])
            self.trace(join, [wrong, fixed], [False, True], [("alpha",)])
        for original in (f"WITH a AS ({sql}) SELECT * FROM a", join.replace("t.xx", "t.xx,t.yy")):
            first = original.replace("xx", "label")
            self.trace(original, [first, first.replace("yy", "total_amount")], [True, True], rows)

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
        self.cte_cases()
        self.join_cases()
        if self.mysql:
            self.mysql_cases()
        else:
            self.postgres_cases()
        self.assertEqual(self.checked, 209 if self.mysql else 233)
        self.repair_cases()
        self.monitor_cases()
        self.assertEqual(self.traces, 12 if self.mysql else 14)
        print(
            f"{self.checked} live SQL cases passed in both modes, {self.traces} monitor traces, repair, unchanged and empty paths passed"
        )


if __name__ == "__main__":
    unittest.main(verbosity=2)
