import io
import unittest
from contextlib import redirect_stdout
from unittest.mock import Mock, patch

from postsqlfix.core.cqs import FormalSchema
from postsqlfix.repair.repair_context import RepairContext
from postsqlfix.repair.repair_executor import SQLiteExecutor
from postsqlfix.repair.repair_orchestrator import RepairOrchestrator


class SQLiteRepairLoopTests(unittest.TestCase):
    def setUp(self):
        self.db = SQLiteExecutor({"database": ":memory:"})
        self.db.connect()
        self.addCleanup(self.db.close)
        self.db.conn.executescript("""
            CREATE TABLE t(a INTEGER, b INTEGER, c INTEGER);
            INSERT INTO t VALUES(1,2,3),(0,8,9);
        """)
        columns = {"a", "b", "c"}
        self.schema = FormalSchema(
            {"t"}, {"t": columns}, {}, [], {("t", c): "INTEGER" for c in columns}
        )
        self.question = "Return all three values for rows with a positive first value."

    def run_repair(self, original, proposals, **settings):
        model = Mock()
        model.fix_sql.side_effect = proposals
        with redirect_stdout(io.StringIO()):
            worker = RepairOrchestrator(self.db, "sqlite", llm_client=model, **settings)
            context = RepairContext(
                query=self.question,
                original_sql=original,
                db_id="fixture",
                schema=self.schema,
                dialect="sqlite",
                execution_error=self.db.execute(original)[1],
            )
            with patch.object(
                worker, "_check_repair_transition", wraps=worker._check_repair_transition
            ) as verify:
                worker.repair(context)
        return (
            context,
            worker.monitor,
            [c.kwargs for c in model.fix_sql.call_args_list],
            verify.call_count,
        )

    def test_history_rejects_smaller_candidate_that_revives_a_binding(self):
        start = "SELECT t.xx, t.yy, t.zz FROM t WHERE t.a > 0"
        partial = start.replace("t.xx", "t.a")
        final = partial.replace("t.yy", "t.b").replace("t.zz", "t.c")
        regression = final.replace("t.a,", "t.xx,")
        ctx, monitor, calls, _ = self.run_repair(start, [partial, regression, final])
        self.assertEqual(ctx.repair_attempts, [partial, final])
        self.assertEqual(ctx.current_sql, final)
        self.assertEqual(self.db.conn.execute(final).fetchall(), [(1, 2, 3)])
        self.assertGreaterEqual(monitor.regression_intercept_count, 1)
        self.assertIn("previously resolved", calls[-1]["errors"])

    def test_alternative_join_paths_do_not_inflate_progress(self):
        original = "SELECT t.xx, t.yy, t.zz FROM t"
        partial = original.replace("t.xx", "t.a")
        equal_count = partial.replace("t.yy", "t.ww")
        good = partial.replace("t.yy", "t.b").replace("t.zz", "t.c")
        with patch.object(
            RepairOrchestrator, "_detect_missing_joins", return_value=["path A", "path B"]
        ):
            ctx, _, calls, _ = self.run_repair(original, [partial, equal_count, good])
        self.assertEqual(ctx.repair_attempts, [partial, good])
        self.assertIn("strictly decrease", calls[-1]["errors"])

    def test_executable_candidate_with_dropped_filter_is_rejected_and_checked_once(self):
        original = "SELECT t.xx FROM t WHERE t.a > 0"
        rejected = "SELECT t.a FROM t"
        good = "SELECT t.a FROM t WHERE t.a > 0"
        self.assertEqual(self.db.conn.execute(rejected).fetchall(), [(1,), (0,)])
        for temperature in (0.0, 0.5, 1.0):
            with self.subTest(temperature=temperature):
                ctx, _, calls, checks = self.run_repair(
                    original, [rejected, rejected.lower(), good], temperature=temperature
                )
                self.assertEqual(ctx.repair_attempts, [good])
                self.assertEqual(checks, 2)
                self.assertEqual([call["temperature"] for call in calls], [temperature] * 3)
                for retry in calls[1:]:
                    self.assertIn(self.question, retry["errors"])
                    self.assertIn("removed WHERE clause", retry["errors"])

    def test_budget_bounds_proposals_even_for_repeated_input(self):
        original = "SELECT t.xx FROM t"
        good = "SELECT t.a FROM t"
        for limit in (1, 3, 5):
            with self.subTest(limit=limit):
                ctx, monitor, calls, checks = self.run_repair(
                    original, [original] * limit + [good], max_candidates_per_state=limit
                )
                self.assertEqual(len(calls), limit)
                self.assertEqual(checks, 0)
                self.assertEqual(ctx.current_sql, original)
                self.assertEqual(monitor.liveness_termination_count, 1)
        for invalid in (0, -1, True, 2.5):
            with self.assertRaises(ValueError):
                RepairOrchestrator(
                    self.db, "sqlite", llm_client=Mock(), max_candidates_per_state=invalid
                )

    def test_give_up_literal_is_valid_sql(self):
        original = "SELECT t.xx FROM t WHERE 'Give up' <> ''"
        ctx, _, _, _ = self.run_repair(original, [original.replace("t.xx", "t.a")])
        self.assertEqual(ctx.current_sql, original.replace("t.xx", "t.a"))

    def test_multi_source_ambiguity_goes_to_the_proposer(self):
        self.db.conn.executescript(
            "CREATE TABLE other(a INTEGER, b INTEGER); INSERT INTO other VALUES(10, 2)"
        )
        self.schema.tables.add("other")
        self.schema.columns["other"] = {"a", "b"}
        original = "SELECT a FROM t JOIN other ON t.b = other.b"
        sql = original.replace("SELECT a", "SELECT other.a")
        self.question = "Return the value of a from the other table."
        ctx, _, calls, _ = self.run_repair(original, [sql])
        self.assertEqual(len(calls), 1)
        self.assertIn("source intended by the question", calls[0]["errors"])
        self.assertEqual(ctx.current_sql, sql)
        self.assertEqual(self.db.conn.execute(sql).fetchall(), [(10,)])

    def test_pure_lift_preserves_the_consumed_filter(self):
        original = "SELECT MAX(COUNT(t.b)) FROM t WHERE t.a > 0 GROUP BY t.c"
        good = "WITH g AS (SELECT COUNT(t.b) AS n FROM t WHERE t.a > 0 GROUP BY t.c) SELECT MAX(n) FROM g"
        dropped = good.replace(" WHERE t.a > 0", "")
        changed = good.replace("t.a > 0", "t.a = 0")
        ctx, _, calls, _ = self.run_repair(original, [dropped, changed, good])
        self.assertEqual(ctx.repair_attempts, [good])
        self.assertEqual(len(calls), 3)

    def test_lift_allows_configured_date_group_rewrite_and_rejects_another_group(self):
        self.db.conn.executescript("""
            CREATE TABLE schools(School TEXT, DOC INTEGER, OpenDate TEXT);
            INSERT INTO schools VALUES ('A',52,'1980-01-12'),('B',52,'1980-01-13'),('C',52,'1980-02-10');
        """)
        self.schema.tables.add("schools")
        self.schema.columns["schools"] = {"School", "DOC", "OpenDate"}
        original = """SELECT AVG(COUNT(schools.School)) AS MonthlyAverage FROM schools
            WHERE schools.DOC = 52 AND schools.OpenDate LIKE '1980%' GROUP BY MONTH(schools.OpenDate)"""
        good = """SELECT AVG(school_count) AS MonthlyAverage FROM (
            SELECT COUNT(schools.School) AS school_count FROM schools
            WHERE schools.DOC = 52 AND schools.OpenDate LIKE '1980%'
            GROUP BY strftime('%m', schools.OpenDate)) AS subquery"""
        wrong_group = good.replace("'%m'", "'%Y'")
        ctx, _, calls, _ = self.run_repair(original, [wrong_group, good])
        self.assertEqual(len(calls), 2)
        self.assertEqual(ctx.repair_attempts, [good])
        self.assertEqual(self.db.conn.execute(good).fetchall(), [(1.5,)])

    def test_cache_preserves_quoted_identifiers_and_literal_content(self):
        key = RepairOrchestrator._sql_state_key
        self.assertEqual(key("SELECT a FROM t", "sqlite"), key("select  a  FROM t", "sqlite"))
        self.assertNotEqual(key("SELECT 'a b'", "sqlite"), key("SELECT 'a  b'", "sqlite"))
        self.assertNotEqual(key('SELECT "A"', "sqlite"), key('SELECT "a"', "sqlite"))
