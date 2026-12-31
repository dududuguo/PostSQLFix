"""Offline regression cases for mysql implicit group."""

import io
import unittest
from contextlib import redirect_stdout
from unittest.mock import Mock

from compare_implicit_group_mysql import FIXTURE, diagnosed, rendered, schema

from postsqlfix.api.validator_api import verified_output
from postsqlfix.core.sql_parser import parse_mysql_query
from postsqlfix.diagnostics.dialect.loader import load_dialect_config
from postsqlfix.repair.mysql_close import final_plans
from postsqlfix.repair.mysql_grouped_window import peer_count
from postsqlfix.repair.repair_context import RepairContext
from postsqlfix.repair.repair_orchestrator import RepairOrchestrator
from postsqlfix.validation.bindings import scope_sources
from postsqlfix.validation.mysql_blocks import block_issues
from postsqlfix.validation.mysql_grouping import varying_columns

NEW, OLD = "MYSQL_IMPLICIT_GROUP", "MYSQL_GROUP_INPUT"


class DecisionTable(unittest.TestCase):
    def test_every_decision(self):
        count = 0
        for keys, where, bits in rendered():
            sql = f"SELECT COUNT(*) FROM x{where}"
            tree = parse_mysql_query(sql)
            scopes, _ = scope_sources(tree)
            found = varying_columns(tree, scopes[next(iter(scopes))], schema({"x": keys}))
            varying = found[1] if found else set()
            self.assertEqual("".join(str(int(c in varying)) for c in "pqs"), bits, (keys, sql))
            count += 1
        self.assertEqual(count, 2304)


class Observed(unittest.TestCase):
    def test_recorded_statements(self):
        seen = {NEW: 0, OLD: 0, "": 0}
        catalog = schema()
        for line in FIXTURE.read_text(encoding="utf8").splitlines():
            code, sql = line.split("\t")
            kind = diagnosed(sql, catalog)
            seen[kind] += 1
            # The catalog omits the generated column and nullable key of g.
            if kind == NEW or (kind and "FROM g" not in sql):
                self.assertEqual(code, "1140", sql)
        self.assertGreater(seen[NEW], 100)

    def table(self, kind, statements, catalog=None):
        for sql in statements:
            with self.subTest(sql=sql):
                self.assertEqual(diagnosed(sql, catalog or schema()), kind)

    def test_reported(self):
        self.table(
            NEW,
            [
                "SELECT t.b, SUM(t.c) FROM t WHERE (t.c = 1 OR t.k = 1)",
                "SELECT t.b, COUNT(*) FROM t WHERE t.b > 1 AND ABS(t.c) = 1",
                "SELECT t.b, SUM(t.c) OVER (), COUNT(*) FROM t WHERE (t.c = 1 OR t.k = 1)",
                "SELECT t.b FROM t WHERE (t.c = 1 OR t.k = 1) HAVING COUNT(*) > 1",
                "SELECT CASE WHEN COUNT(*) > 1 THEN b END FROM t WHERE 1 = 1 AND c + 1 = 2",
                "SELECT w.h, COUNT(*) FROM w WHERE (w.i = 1 OR w.i > 1) AND w.id > 3 AND w.id <> 5",
                "SELECT g.x, COUNT(*) FROM g WHERE (g.b = 1 OR g.u = 1)",
            ],
        )

    def test_left_to_the_engine(self):
        self.table(
            "",
            [
                # Accepted by MySQL.
                "SELECT g.x, COUNT(*) FROM g WHERE g.b = 1 AND (g.a = 1 OR g.u = 1)",
                "SELECT t.b, COUNT(*) FROM t WHERE t.b > 1 AND ABS(t.c) = 1 AND t.a = 1",
                "SELECT t.b, COUNT(*) FROM t WHERE NOT t.a",
                "SELECT t.b, COUNT(*) FROM t WHERE NOT t.a <> 1",
                "SELECT t.b, COUNT(*) FROM t WHERE NOT (t.b <> 1 OR t.c <> 1)",
                "SELECT t.b, COUNT(*) FROM t WHERE NOT (NOT NOT t.a OR t.c > 1)",
                "SELECT ANY_VALUE(t.b), COUNT(*) FROM t WHERE (t.c = 1 OR t.k = 1)",
                "SELECT COUNT(*) FROM t WHERE (t.c = 1 OR t.k = 1) ORDER BY t.b",
                # 1140, but the column is read, bounded on both sides, or its key is read.
                "SELECT t.b, COUNT(*) FROM t WHERE (t.b = 1 OR t.k = 1)",
                "SELECT t.b, COUNT(*) FROM t WHERE t.b > 1 AND t.b < 9 AND ABS(t.c) = 1",
                "SELECT t.b, COUNT(*) FROM t WHERE (t.a = 1 OR t.k = 1)",
                "SELECT t.b, COUNT(*) FROM t WHERE (t.c = 1 OR t.k = 1) AND t.c <=> 1",
                "SELECT t.b, COUNT(*) FROM t WHERE (t.c = 1 OR t.k = (SELECT MAX(p) FROM v))",
                "SELECT t.b, COUNT(*) FROM t WHERE (t.c = 1 OR RAND() < 2)",
            ],
        )
        # varying_columns leaves joins alone. implicit_unfixed reports this one.
        self.table(
            OLD,
            [
                "SELECT t.b, COUNT(*) FROM t JOIN v ON t.c = v.p WHERE (t.c = 1 OR t.k = 1)",
                "SELECT t.b, COUNT(*) FROM t WHERE NOT NOT t.b",
                "SELECT t.b, COUNT(*) FROM t WHERE NOT (t.b IS NOT NULL)",
            ],
        )
        # Keys were not collected.
        self.table("", ["SELECT t.b, SUM(t.c) FROM t WHERE (t.c = 1 OR t.k = 1)"], schema({}))

    def test_aggregate_of_an_outer_block(self):
        """MySQL runs this. SUM(t.c) belongs to the outer query."""
        self.table(
            "",
            [
                "SELECT t.k, (SELECT CONCAT(v.p, SUM(t.c)) FROM v WHERE (v.q = 1 OR v.q = 2)) "
                "FROM t GROUP BY t.k"
            ],
        )


class Permissions(unittest.TestCase):
    def setUp(self):
        with redirect_stdout(io.StringIO()):
            self.cfg = load_dialect_config("mysql", profile="beaver")

    def issues(self, sql):
        return list(block_issues(parse_mysql_query(sql), self.cfg.structural_rules, schema(), sql))

    def test_report_offers_no_plan(self):
        where = " WHERE (t.c = 1 OR t.k = 1)"
        peers = "SELECT t.a, COUNT(t.b) - SUM(t.k) OVER (PARTITION BY t.b) + AVG(t.k) OVER (PARTITION BY t.b) AS r FROM t"
        for sql in ("SELECT t.b, SUM(t.c) FROM t", peers):
            before, after = self.issues(sql), self.issues(sql + where)
            self.assertEqual({e.error_type for e in before}, {OLD})
            self.assertTrue(
                peer_count(sql, before, self.cfg) or final_plans(sql, before, schema(), self.cfg)
            )
            self.assertEqual({e.error_type for e in after}, {NEW})
            self.assertFalse(final_plans(sql + where, after, schema(), self.cfg))
            self.assertIsNone(peer_count(sql + where, after, self.cfg))

    def repair(self, sql, draft, replies):
        db, model = Mock(), Mock(spec=["fix_sql"])
        db.execute.side_effect = lambda q: replies(" ".join(q.split()))
        model.fix_sql.return_value = draft
        error = replies(sql)[1]
        with redirect_stdout(io.StringIO()):
            loop = RepairOrchestrator(db, "mysql", llm_client=model, dialect_config=self.cfg)
            context = loop.repair(RepairContext("q", sql, "psf", schema(), execution_error=error))
            final, _ = verified_output(sql, error, context.current_sql, loop, db)
        return " ".join(final.split()), [
            " ".join(c.args[0].split()) for c in db.execute.call_args_list
        ]

    def test_bad_draft_is_not_executed(self):
        sql = "SELECT t.b, SUM(t.zz) FROM t WHERE (t.c = 1 OR t.k = 1)"
        draft = sql.replace("zz", "c")
        final, executed = self.repair(
            sql,
            draft,
            lambda q: (
                None,
                "Error executing SQL: 1054 (42S22): Unknown column 't.zz' in 'field list'",
            ),
        )
        self.assertEqual(final, sql)
        self.assertNotIn(draft, executed)

    def test_union_arm_still_follows_the_engine(self):
        sql = "SELECT t.b, SUM(t.zz) AS s FROM t WHERE (t.c = 1 OR t.k = 1) UNION ALL SELECT v.p, v.q FROM v"
        draft = sql.replace("zz", "c")
        fixed = draft.replace(" UNION", " GROUP BY t.b UNION")

        def replies(q):
            if "zz" in q:
                return (
                    None,
                    "Error executing SQL: 1054 (42S22): Unknown column 't.zz' in 'field list'",
                )
            if q == draft:
                return None, (
                    "Error executing SQL: 1140 (42000): In aggregated query without GROUP BY, expression #1 "
                    "of SELECT list contains nonaggregated column 'psf.t.b'; this is incompatible with "
                    "sql_mode=only_full_group_by"
                )
            return [(1, 1)], None

        self.assertEqual(diagnosed(draft, schema()), "")
        self.assertEqual(self.repair(sql, draft, replies)[0].replace("`", ""), fixed)


if __name__ == "__main__":
    unittest.main()
