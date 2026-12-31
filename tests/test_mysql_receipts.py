"""Implicit grouping and candidate-only warning vetoes for MySQL 8.0.28."""

import unittest
from unittest.mock import MagicMock

from compare_grouping_mysql import SCHEMA

from postsqlfix.api.validator_api import verified_output
from postsqlfix.core.sql_parser import parse_mysql_query
from postsqlfix.repair.alignment import _has_rows
from postsqlfix.repair.feedback import infrastructure, observe, sql_failure
from postsqlfix.repair.repair_executor import CONCAT_CUT, INCOMPLETE_WARNINGS, MySQLExecutor
from postsqlfix.validation.mysql_blocks import block_issues


class WarningReceipt(unittest.TestCase):
    sql = "SELECT GROUP_CONCAT(t.b) FROM t"

    def setUp(self):
        self.db = MySQLExecutor({})
        self.db.conn = MagicMock()
        self.cursor = self.db.conn.cursor.return_value.__enter__.return_value

    def test_original_and_candidate_have_different_obligations(self):
        self.cursor.warning_count = 1
        cut = [("Warning", 1260, "Row 2 was cut by GROUP_CONCAT()")]
        self.cursor.fetchall.side_effect = [
            [("short",)],
            [("short",)],
            cut,
            [("short",)],
            cut,
            [("short",)],
            cut,
        ]
        self.assertEqual(observe(self.db, self.sql), ([("short",)], None))
        self.assertEqual(observe(self.db, self.sql, candidate=True), (None, CONCAT_CUT))
        self.assertEqual(
            verified_output("old", "1054", self.sql, object(), self.db), ("old", "1054")
        )
        self.assertIsNone(_has_rows(self.db, self.sql, mysql_candidate=True))
        self.assertFalse(sql_failure(CONCAT_CUT))
        self.assertEqual(self.cursor.execute.call_args.args, ("SHOW WARNINGS",))

    def test_warning_list_must_be_complete_and_specific(self):
        other = ("Warning", 1292, "not a truncation of GROUP_CONCAT")
        for count, warnings, expected in [
            (0, [], None),
            (0, [other], INCOMPLETE_WARNINGS),
            (1, [other], None),
            (1, [], INCOMPLETE_WARNINGS),
            (2, [other], INCOMPLETE_WARNINGS),
            (None, [], INCOMPLETE_WARNINGS),
            (2, [other, ("Warning", 1260, "localized")], CONCAT_CUT),
        ]:
            self.cursor.warning_count = count
            self.cursor.fetchall.side_effect = [[("x",)], warnings]
            got = self.db.execute_candidate(self.sql)
            self.assertEqual(got, (None, expected) if expected else ([("x",)], None))

    def test_no_warning_query_for_unrelated_sql(self):
        self.cursor.warning_count = 1
        self.cursor.fetchall.return_value = [(1,)]
        self.assertEqual(self.db.execute_candidate("SELECT 1"), ([(1,)], None))
        self.assertEqual(self.cursor.execute.call_args.args, ("SELECT 1",))


class ImplicitGroup(unittest.TestCase):
    def check_group(self, sql, expected):
        rules = {"only_full_group_by": True, "aggregate_context": True}
        issues = [
            e
            for e in block_issues(parse_mysql_query(sql), rules, SCHEMA, sql)
            if e.error_type == "MYSQL_GROUP_INPUT"
        ]
        self.assertEqual(bool(issues), expected, sql)
        return issues

    def test_fixed_and_varying(self):
        for pred in (
            "c=-1",
            "c=1+1",
            "1+1=c",
            "c=ABS(1)",
            "c=TRUE",
            "b>0 OR b<0",
            "c=CAST(1 AS SIGNED)",
        ):
            self.check_group("SELECT b,SUM(c) FROM t WHERE " + pred, True)
        for pred in (
            "b=-1",
            "b=1+1",
            "1+1=b",
            "b=ABS(1)",
            "a=TRUE",
            "a=1 AND (c<2 OR c>4)",
            "b=1 AND c=1+1",
        ):
            self.check_group("SELECT b,SUM(c) FROM t WHERE " + pred, False)
        self.check_group("SELECT b,SUM(c) FROM t WHERE b=1 OR b=1", False)
        self.check_group("SELECT b,SUM(c) OVER () FROM t", False)
        self.check_group("SELECT ANY_VALUE(b),SUM(c) FROM t", False)

    def test_projection_stars_have_no_group_edit_site(self):
        for star in ("*", "t.*"):
            sql = f"SELECT {star},COUNT(*) FROM t"
            issues = self.check_group(sql, True)
            self.assertNotIn("group_site", issues[0].context)
            self.check_group(sql + " WHERE a=1", False)
        self.check_group("SELECT COUNT(*) FROM t", False)

    def test_join_bound_does_not_grant_edits_or_assume_an_unfixed_key(self):
        base = "SELECT t.b,COUNT(*) FROM t JOIN u ON t.k=u.k WHERE "
        self.check_group(base + "t.a=1+1", False)
        self.check_group(base + "t.b=ABS(1)", False)
        self.check_group("SELECT t.b,COUNT(*) FROM t JOIN u ON t.a=u.k WHERE u.k=ABS(1)", False)
        for sql in (
            base + "t.c=ABS(1)",
            "SELECT t.b, COUNT(*) FROM t LEFT JOIN "
            "(SELECT k,m FROM u WHERE m=1 LIMIT 2) u ON u.k>t.c WHERE u.m=1",
        ):
            issues = self.check_group(sql, True)
            self.assertNotIn("group_site", issues[0].context)

    def test_1140_is_a_sql_receipt(self):
        err = "Error executing SQL: 1140 (42000): nonaggregated column 't.timeout'"
        self.assertFalse(infrastructure(err))
        self.assertTrue(sql_failure(err))
