import unittest

from postsqlfix.diagnostics.dialect.loader import load_dialect_config
from postsqlfix.validation.mysql_functions import confirmed_issue
from postsqlfix.validation.mysql_rules import apply_mysql_edits


class MySQLDateSpans(unittest.TestCase):
    receipt = "1305 (42000): FUNCTION db.strftime does not exist"

    def plan(self, sql, observed=None):
        config = load_dialect_config("mysql")
        issue = confirmed_issue(sql, config, self.receipt, observed or self.receipt)
        return apply_mysql_edits(sql, [issue]) if issue else None

    def test_joint_spans_keep_every_other_token(self):
        sql = (
            "SELECT strftime('%Y',a.d), 'strftime' FROM t a "
            "WHERE strftime('%Y-%m',a.d) = '2019-01' AND a.id > 2"
        )
        expected = (
            "SELECT DATE_FORMAT(a.d, '%Y'), 'strftime' FROM t a "
            "WHERE DATE_FORMAT(a.d, '%Y-%m') = '2019-01' AND a.id > 2"
        )
        self.assertEqual(self.plan(sql), expected)

    def test_no_inference_from_permissions_or_stale_receipt(self):
        sql = "SELECT strftime('%Y',d) FROM t"
        self.assertEqual(self.plan(sql), "SELECT DATE_FORMAT(d, '%Y') FROM t")
        for receipt in ("1370 (42000): execute command denied", self.receipt.replace("db.", "x.")):
            self.assertIsNone(self.plan(sql, receipt))

    def test_no_partial_or_shadowed_rewrite(self):
        for call in (
            "other.strftime('%Y',d)",
            "`strftime`('%Y',d)",
            "strftime('%M',d)",
            "strftime('%Y',d,'unixepoch')",
            "strftime('%Y',f(d))",
            "strftime /* gap */ ('%Y',d)",
            "strftime('%Y',strftime('%Y',d))",
        ):
            with self.subTest(call=call):
                self.assertIsNone(self.plan("SELECT strftime('%Y',d), " + call + " FROM t"))
