import unittest
from types import SimpleNamespace as Obj
from unittest.mock import Mock

from postsqlfix.repair.beaver_client import BeaverClient


def reply(value, finish="stop"):
    return Obj(
        choices=[Obj(message=Obj(content=value), finish_reason=finish)],
        usage=Obj(prompt_tokens=12, completion_tokens=2, total_tokens=14),
    )


class EntryGuard(unittest.TestCase):
    def test_mysql_rollup_cte_is_a_select(self):
        from postsqlfix.public import _single_select

        prefix = "WITH t AS (SELECT 1 AS a), rollup AS (SELECT a FROM t) "
        query = prefix + "SELECT a FROM rollup"
        self.assertTrue(_single_select(query, "mysql"))
        for sql in [
            query + "; DELETE FROM t",
            prefix + "DELETE FROM t",
            prefix + "SELECT a INTO dst FROM rollup",
        ]:
            self.assertFalse(_single_select(sql, "mysql"))


class BeaverRequests(unittest.TestCase):
    def setUp(self):
        self.c = BeaverClient(model="synthetic", seed=47)
        self.c._client = Mock()
        self.send = self.c._client.chat.completions.create

    def test_menus_and_usage(self):
        self.send.side_effect = [
            reply("B"),
            reply("NONE"),
            reply("1"),
            reply("0"),
            reply("D"),
            reply("A", "length"),
        ]
        self.assertEqual(self.c.choose_lookup("menu", 1.0, option_count=2), 2)
        self.assertEqual(self.c.choose_lookup("menu", 1.0, option_count=2), 0)
        self.assertEqual(self.c.choose_field("field", 1), 1)
        self.assertEqual(self.c.choose_group("group"), 0)
        self.assertIsNone(self.c.choose_lookup("menu", 1, option_count=2))
        self.assertIsNone(self.c.choose_lookup("menu", 1, option_count=2))
        calls = [r.kwargs for r in self.send.call_args_list]
        self.assertEqual(calls[0]["extra_body"]["structured_outputs"]["choice"], ["A", "B", "NONE"])
        self.assertEqual(calls[2]["temperature"], 0.0)
        self.assertEqual([r["seed"] for r in calls], list(range(47, 53)))
        self.assertEqual((self.c.prompt_tokens, self.c.completion_tokens), (72, 12))

    def test_retry_and_truncation(self):
        self.send.side_effect = [
            reply("<ans>SELECT 1</ans>"),
            reply("SELECT 2", "length"),
            reply("give up"),
        ]
        for i, expected in [(0, "SELECT 1"), (1, None), (3, "give up")]:
            self.assertEqual(self.c.fix_sql("", "", "spec", retry_count=i), expected)
        calls = [r.kwargs for r in self.send.call_args_list]
        self.assertEqual([r["top_p"] for r in calls], [0.65, 0.95, 0.95])
        self.assertIn("Never return", calls[2]["messages"][0]["content"])
        self.assertNotIn("max_tokens", calls[0])

    def test_no_model(self):
        self.c.model = None
        self.assertIsNone(self.c.choose_group("menu"))
        self.assertEqual(self.c.fix_sql("", "", "spec"), "give up")
        self.send.assert_not_called()
