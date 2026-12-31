from contextlib import redirect_stdout
from io import StringIO
from types import SimpleNamespace
from unittest import TestCase
from unittest.mock import Mock

from postsqlfix.analysis.mysql_lookup import lookup_prompt, render_plan
from postsqlfix.core.cqs import FormalSchema
from postsqlfix.diagnostics.dialect.loader import load_dialect_config
from postsqlfix.repair.fk_choices import fk_choices
from postsqlfix.repair.llm_client import LLMClient
from postsqlfix.repair.mysql_hints import new_option_filter, retry_bindings
from postsqlfix.repair.repair_context import RepairContext
from postsqlfix.repair.repair_orchestrator import RepairOrchestrator
from postsqlfix.validation.validator import HierarchicalValidator


class RetryPrecision(TestCase):
    def setUp(self):
        self.q = "SELECT x.item_bad FROM t x"
        self.schema = FormalSchema({"t"}, {"t": {"item_" + str(i) for i in range(7)}}, {}, [], {})
        self.errors = HierarchicalValidator(self.schema, "mysql").validate_sql(self.q).errors

    def test_refill_after_rejection_and_reset(self):
        plans = retry_bindings(self.q, self.errors, self.schema)
        failed = render_plan(self.q, plans[0])
        keep = new_option_filter([failed], RepairOrchestrator._sql_state_key)
        next_menu = retry_bindings(self.q, self.errors, self.schema, keep)
        self.assertEqual([p.column for p in next_menu], ["item_" + str(i) for i in range(1, 6)])
        self.assertEqual(plans, retry_bindings(self.q, self.errors, self.schema))

    def test_fk_rejection_keeps_other_roles(self):
        cols = {"t": {"src", "dst"}, "u": {"id", "label"}}
        edges = [(("t", k), ("u", "id")) for k in ("src", "dst")]
        s = FormalSchema(set(cols), cols, {"u": {"id"}}, edges, {})
        s.single_column_fks = frozenset(edges)
        q = "SELECT x.label FROM t x"
        errors = HierarchicalValidator(s, "mysql").validate_sql(q).errors
        a, b = fk_choices(q, errors, s)
        keep = new_option_filter([a.sql], RepairOrchestrator._sql_state_key)
        self.assertEqual(fk_choices(q, errors, s, keep), [b])

    def test_sql_output_and_option_output_do_not_mix(self):
        plans = retry_bindings(self.q, self.errors, self.schema)
        direct = lookup_prompt(plans, self.q, "query", choice_only=False)
        self.assertIn("give up", direct)
        self.assertNotIn("NONE", direct)
        menu = lookup_prompt(plans, self.q, "query")
        self.assertIn("NONE", menu)
        self.assertNotIn("give up", menu)

    def test_actual_menu_selection_after_rejected_sql(self):
        plans = retry_bindings(self.q, self.errors, self.schema)
        first = render_plan(self.q, plans[0])

        class Client:
            structured_choices = True

            def fix_sql(self, **kwargs):
                return first

            def choose_lookup(self, prompt, temp, option_count):
                self.menu = prompt
                self.count = option_count
                return 1

        client = Client()
        db = Mock()
        db.execute.side_effect = [(None, "1054"), ([(1,)], None)]
        loop = RepairOrchestrator(db, "mysql", llm_client=client, k_max=2)
        ctx = RepairContext("item", self.q, "db", self.schema, execution_error="1054")
        with redirect_stdout(StringIO()):
            loop.repair(ctx)
        self.assertEqual(client.count, 5)
        self.assertIn("A. Block 1: x.item_bad -> x.item_1", client.menu)
        self.assertIn("E. Block 1: x.item_bad -> x.item_5", client.menu)
        self.assertEqual(ctx.current_sql, render_plan(self.q, plans[1]))
        self.assertEqual(loop.audit["attempts"], 2)

    def test_auto_failure_is_visible_before_generation(self):
        cols = {"t": {"id"}, "u": {"id", "a", "b"}, "v": {"id", "a"}, "w": {"id", "b"}}
        schema = FormalSchema(set(cols), cols, {}, [], {})
        sql = "SELECT x.a,x.b FROM t x JOIN u y ON x.id=y.id JOIN v z ON y.id=z.id JOIN w m ON m.id=z.id"
        db = Mock()
        db.execute.return_value = (None, "1054")
        client = Mock()
        client.fix_sql.return_value = "give up"
        loop = RepairOrchestrator(db, "mysql", llm_client=client, k_max=2)
        ctx = RepairContext("item", sql, "db", schema, execution_error="1054")
        with redirect_stdout(StringIO()):
            loop.repair(ctx)
        prompt = client.fix_sql.call_args.kwargs["errors"]
        self.assertIn("x.a -> y.a", prompt)
        self.assertIn("Execution failed", prompt)
        self.assertEqual(ctx.current_sql, sql)

    def test_mysql_literals_and_comments_are_opaque(self):
        sql = "SELECT [My Column], JSON_EXTRACT(x,'$.a[0]'), '[A-Z]', `[keep]` FROM t /* [note] */"
        self.assertEqual(
            load_dialect_config("mysql").normalize_identifier_quotes(sql),
            sql.replace("[My Column]", "`My Column`"),
        )

    def test_code_fence_in_string(self):
        q = "SELECT '```' AS marker"
        for text in (q, "```mysql\n" + q + "\n```", "```sql " + q + "```"):
            self.assertEqual(LLMClient._extract_sql(text), q)

    def test_length_is_not_a_complete_query(self):
        client = LLMClient("mysql", model="test")
        client._client = Mock()
        send = client._client.chat.completions.create
        send.return_value = SimpleNamespace(
            choices=[
                SimpleNamespace(
                    finish_reason="length", message=SimpleNamespace(content="SELECT id FROM t")
                )
            ]
        )
        self.assertIsNone(client.fix_sql("SELECT id FROM t WHERE id=1", "", "repair"))
        self.assertEqual(send.call_count, 1)
        self.assertIn("permitted edits", send.call_args.kwargs["messages"][0]["content"])
