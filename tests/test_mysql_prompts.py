import unittest
from unittest.mock import Mock

from postsqlfix.core.cqs import FormalSchema
from postsqlfix.repair.mysql_hints import scoped_fk_errors
from postsqlfix.repair.repair_context import RepairContext
from postsqlfix.repair.repair_orchestrator import RepairOrchestrator
from postsqlfix.validation.validator import HierarchicalValidator


class MySQLPromptTests(unittest.TestCase):
    def setUp(self):
        cols = {"orders": {"id", "buyer_id"}, "buyers": {"id", "name"}}
        self.schema = FormalSchema(
            set(cols), cols, {"buyers": {"id"}}, [(("orders", "buyer_id"), ("buyers", "id"))], {}
        )
        self.validator = HierarchicalValidator(self.schema, "mysql")

    def prompt(self, sql):
        errors = self.validator.validate_sql(sql).errors
        client = Mock()
        loop = RepairOrchestrator(Mock(), "mysql", llm_client=client)
        ctx = RepairContext(
            "List names",
            sql,
            "example",
            self.schema,
            execution_error="1054",
            validation_errors=errors,
        )
        loop._call_llm_repair_with_temporal_guidance(ctx, "")
        return client.fix_sql.call_args.kwargs["errors"]

    def test_candidates_use_local_alias_in_cte(self):
        sql = "WITH x AS (SELECT o.name FROM orders o) SELECT x.name FROM x"
        errors = self.validator.validate_sql(sql).errors
        display = scoped_fk_errors(sql, errors, self.schema)
        self.assertIn("`o`.`buyer_id`", display[0].candidates[0])
        self.assertIn("`orders`.`buyer_id`", errors[0].candidates[0])
        self.assertNotIn("`orders`.`buyer_id`", display[0].suggestion)
        self.assertIn(sql, self.prompt(sql))

    def test_prompt_includes_only_writable_bindings(self):
        from postsqlfix.diagnostics.error_model import ValidationError

        sql = "SELECT o.buyer_code FROM orders o"
        errors = self.validator.validate_sql(sql).errors
        note = ValidationError(
            "beta",
            "MYSQL_WINDOW_LOCATION",
            "WHERE",
            "DO_NOT_EDIT",
            fix_action="MANUAL_FIX",
            context={"diagnostic_only": True},
        )
        client = Mock()
        loop = RepairOrchestrator(Mock(), "mysql", llm_client=client)
        ctx = RepairContext(
            "List names",
            sql,
            "example",
            self.schema,
            execution_error="DO_NOT_EDIT",
            validation_errors=[note] + errors,
        )
        loop._call_llm_repair_with_temporal_guidance(ctx, "", missing_join=True)
        prompt = client.fix_sql.call_args.kwargs["errors"]
        self.assertIn("o.buyer_code", prompt)
        self.assertIn("Do not add JOINs", prompt)
        self.assertNotIn("DO_NOT_EDIT", prompt)
        self.assertIs(ctx.validation_errors[0], note)

    def test_group_instruction_names_only_the_diagnosed_block(self):
        self.schema.primary_keys.clear()
        sql = (
            "WITH c AS (SELECT o.buyer_id FROM orders o GROUP BY o.id) "
            "SELECT c.buyer_id FROM c GROUP BY c.buyer_id"
        )
        prompt = self.prompt(sql)
        self.assertIn("in CTE c", prompt)
        self.assertIn("append `o`.`buyer_id` to GROUP BY o.id", prompt)
        self.assertNotIn("You CAN add JOINs", prompt)

    def test_only_simple_lift_gets_derived_table_instructions(self):
        simple = self.prompt("SELECT AVG(COUNT(o.id)) AS n FROM orders o")
        self.assertIn("single derived table", simple)
        other = self.prompt("SELECT AVG(COUNT(o.id)) AS n, COUNT(*) FROM orders o")
        self.assertNotIn("single derived table", other)
        self.assertIn("OVER ()", other)

    def test_no_fabricated_alias_or_partial_key(self):
        sql = "SELECT o.name FROM orders o JOIN orders b ON o.id=b.id"
        errors = self.validator.validate_sql(sql).errors
        display = scoped_fk_errors(sql, errors, self.schema)
        self.assertIn("`o`.`buyer_id`", display[0].candidates[0])
        self.assertNotIn("`b`.`buyer_id`", display[0].candidates[0])
        for sql in (
            "SELECT name FROM orders o JOIN orders b ON o.id=b.id",
            "WITH buyers AS (SELECT o.name FROM orders o) SELECT name FROM buyers",
            "SELECT *, o.name FROM orders o",
        ):
            errors = self.validator.validate_sql(sql).errors
            self.assertEqual(scoped_fk_errors(sql, errors, self.schema), errors)
        sql = "SELECT o.name FROM orders o"
        errors = self.validator.validate_sql(sql).errors
        self.schema.primary_keys["buyers"].add("tenant")
        self.assertEqual(scoped_fk_errors(sql, errors, self.schema), errors)

    def test_local_repair_preserves_case_and_allows_partial_progress(self):
        self.schema.foreign_keys = []
        sql = "SELECT o.buyer_code FROM orders o WHERE o.id=3"
        prompt = self.prompt(sql)
        self.assertIn("including case", prompt)
        self.assertIn("leave the rest unchanged", prompt)
        self.assertIn(sql, prompt)

    def test_unrelated_foreign_key_does_not_disable_binding_contract(self):
        sql = "SELECT o.buyer_code FROM orders o GROUP BY o.buyer_code"
        prompt = self.prompt(sql)
        self.assertIn("2 uses in SELECT, GROUP BY", prompt)
        self.assertIn("o.buyer_id", prompt)
        self.assertIn("Do not add JOINs", prompt)

    def test_qualifier_only_does_not_offer_a_rename(self):
        self.schema.foreign_keys = []
        self.schema.columns["buyers"].add("name_code")
        prompt = self.prompt("SELECT x.name FROM buyers b")
        self.assertIn("Change only the qualifier", prompt)
        self.assertIn("b.name (", prompt)
        self.assertNotIn("b.name_code (", prompt)

    def test_owners_and_nested_shadowing(self):
        prompt = self.prompt("SELECT id FROM orders o JOIN buyers b ON b.id=o.id")
        self.assertIn("Change only the qualifier to one of b, o", prompt)
        prompt = self.prompt(
            "SELECT o.buyer_code FROM orders o WHERE EXISTS (SELECT 1 FROM buyers o WHERE o.id=1)"
        )
        self.assertIn("1 use in SELECT", prompt)
        self.assertNotIn("o=buyers", prompt)

    def test_isolated_retry_restores_original_predicate(self):
        from postsqlfix.analysis.mysql_lookup import render_plan
        from postsqlfix.repair.mysql_hints import draft_bindings

        self.schema.foreign_keys = []
        sql = "SELECT o.buyer_code FROM orders o WHERE o.id=3"
        errors = self.validator.validate_sql(sql).errors
        draft = "SELECT o.buyer_id FROM orders o WHERE o.id=7"
        self.assertFalse(draft_bindings(sql, draft, errors, self.schema))
        (plan,) = draft_bindings(sql, draft, errors, self.schema, allow_single=True)
        self.assertEqual(render_plan(sql, plan), "SELECT `o`.`buyer_id` FROM orders o WHERE o.id=3")
        for bad in ("b.name", "o.nonexistent", "o.*"):
            self.assertFalse(
                draft_bindings(
                    sql, draft.replace("o.buyer_id", bad), errors, self.schema, allow_single=True
                )
            )

    def test_isolation_rejects_self_equality_and_role_switch(self):
        from postsqlfix.repair.mysql_hints import draft_bindings

        self.schema.foreign_keys = []
        sql = "SELECT o.id FROM orders o JOIN orders x ON x.id=o.id WHERE o.buyer_code=o.id"
        errors = self.validator.validate_sql(sql).errors
        for col in ("o.id", "x.buyer_id"):
            draft = sql.replace("o.buyer_code", col)
            self.assertFalse(draft_bindings(sql, draft, errors, self.schema, allow_single=True))
