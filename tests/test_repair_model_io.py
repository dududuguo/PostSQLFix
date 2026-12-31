import sqlite3
import unittest
from types import SimpleNamespace
from unittest.mock import Mock, patch

from postsqlfix.api.validator_api import get_schema
from postsqlfix.diagnostics.dialect.loader import load_dialect_config
from postsqlfix.repair.llm_client import LLMClient, RepairServiceError
from postsqlfix.validation.validator import HierarchicalValidator


class RepairModelIOTests(unittest.TestCase):
    def test_question_seed_and_budget_reach_model_on_each_proposal(self):
        result = SimpleNamespace(
            choices=[SimpleNamespace(message=SimpleNamespace(content="SELECT 1"))]
        )
        transport = Mock()
        transport.chat.completions.create.return_value = result
        client = LLMClient("sqlite", model="local-7b", seed=46, max_tokens=1024)
        with patch("postsqlfix.repair.llm_client._build_client", return_value=transport) as build:
            for _ in range(2):
                self.assertEqual(
                    client.fix_sql("", "", "repair request", dialect="sqlite", temperature=0),
                    "SELECT 1",
                )
        build.assert_called_once()
        requests = [c.kwargs for c in transport.chat.completions.create.call_args_list]
        self.assertEqual([c["seed"] for c in requests], [46, 47])
        for req in requests:
            self.assertEqual(
                (req["model"], req["temperature"], req["top_p"], req["max_tokens"]),
                ("local-7b", 0, 0.65, 1024),
            )

    def test_endpoint_failure_is_visible(self):
        client = LLMClient("sqlite", model="local-7b")
        with patch(
            "postsqlfix.repair.llm_client._build_client", side_effect=RuntimeError("no endpoint")
        ):
            with self.assertRaises(RepairServiceError):
                client.fix_sql("", "", "repair request", dialect="sqlite")

    def test_sql_block_preserves_quoted_values_and_line_comments(self):
        value = "two  spaces -- [not a column] /* literal */ `id`"
        sql = f"SELECT '{value}' AS [x] -- leave newline\nFROM (SELECT 1)"
        response = f"First attempt:\n```SQL\nSELECT 0\n```\nFinal:\n```sqlite\n{sql}\n```"
        extracted = LLMClient._extract_sql(response)
        self.assertEqual(extracted, sql)
        normalized = load_dialect_config("sqlite").normalize_identifier_quotes(extracted)
        self.assertEqual(normalized, sql.replace("AS [x]", 'AS "x"'))
        with sqlite3.connect(":memory:") as conn:
            self.assertEqual(conn.execute(normalized).fetchone(), (value,))

    def test_alias_recovery_preserves_identical_text_inside_literal(self):
        schema = get_schema(dict(tables=[], columns={}, primary_keys={}, foreign_keys=[]))
        validator = HierarchicalValidator(schema, "sqlite")
        valid = "SELECT 'AS foo bar FROM' FROM (SELECT 1)"
        self.assertEqual(validator._escape_reserved_keywords(valid), valid)
        invalid = "SELECT 'AS foo bar FROM' AS foo bar FROM (SELECT 1)"
        recovered = validator._escape_reserved_keywords(invalid)
        with sqlite3.connect(":memory:") as conn:
            cursor = conn.execute(recovered)
            self.assertEqual(cursor.description[0][0], "foo bar")
            self.assertEqual(cursor.fetchone(), ("AS foo bar FROM",))
