"""Missing-table prompts preserve the name lookup needed by the current query."""

import contextlib
import io
import unittest
from unittest.mock import Mock

from postsqlfix.api.validator_api import verified_output
from postsqlfix.core.cqs import FormalSchema
from postsqlfix.core.sql_parser import SQLParser
from postsqlfix.diagnostics.dialect.loader import load_dialect_config
from postsqlfix.repair.repair_context import RepairContext
from postsqlfix.repair.repair_orchestrator import RepairOrchestrator
from postsqlfix.validation.validator import HierarchicalValidator

SQL = "WITH x AS (SELECT d.K FROM departed d) SELECT id FROM x WHERE x.K IN (SELECT p.ref FROM peer p)"


class Chooser:
    structured_choices = True

    def __init__(self, vote):
        self.vote = vote
        self.log = []

    def choose_lookup(self, prompt, temperature, *, option_count):
        self.log.append(("menu", option_count))
        return self.vote

    def fix_sql(self, **kwargs):
        self.log.append(("draft",))
        return None


class TablePromptTests(unittest.TestCase):
    def setUp(self):
        quiet = contextlib.redirect_stdout(io.StringIO())
        quiet.__enter__()
        self.addCleanup(quiet.__exit__, None, None, None)
        columns = {
            "current": {"k", "ID", "extra"},
            "peer": {"REF", "id", "z"},
            "other": {"unused", "more"},
        }
        self.schema = FormalSchema(
            set(columns),
            columns,
            {},
            [],
            {(t, c): "varchar(128)" for t in columns for c in columns[t]},
        )
        self.cfg = load_dialect_config("mysql", profile="beaver")
        self.client = Mock()
        self.loop = RepairOrchestrator(
            None, "mysql", dialect_config=self.cfg, llm_client=self.client
        )

    def prompt(self, sql=SQL, custom="", config=None):
        if config is not None:
            self.loop = RepairOrchestrator(
                None, "mysql", dialect_config=config, llm_client=self.client
            )
        validator = HierarchicalValidator(
            self.schema, "mysql", dialect_config=self.loop.dialect_config
        )
        errors = self.loop._validate_sql(sql, SQLParser("mysql"), validator)["errors"]
        self.assertTrue(any(e.error_type == "TABLE_NOT_FOUND" for e in errors))
        ctx = RepairContext(
            "Find entries",
            sql,
            "sample",
            self.schema,
            validation_errors=errors,
            prompt_schema=custom,
        )
        self.loop._call_llm_repair_with_temporal_guidance(ctx, "Keep previous repairs.")
        return self.client.fix_sql.call_args.kwargs

    def test_all_blocks_and_all_tables(self):
        result = self.prompt()
        catalog = result["schema"]
        self.assertIn("current (ID, k)", catalog)
        self.assertIn("peer (REF, id)", catalog)
        self.assertIn("other ()", catalog)
        self.assertNotIn("extra", catalog)
        self.assertIn(SQL, result["errors"])
        self.assertIn("Keep previous repairs.", result["errors"])
        self.assertIn("Replace only missing sources", result["errors"])
        self.assertEqual(self.schema.columns["current"], {"k", "ID", "extra"})

    def test_implicit_columns(self):
        for sql in (
            "SELECT d.* FROM departed d",
            "SELECT * FROM departed",
            "SELECT k FROM departed NATURAL JOIN peer",
        ):
            with self.subTest(sql=sql):
                self.assertIn("extra", self.prompt(sql)["schema"])

    def test_using_and_count(self):
        view = self.prompt("SELECT COUNT(*) FROM departed d JOIN peer p USING (id)")["schema"]
        self.assertIn("current (ID)", view)
        self.assertIn("peer (id)", view)
        self.assertNotIn("extra", view)

    def test_explicit_schema_is_authoritative(self):
        custom = "Only this curated table"
        self.assertEqual(self.prompt(custom=custom)["schema"], custom)
        all_columns = self.loop._format_schema(self.schema, compact=True)
        self.assertEqual(self.prompt(custom=all_columns)["schema"], self.prompt()["schema"])
        self.assertEqual(self.prompt(config=load_dialect_config("mysql"))["schema"], all_columns)

    def run_menu(self, vote=1, cap=5, result=None, sql="SELECT d.id FROM department d"):
        error = "Error executing SQL: 1146 (42S02): Table 'dw.department' doesn't exist"
        client, engine = Chooser(vote), Mock()
        engine.join_snapshot = 1
        engine.execute.side_effect = lambda q: (None, error) if q == sql else ([(1,)], result)
        tables = {"sis_department": {"id", "name"}, "peer": {"id", "label"}}
        schema = FormalSchema(
            set(tables), tables, {}, [], {(t, f): "int" for t in tables for f in tables[t]}
        )
        ctx = RepairContext("Which department?", sql, "dw", schema, execution_error=error)
        loop = RepairOrchestrator(
            engine,
            "mysql",
            dialect_config=self.cfg,
            llm_client=client,
            max_candidates_per_state=cap,
        )
        loop.repair(ctx)
        answer = verified_output(sql, error, ctx.current_sql, loop, engine)
        if answer[0] == sql:
            self.assertFalse(loop.monitor.resolved)
            self.assertEqual(answer[1], error)
        return client.log, loop.audit, answer

    def test_checked_table_before_draft(self):
        log, a, answer = self.run_menu()
        self.assertEqual(log, [("menu", 1)])
        self.assertEqual(a["attempts"], 1)
        self.assertEqual(answer, ("SELECT d.id FROM `sis_department` d", None))

    def test_decline_charges_and_falls_back_only_with_budget(self):
        for cap in (1, 2):
            log, a, answer = self.run_menu(vote=0, cap=cap)
            self.assertEqual(log, [("menu", 1)] + [("draft",)] * (cap - 1))
            self.assertEqual(a["attempts"], cap)
            self.assertEqual(answer[0], "SELECT d.id FROM department d")

    def test_menu_cannot_release_without_receipt(self):
        log, a, answer = self.run_menu(cap=1, result="1054 Unknown column")
        self.assertEqual(log, [("menu", 1)])
        self.assertEqual(a["accepted"], 0)
        self.assertEqual(answer[0], "SELECT d.id FROM department d")

    def test_no_compatible_table_still_uses_draft(self):
        log, _, _ = self.run_menu(cap=1, sql="SELECT d.absent FROM department d")
        self.assertEqual(log, [("draft",)])
