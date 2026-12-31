"""Only a BEAVER foreign-key draft may receive a smaller rendering."""

import unittest
from copy import deepcopy
from unittest.mock import Mock

from postsqlfix.core.cqs import FormalSchema
from postsqlfix.diagnostics.dialect.loader import load_dialect_config
from postsqlfix.repair.mysql_hints import fk_catalog_view
from postsqlfix.repair.repair_context import RepairContext
from postsqlfix.repair.repair_orchestrator import RepairOrchestrator
from postsqlfix.validation.validator import HierarchicalValidator

SQL = "SELECT i.label FROM item AS i"
PATH = "INNER JOIN `bridge` ON `i`.`ref` = `bridge`.`id`"


def catalog():
    cols = {
        "item": {"id", "ref", "extra"},
        "bridge": {"id", "ref"},
        "category": {"id", "label"},
        "audit": {"id"},
        "unused": {"id", "other"},
        "logstash": {"checksum"},
    }
    keys = [
        (("item", "ref"), ("bridge", "id")),
        (("bridge", "ref"), ("category", "id")),
        (("audit", "id"), ("item", "id")),
        (("unused", "id"), ("item", "id")),
    ]
    return FormalSchema(
        set(cols),
        cols,
        {k: {"id"} for k in cols},
        keys,
        {(t, c): "INT" for t in cols for c in cols[t]},
    )


class FKPromptTests(unittest.TestCase):
    def setUp(self):
        self.schema = catalog()
        self.full = RepairOrchestrator._format_schema(self.schema, compact=True)

    def prompt(
        self,
        *,
        profile="beaver",
        sql=SQL,
        question="Show labels",
        custom=None,
        reason=None,
        retry=0,
        original=None,
        enable=True,
    ):
        cfg = load_dialect_config("mysql", profile=profile)
        if enable and profile == "beaver":
            cfg = deepcopy(cfg)
            cfg.structural_rules["compact_fk_prompt"] = True
        client = Mock()
        loop = RepairOrchestrator(None, "mysql", dialect_config=cfg, llm_client=client)
        issues = (
            HierarchicalValidator(self.schema, "mysql", dialect_config=cfg).validate_sql(sql).errors
        )
        self.assertTrue(issues)
        ctx = RepairContext(
            question,
            sql,
            "test",
            self.schema,
            dialect="mysql",
            validation_errors=issues,
            prompt_schema=custom,
        )
        if original is not None:
            ctx.original_sql = original
        loop._call_llm_repair_with_temporal_guidance(
            ctx, "Keep earlier edits.", retry_count=retry, previous_failure_reason=reason
        )
        self.assertEqual(ctx.prompt_schema, custom)
        self.assertEqual(ctx.current_sql, sql)
        return client.fix_sql.call_args.kwargs

    def test_beaver_uses_the_full_catalog_by_default(self):
        expected = self.prompt(profile=None)
        self.assertEqual(self.prompt(enable=False), expected)
        self.assertNotEqual(self.prompt()["schema"], expected["schema"])
        self.assertEqual(self.prompt(enable=False), expected)

    def test_actual_multihop_route_and_untouched_body(self):
        before = deepcopy(self.schema)
        plain = self.prompt(profile=None)
        compact = self.prompt(custom=self.full)
        self.assertEqual(plain["schema"], self.full)
        self.assertEqual(compact, self.prompt())
        for name in ("item", "bridge", "category"):
            self.assertIn(f"Table: {name}\n", compact["schema"])
        self.assertIn("extra: INT, id (PK): INT, ref: INT", compact["schema"])
        self.assertIn("item.ref -> bridge.id\n  bridge.ref -> category.id", compact["schema"])
        # Keep all FK endpoints, even ones outside the displayed route.
        self.assertIn("unused.id -> item.id", compact["schema"])
        self.assertIn("audit.id -> item.id", compact["schema"])
        self.assertNotIn("Table: logstash", compact["schema"])
        self.assertIn("INNER JOIN `category`", compact["errors"])
        self.assertEqual(
            plain["errors"].replace(self.full, compact["schema"], 1), compact["errors"]
        )
        self.assertEqual(self.schema, before)

    def test_external_schema_and_other_prompt_kinds(self):
        supplied = "A curated schema.\n" + self.full
        self.assertEqual(self.prompt(custom=supplied)["schema"], supplied)
        sql = "SELECT i.unknown FROM item i"
        self.assertEqual(self.prompt(sql=sql, profile=None), self.prompt(sql=sql))

    def test_question_and_feedback_are_part_of_demand(self):
        for args in (
            {"question": "Compare with LOGSTASH"},
            {"question": "Show CHECKSUM"},
            {"reason": "Do not add `audit`."},
            {"retry": 1},
            {"original": SQL + " LIMIT 1"},
        ):
            with self.subTest(args=args):
                alt = self.prompt(**args)
                self.assertEqual(alt["schema"], self.full)
                before = self.prompt(profile=None, **args)
                self.assertEqual(before, alt)
        self.assertNotIn("Table: logstash", self.prompt(question="logstash_log")["schema"])

    def test_many_unrelated_fields_keep_the_full_catalog(self):
        self.schema.columns["logstash"].update(f"isolated_field_{i}" for i in range(100))
        expanded = RepairOrchestrator._format_schema(self.schema, compact=True)
        self.assertEqual(self.prompt()["schema"], expanded)
        self.assertEqual(self.prompt(), self.prompt(profile=None))

    def test_disconnected_provider_kept_but_does_not_authorize_a_new_path(self):
        self.schema.columns["logstash"].add("label")
        self.schema.tables.add("isolated")
        self.schema.columns["isolated"] = {"digest"}
        plain, compact = self.prompt(profile=None), self.prompt()
        self.assertIn("Table: logstash", compact["schema"])
        self.assertNotIn("Table: isolated", compact["schema"])
        self.assertEqual(
            plain["errors"].replace(plain["schema"], compact["schema"], 1), compact["errors"]
        )

    def test_nested_reads_duplicates_and_reversed_edges(self):
        sql = "WITH x AS (SELECT id FROM audit) SELECT i.label FROM item i WHERE i.id IN (SELECT id FROM x)"
        self.schema.foreign_keys.extend(
            [self.schema.foreign_keys[0][::-1], self.schema.foreign_keys[0]]
        )
        view = fk_catalog_view(self.schema, sql, [PATH], sql + " " + PATH)
        self.assertEqual(view.tables, {"audit", "item", "bridge", "category", "unused"})
        self.assertEqual(view.foreign_keys, self.schema.foreign_keys)
        self.assertIsNone(fk_catalog_view(self.schema, sql, [PATH], SQL + " " + PATH))

    def test_unreliable_or_incomplete_inventory_keeps_original(self):
        for sql, paths, body in [
            (SQL, [PATH], "item audit"),
            ("SELECT (", [PATH], SQL + PATH),
            (SQL, [], SQL),
            (SQL, ["JOIN mystery"], SQL + PATH),
            (SQL, [PATH], self.full),
            (SQL, [PATH], "item bridge"),
        ]:
            with self.subTest(sql=sql, body=body):
                schema = catalog()
                if body == "item bridge":
                    schema.foreign_keys = schema.foreign_keys[1:]
                self.assertIsNone(fk_catalog_view(schema, sql, paths, body))
        for name in ("ITEM", "odd name", "3rd", "資料"):
            schema = catalog()
            schema.tables.add(name)
            self.assertIsNone(fk_catalog_view(schema, SQL, [PATH], SQL + " " + PATH))
