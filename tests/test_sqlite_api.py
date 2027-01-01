import io
import json
import os
import sqlite3
import tempfile
import unittest
from contextlib import closing, redirect_stdout
from pathlib import Path
from types import SimpleNamespace
from unittest.mock import patch

from postsqlfix.api import validator_api as api
from postsqlfix.repair.repair_executor import SQLiteExecutor


class SQLiteBatchTests(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name)
        self.db_path = self.root / "sample" / "sample.sqlite"
        self.db_path.parent.mkdir()
        with closing(sqlite3.connect(self.db_path)) as conn:
            conn.executescript("""
                CREATE TABLE measurements(id INTEGER PRIMARY KEY, name TEXT);
                INSERT INTO measurements VALUES (1, 'first'), (2, 'second');
            """)
        self.env = {
            "POSTSQLFIX_SQLITE_ROOT": str(self.root),
            "POSTSQLFIX_INPUT_FILE": str(self.root / "input.json"),
            "POSTSQLFIX_DEV_FILE": str(self.root / "dev.json"),
            "POSTSQLFIX_OUTPUT_FILE": str(self.root / "output.json"),
        }

    def run_batch(self, predictions, questions, **settings):
        Path(self.env["POSTSQLFIX_INPUT_FILE"]).write_text(
            json.dumps(predictions), encoding="utf-8"
        )
        Path(self.env["POSTSQLFIX_DEV_FILE"]).write_text(json.dumps(questions), encoding="utf-8")
        log = io.StringIO()
        with patch.dict(os.environ, {**self.env, **settings}, clear=True), redirect_stdout(log):
            api.example_api()
        self.batch_log = log.getvalue()
        return json.loads(Path(self.env["POSTSQLFIX_OUTPUT_FILE"]).read_text(encoding="utf-8"))

    def test_output_cannot_replace_database_or_question_file(self):
        initial = self.db_path.read_bytes()
        for target in (str(self.db_path), self.env["POSTSQLFIX_DEV_FILE"]):
            with self.assertRaises(ValueError):
                self.run_batch({}, [], POSTSQLFIX_OUTPUT_FILE=target)
        self.assertEqual(self.db_path.read_bytes(), initial)
        self.assertEqual(Path(self.env["POSTSQLFIX_DEV_FILE"]).read_text(), "[]")

    def test_nonempty_queries_bypass_analysis_and_keep_text(self):
        sql = "SELECT 'a\nb', '" + api.BIRD_SEPARATOR + "' -- keep newline\nFROM measurements"
        predictions = {
            "7": sql + api.BIRD_SEPARATOR + "sample",
            "2": "SELECT SUM(id) FROM measurements WHERE id < 0" + api.BIRD_SEPARATOR + "sample",
        }
        questions = [
            {"question_id": int(key), "db_id": "sample", "question": "Q"} for key in ("2", "7")
        ]
        with (
            patch.object(api, "extract_sqlite_schema") as schema,
            patch.object(api, "correct_sql_using_schema") as align,
        ):
            self.assertEqual(self.run_batch(predictions, questions), predictions)
            schema.assert_not_called()
            align.assert_not_called()

    def test_repair_uses_paired_question_evidence_schema_and_sampling(self):
        key_order = ("12", "4")
        predictions = {
            key: "SELECT unknown FROM measurements" + api.BIRD_SEPARATOR + "sample"
            for key in key_order
        }
        questions = [
            {
                "question_id": int(k),
                "db_id": "sample",
                "question": "question " + k,
                "evidence": "hint " + k,
            }
            for k in reversed(key_order)
        ]
        contexts = []

        def repair(context):
            contexts.append(context)
            context.current_sql = "SELECT name FROM measurements"
            return context

        with (
            patch.object(
                api, "RepairOrchestrator", return_value=SimpleNamespace(repair=repair)
            ) as loop,
            patch.object(api, "LLMClient") as client,
            patch.object(api, "extract_sqlite_schema", wraps=api.extract_sqlite_schema) as schema,
        ):
            out = self.run_batch(
                predictions,
                questions,
                POSTSQLFIX_MODEL="local-7b",
                POSTSQLFIX_SEED="46",
                POSTSQLFIX_TEMPERATURE="0",
                POSTSQLFIX_MAX_TOKENS="1024",
                POSTSQLFIX_MAX_CANDIDATES_PER_STATE="5",
            )
        self.assertEqual(set(out), set(predictions))
        self.assertTrue(all(v.startswith("SELECT name FROM measurements") for v in out.values()))
        self.assertEqual(
            [c.query for c in contexts], [f"question {k}\nEvidence: hint {k}" for k in key_order]
        )
        self.assertTrue(all(c.schema.types[("measurements", "id")] == "INTEGER" for c in contexts))
        self.assertTrue(all(c.execution_error and c.validation_errors for c in contexts))
        self.assertEqual(schema.call_count, 1)
        self.assertEqual([c.kwargs["seed"] for c in client.call_args_list], [58, 50])
        self.assertEqual(client.call_args.kwargs["model"], "local-7b")
        self.assertEqual(client.call_args.kwargs["max_tokens"], 1024)
        self.assertEqual(loop.call_args.kwargs["temperature"], 0)
        self.assertEqual(loop.call_args.kwargs["max_candidates_per_state"], 5)

    def test_inconsistent_database_fails_before_repair(self):
        questions = [{"question_id": 9, "db_id": "sample", "question": "Q"}]
        with self.assertRaisesRegex(ValueError, "identity mismatch"):
            self.run_batch({"9": "SELECT 1" + api.BIRD_SEPARATOR + "wrong"}, questions)

    def test_native_repair_and_service_error_propagation(self):
        original = "SELECT unknown FROM measurements"
        fixed = "SELECT name FROM measurements"
        predictions = {"3": original + api.BIRD_SEPARATOR + "sample"}
        questions = [
            {
                "question_id": 3,
                "question": "Which names?",
                "db_id": "sample",
                "evidence": "Use the names.",
            }
        ]
        settings = {
            "POSTSQLFIX_MODEL": "local-7b",
            "POSTSQLFIX_TEMPERATURE": "0.5",
            "POSTSQLFIX_SEED": "46",
            "POSTSQLFIX_MAX_TOKENS": "1024",
            "POSTSQLFIX_MAX_CANDIDATES_PER_STATE": "5",
        }
        with patch.object(api.llm_client_module, "_build_client") as make_client:
            generate = make_client.return_value.chat.completions.create
            message = SimpleNamespace(content=f"```sql\n{fixed}\n```")
            generate.return_value = SimpleNamespace(choices=[SimpleNamespace(message=message)])
            out = self.run_batch(predictions, questions, **settings)
        self.assertEqual(out["3"], fixed + api.BIRD_SEPARATOR + "sample")
        self.assertEqual(generate.call_count, 1)
        self.assertRegex(self.batch_log, r"Total model requests:\s+1\b")
        args = generate.call_args.kwargs
        prompt = args["messages"][-1]["content"]
        self.assertIn("Which names?\nEvidence: Use the names.", prompt)
        self.assertIn("Table: measurements", prompt)
        self.assertEqual(
            (args["temperature"], args["seed"], args["max_tokens"], args["top_p"]),
            (0.5, 49, 1024, 0.65),
        )
        with patch.object(
            api.llm_client_module, "_build_client", side_effect=RuntimeError("unavailable")
        ):
            with self.assertRaises(api.RepairServiceError):
                self.run_batch(predictions, questions, **settings)

    def test_empty_result_alignment_requires_initially_clean_diagnostics(self):
        empty = "SELECT name FROM measurements WHERE id < 0"
        questions = [{"question_id": 18, "db_id": "sample", "question": "Q"}]
        with patch.object(api, "correct_sql_using_schema", return_value=empty) as align:
            self.run_batch({"0": empty + api.BIRD_SEPARATOR + "sample"}, questions)
            self.assertEqual(align.call_count, 1)
            self.assertEqual(align.call_args.args[1], {"Cols": {"measurements": ["id", "name"]}})
            with patch.object(
                api.HierarchicalValidator,
                "validate_sql",
                return_value=SimpleNamespace(is_valid=lambda: False),
            ):
                self.run_batch({"0": empty + api.BIRD_SEPARATOR + "sample"}, questions)
                self.assertEqual(align.call_count, 1)

    def test_batch_spelling_uses_the_full_catalog_and_only_writes_suggestions(self):
        suffix = api.BIRD_SEPARATOR + "sample"
        query = "SELECT id FROM measurements WHERE name='FIRST'"
        repaired = query.replace("FIRST", "first")
        predictions = {"0": query + suffix, "1": repaired + suffix}
        questions = [{"question_id": k, "db_id": "sample", "question": "Q"} for k in (0, 1)]
        self.assertEqual(self.run_batch(predictions, questions), predictions)
        sidecar = Path(self.env["POSTSQLFIX_OUTPUT_FILE"] + ".alignment.json")
        self.assertEqual(json.loads(sidecar.read_text()), {"0": repaired + suffix})
        self.assertIn("Total model requests: 0", self.batch_log)

    def test_alignment_never_overwrites_executable_core_or_empty_input(self):
        original = "SELECT unknown FROM measurements WHERE id < 0"
        empty = "SELECT name FROM measurements WHERE id < 0"
        alt = "SELECT name FROM measurements WHERE id > 0"
        suffix = api.BIRD_SEPARATOR + "sample"
        questions = [{"question_id": k, "db_id": "sample", "question": "Q"} for k in (0, 1)]
        with (
            patch.object(api.llm_client_module, "_build_client") as client,
            patch.object(api, "correct_sql_using_schema", return_value=alt) as align,
        ):
            generate = client.return_value.chat.completions.create
            generate.return_value = SimpleNamespace(
                choices=[SimpleNamespace(message=SimpleNamespace(content=empty))]
            )
            out = self.run_batch(
                {"0": empty + suffix, "1": original + suffix},
                questions,
                POSTSQLFIX_MODEL="test",
                POSTSQLFIX_K_MAX="1",
            )
        self.assertEqual(out, {"0": empty + suffix, "1": empty + suffix})
        self.assertEqual(generate.call_count, 1)
        self.assertEqual(align.call_count, 2)
        sidecar = Path(self.env["POSTSQLFIX_OUTPUT_FILE"] + ".alignment.json")
        self.assertEqual(json.loads(sidecar.read_text()), {"0": alt + suffix, "1": alt + suffix})

    def test_unverified_intermediate_is_not_published(self):
        for proof in (None, ("other SQL", None), ("partial", "timeout")):
            loop = SimpleNamespace(last_verified_execution=proof)
            self.assertEqual(
                api.verified_output("input", "error", "partial", loop, None), ("input", "error")
            )
        for status in (None, "No result returned"):
            loop = SimpleNamespace(last_verified_execution=("changed", None))
            self.assertEqual(
                api.verified_output("input", status, "changed", loop, None), ("input", status)
            )

    def test_readonly_probes_observe_late_errors_and_only_zero_rows_are_empty(self):
        for first_result_only in (True, False):
            with (
                self.subTest(probe=first_result_only),
                SQLiteExecutor(
                    {
                        "database": str(self.db_path),
                        "read_only": True,
                        "first_result_only": first_result_only,
                    }
                ) as db,
            ):
                self.assertEqual(
                    db.execute("WITH q(v) AS (SELECT NULL) SELECT * FROM q"), ([(None,)], None)
                )
                self.assertEqual(db.execute("SELECT NULL WHERE 0"), (None, "No result returned"))

                def fail_late(i):
                    if i == 2:
                        raise ValueError("late error")
                    return i

                db.conn.create_function("fail_late", 1, fail_late)
                self.assertIsNotNone(db.execute("SELECT fail_late(id) FROM measurements")[1])
                self.assertIsNotNone(db.execute("DELETE FROM measurements")[1])
                self.assertEqual(db.execute("SELECT COUNT(*) FROM measurements"), ([(2,)], None))


if __name__ == "__main__":
    unittest.main()
