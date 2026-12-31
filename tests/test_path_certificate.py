import io
import unittest
from contextlib import redirect_stdout
from copy import deepcopy
from unittest.mock import Mock

from test_fk_prompt_catalog import catalog

from postsqlfix.api.validator_api import verified_output
from postsqlfix.core.cqs import FormalSchema
from postsqlfix.diagnostics.dialect.loader import load_dialect_config
from postsqlfix.repair.path_certificate import audited, inspect_trail
from postsqlfix.repair.repair_context import RepairContext
from postsqlfix.repair.repair_orchestrator import RepairOrchestrator


class PathTests(unittest.TestCase):
    q = "SELECT t.zz,t.yy FROM t"
    mid = "SELECT t.a,t.yy FROM t"
    end = "SELECT t.a,t.b FROM t"

    def repair(self, *, engine=True, empty=False, retry=False):
        schema = FormalSchema({"t"}, {"t": {"a", "b"}}, {}, [], {})
        c = RepairContext("both", self.q, "test", schema, dialect="mysql", execution_error="1054")
        client = Mock()
        client.fix_sql.side_effect = ([self.q] if retry else []) + [self.mid, self.end]
        db = Mock() if engine else None
        if db:
            db.execute.side_effect = [
                (None, "1054"),
                (None, "No result returned") if empty else ([(2, 3)], None),
            ]
        with redirect_stdout(io.StringIO()):
            loop = RepairOrchestrator(
                db, "mysql", llm_client=client, max_candidates_per_state=5, k_max=5
            )
            loop.repair(c)
        return loop, c, lambda: verified_output(self.q, "1054", c.current_sql, loop, db)

    def test_rows_and_empty_are_both_execution_success(self):
        for empty in [True, False]:
            loop, c, publish = self.repair(empty=empty)
            self.assertEqual(loop.audit["stop"], "success")
            self.assertEqual(loop.audit["certificate"], "empty" if empty else "rows")
            self.assertEqual(c.repair_attempts, [self.mid, self.end])
            self.assertEqual(publish(), (self.end, "No result returned" if empty else None))

    def test_static_only_is_not_success(self):
        loop, c, publish = self.repair(engine=False)
        self.assertEqual(c.current_sql, self.end)
        self.assertEqual(loop.audit["certificate"], "static_only")
        self.assertEqual(publish(), (self.q, "1054"))

    def test_mutated_prefix_fails_even_with_clean_terminal(self):
        for change in [
            lambda m: setattr(m.steps[0], "sql", "SELECT 0"),
            lambda m: setattr(m.steps[1], "sql", "SELECT 0"),
            lambda m: setattr(m.steps[1], "iteration", 12),
            lambda m: m.steps[1].error_objects.clear(),
            lambda m: m.steps[1].error_objects[0].context.update(scope_index=99),
        ]:
            loop, _, publish = self.repair()
            self.assertEqual(publish()[0], self.end)
            change(loop.monitor)
            self.assertEqual(publish(), (self.q, "1054"))

    def test_count_rejects_and_reject_rewritten_budget(self):
        loop, c, publish = self.repair(retry=True)
        self.assertEqual(publish()[0], self.end)
        a = loop.audit
        self.assertEqual(a["rejected"], 1)
        a["events"][-1]["attempt"] = 99
        self.assertEqual(publish()[0], self.q)
        a["events"][-1]["attempt"] = 1
        self.assertEqual(publish()[0], self.end)
        # Delete and renumber a rejection. The public counters look consistent.
        a["events"].pop(0)
        a["events"][0]["attempt"] = 1
        a.update(attempts=2, rejected=0)
        self.assertTrue(audited(5, 5, 2, a["events"]))
        self.assertEqual(publish()[0], self.q)
        self.assertEqual(c.current_sql, self.end)

    def test_identical_cardinalities_different_identity(self):
        self.assertIsNone(inspect_trail({0, 1, 2}, [{1, 2}, {0}, set()]))
        self.assertEqual(inspect_trail({0, 1, 2}, [{1, 3}, {3}, set()]), {0, 1, 2, 3})

    def test_publication_checks_inputs_and_session(self):
        for change in [
            lambda loop, c: c.schema.columns["t"].add("zz"),
            lambda loop, c: setattr(c, "schema", deepcopy(c.schema)),
            lambda loop, c: setattr(c, "db_id", "other"),
            lambda loop, c: setattr(loop, "k_max", 6),
            lambda loop, c: setattr(c, "max_iterations", 10),
            lambda loop, c: c.repair_attempts.clear(),
        ]:
            loop, c, publish = self.repair()
            self.assertEqual(publish()[0], self.end)
            change(loop, c)
            self.assertEqual(publish(), (self.q, "1054"))

    def test_foreign_key_and_config_must_stay_current(self):
        q = "SELECT i.label FROM item i"
        end = (
            "SELECT category.label FROM item i JOIN bridge ON i.ref=bridge.id "
            "JOIN category ON bridge.ref=category.id"
        )
        for when in ["stable", "proposal", "execution", "publication", "config"]:
            schema = catalog()
            ctx = RepairContext("test", q, "test", schema, dialect="mysql", execution_error="1054")
            client, engine = Mock(), Mock()

            def reply(**kw):
                if when == "proposal":
                    schema.foreign_keys.clear()
                return end

            def execute(sql):
                if when == "execution":
                    schema.foreign_keys.clear()
                return [(1,)], None

            client.fix_sql.side_effect = reply
            engine.execute.side_effect = execute
            with redirect_stdout(io.StringIO()):
                config = deepcopy(load_dialect_config("mysql", profile="beaver"))
                loop = RepairOrchestrator(
                    engine, "mysql", dialect_config=config, llm_client=client, k_max=1
                )
                loop.repair(ctx)
            if when == "publication":
                schema.foreign_keys.clear()
            if when == "config":
                config.structural_rules.clear()
            output = verified_output(q, "1054", ctx.current_sql, loop, engine)
            self.assertEqual(output[0], end if when == "stable" else q, when)
            self.assertEqual(loop.audit["accepted"], int(when not in {"proposal", "execution"}))
            self.assertEqual(engine.execute.call_count, int(when != "proposal"))
