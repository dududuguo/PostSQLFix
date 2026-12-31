"""Regression cases for the monitor and its MySQL adapter."""

import io
import unittest
from contextlib import redirect_stdout
from unittest.mock import Mock, patch

from postsqlfix.analysis.mysql_lookup import RebindPlan
from postsqlfix.api.validator_api import verified_output
from postsqlfix.core.cqs import FormalSchema
from postsqlfix.core.sql_parser import SQLParser
from postsqlfix.diagnostics.error_model import ValidationError
from postsqlfix.repair.repair_context import RepairContext
from postsqlfix.repair.repair_orchestrator import RepairOrchestrator
from postsqlfix.temporal.identity import violation_key
from postsqlfix.temporal.repair_monitor import TemporalRepairMonitor
from postsqlfix.validation.validator import HierarchicalValidator


class MonitorRuntimeTests(unittest.TestCase):
    def setUp(self):
        self.sink = redirect_stdout(io.StringIO())
        self.sink.__enter__()
        self.addCleanup(self.sink.__exit__, None, None, None)
        self.schema = FormalSchema({"t"}, {"t": {"a", "b"}}, {}, [], {})
        self.v = HierarchicalValidator(self.schema, "mysql")
        self.parser = SQLParser("mysql")
        self.client = Mock()
        self.db = Mock()
        self.db.execute.return_value = ([(2,)], None)
        self.loop = RepairOrchestrator(self.db, "mysql", llm_client=self.client)
        self.bad, self.good = "SELECT t.zz FROM t", "SELECT t.a FROM t"

    def verify(self, old, new):
        return self.loop._verify_repair_candidate(
            old, new, self.v.validate_sql(old).errors, self.parser, self.v, True
        )

    def test_cold_context_is_analyzed_before_deciding_to_skip(self):
        ctx = RepairContext("q", self.bad, "db", self.schema)
        self.db.execute.side_effect = [(None, "1054"), ([(1,)], None)]
        self.client.fix_sql.return_value = self.good
        self.assertEqual(self.loop.repair(ctx).current_sql, self.good)
        self.assertEqual(self.loop.audit["attempts"], 1)
        self.assertEqual([c.args[0] for c in self.db.execute.call_args_list], [self.bad, self.good])

    def test_known_executable_never_enters_repair(self):
        for status in (None, "No result returned"):
            ctx = RepairContext("q", self.bad, "db", self.schema)
            self.db.execute.return_value = ([(1,)] if status is None else None, status)
            self.assertEqual(self.loop.repair(ctx).current_sql, self.bad)
            self.assertEqual(self.loop.audit["attempts"], 0)
        self.client.fix_sql.assert_not_called()

    def test_unseeded_monitor_has_no_extra_rights(self):
        owned = self.v.validate_sql(self.bad).errors
        self.loop.monitor = TemporalRepairMonitor(self.bad, owned, "mysql")
        self.assertTrue(self.loop.monitor.current_diagnostics(owned))
        owned[0].context["scope_index"] = 99
        ok, _ = self.loop._verify_repair_candidate(
            self.bad, self.good, owned, self.parser, self.v, True
        )
        self.assertTrue(ok)
        self.assertEqual(self.loop.monitor.steps[0].error_objects[0].context["scope_index"], 0)

    def test_same_sql_token_classes_are_not_equal_identifiers(self):
        key = self.loop._sql_state_key
        for name in ("VAR", "DATE", "YEAR", "TEXT", "SESSION"):
            q = f"SELECT t.a FROM {name} AS t"
            self.assertNotEqual(key(q, "mysql"), key(q.replace(name, name.lower()), "mysql"))
        self.assertEqual(key("SELECT a FROM t", "mysql"), key("SELECT   a  FROM t", "mysql"))
        schema = FormalSchema({"var"}, {"var": {"a"}}, {}, [], {})
        ctx = RepairContext("q", "SELECT t.a FROM VAR AS t", "db", schema, execution_error="1146")
        self.client.fix_sql.return_value = "SELECT t.a FROM var AS t"
        self.assertEqual(self.loop.repair(ctx).current_sql, self.client.fix_sql.return_value)
        self.assertEqual(self.loop.audit["accepted"], 1)
        self.db.execute.assert_called_once()

    def test_whitespace_in_implicit_export_is_observable(self):
        old = "WITH q AS (SELECT 1 + 1 FROM t) SELECT q.bad FROM q"
        good = old.replace("q.bad", "q.`1 + 1`")
        draft = good.replace("SELECT 1 + 1", "SELECT 1+1")
        self.assertFalse(self.verify(old, draft)[0])
        self.assertEqual(len(self.loop.monitor.steps), 1)
        self.assertFalse(self.loop.monitor.resolved)
        self.assertTrue(self.verify(old, good)[0])
        self.db.execute.assert_called_once_with(good)

    def test_menu_cannot_modify_committed_grants(self):
        errors = self.v.validate_sql(self.bad).errors
        monitor = TemporalRepairMonitor(self.bad, errors, "mysql")
        monitor.record_step(0, self.bad, errors)
        errors[0].candidates.append("t.outside")
        errors[0].context["scope_index"] = 99
        for grant in (monitor.initial_errors[0], monitor.steps[0].error_objects[0]):
            self.assertNotIn("t.outside", grant.candidates)
            self.assertEqual(grant.context["scope_index"], 0)

    def test_clean_state_has_no_mysql_proposal_even_with_engine_evidence(self):
        m = TemporalRepairMonitor(self.good, [], "mysql")
        m.record_step(0, self.good, [])
        self.assertTrue(m.assess([], [], {}, execution_failure=True)[2])
        self.loop.monitor = m
        self.loop._execution_failure_sql = self.good
        self.loop._engine_plan = "SELECT t.b FROM t"
        self.assertFalse(self.verify(self.good, self.loop._engine_plan)[0])
        self.db.execute.assert_not_called()
        self.assertEqual(len(m.steps), 1)

    def test_staged_lock_conflict_and_unrelated_warning(self):
        errors = self.v.validate_sql(self.bad).errors
        a = errors[0]
        b = self.v.validate_sql(self.bad.replace("zz", "qq")).errors[0]
        warning = ValidationError("beta", "DIVISION_BY_ZERO_RISK", "SELECT", "warning")
        m = TemporalRepairMonitor(self.bad, [a, b, warning], "mysql")
        self.assertIsNone(m.candidate_lift_bindings([(a, b), (b, a)], [a, b, warning]))
        m.record_step(0, self.bad, [a, b, warning])
        m._lift_bindings[violation_key(a)] = violation_key(a)
        self.assertIn("locked", m.assess([a, b], [], {})[2])
        m.resolved[violation_key(b)] = "old"
        self.assertIsNone(m.candidate_lift_bindings([(a, b)], [b]))
        self.assertEqual(len(m.steps), 1)

    def test_malformed_or_stale_receipts_do_not_publish(self):
        self.assertTrue(self.verify(self.bad, self.good)[0])

        def check():
            self.assertEqual(
                verified_output(self.bad, "1054", self.good, self.loop, self.db), (self.bad, "1054")
            )

        for value in (None, (), (self.good,), [self.good, None], (self.good, None, 0)):
            with patch.object(self.loop, "last_verified_execution", value):
                check()
        for value in (
            None,
            (self.bad,),
            [self.bad, self.db],
            ("old", self.db),
            (self.bad, object()),
        ):
            with patch.object(self.loop, "_verified_origin", value):
                check()
        with patch.object(self.loop, "sql_executor", object()):
            check()
        with patch.object(self.loop, "monitor", None):
            check()
        m = self.loop.monitor
        with patch.object(m, "steps", []):
            check()
        with patch.object(m, "initial_sql", "different"):
            check()
        with patch.object(m.steps[-1], "sql", "other"):
            check()
        with patch.object(m.steps[-1], "error_objects", m.initial_errors):
            check()
        self.db.execute.assert_called_once_with(self.good)

    def test_stale_block_consumes_one_choice_and_does_not_change_history(self):
        class Choices:
            structured_choices = True

            def choose_lookup(self, message, temperature, **kw):
                return 1

        ctx = RepairContext("q", self.bad, "db", self.schema, execution_error="1054")
        plans = [RebindPlan(i, "t.zz", "t", "t", "a") for i in (9, 0)]
        loop = RepairOrchestrator(self.db, "mysql", llm_client=Choices(), temperature=0.0, k_max=2)
        with patch("postsqlfix.repair.repair_orchestrator.lookup_plans", return_value=plans):
            loop.repair(ctx)
        self.assertEqual([e["accepted"] for e in loop.audit["events"]], [False, True])
        self.assertEqual(len(loop.monitor.steps), 2)
        self.assertEqual(loop.audit["stop"], "success")
        self.assertEqual(loop.audit["state_attempts"], 0)
        self.db.execute.assert_called_once_with(ctx.current_sql)

    def test_unrelated_select_slot_is_protected_even_on_partial_progress(self):
        original = "SELECT SUM(COUNT(t.a)),t.zz,t.b FROM t GROUP BY t.b"
        allowed = original.replace("t.zz", "t.b")
        self.assertFalse(self.verify(original, allowed.replace("t.b,t.b", "t.b,0"))[0])
        self.assertTrue(self.verify(original, allowed)[0])
        self.assertEqual(self.loop.monitor.steps[-1].sql, allowed)
        self.assertIsNone(self.loop.last_verified_execution)
        self.db.execute.assert_not_called()

    def test_multihop_prompt_uses_the_checked_path_and_local_role(self):
        schema = FormalSchema(
            {"t", "u", "v"},
            {"t": {"a", "b"}, "u": {"a", "c"}, "v": {"a", "price"}},
            {"u": {"a"}, "v": {"a"}},
            [(("t", "a"), ("u", "a")), (("u", "a"), ("v", "a"))],
            {},
        )
        sql = "SELECT x.price FROM t AS x WHERE x.b>1"
        errors = HierarchicalValidator(schema, "mysql").validate_sql(sql).errors
        old = list(errors[0].candidates)
        ctx = RepairContext(
            "q", sql, "db", schema, validation_errors=errors, execution_error="1054"
        )
        self.loop._call_llm_repair_with_temporal_guidance(ctx, "", missing_join=True)
        prompt = self.client.fix_sql.call_args.kwargs["errors"]
        self.assertIn("Append it after the last source", prompt)
        self.assertIn(
            "INNER JOIN `u` ON `x`.`a` = `u`.`a` INNER JOIN `v` ON `u`.`a` = `v`.`a`", prompt
        )
        self.assertIn(sql, prompt)
        self.assertEqual(old, errors[0].candidates)
        self.assertNotIn("fk_display", errors[0].context)

    def test_fk_table_expression_and_shape_guards(self):
        from postsqlfix.repair.frame import check_frame

        cols = {"t": {"a", "b"}, "u": {"a", "price"}}
        schema = FormalSchema(set(cols), cols, {"u": {"a"}}, [(("t", "a"), ("u", "a"))], {})
        validator = HierarchicalValidator(schema, "mysql")
        q = "SELECT x.price FROM t x"
        errors = validator.validate_sql(q).errors
        good = "SELECT y.price FROM t x JOIN u y ON x.a=y.a"
        for draft in [
            good.replace("JOIN u", "CROSS JOIN u"),
            good.replace("JOIN u", "JOIN another.u"),
            good.replace("JOIN u", "JOIN (SELECT * FROM u)"),
            good.replace("JOIN u y", "JOIN u y(a,price)"),
            good.replace("JOIN u y", "JOIN u x"),
            good.replace("x.a=y.a", "x.a>y.a"),
            good.replace("x.a=y.a", "x.a=y.a AND y.price>0"),
            good.split(" ON ")[0],
            good.replace("x.a=y.a", "x.a=a"),
            good.replace("x.a=y.a", "x.a=abs(y.a)"),
            good.replace("x.a=y.a", "x.a=db.y.a"),
            good.replace("y.price", "db.y.price"),
            good.replace("y.price", "y.*"),
            good.replace("y.price", "price"),
            "SELECT y.price FROM t x JOIN u y USING(a)",
            good + " LIMIT 1",
        ]:
            with self.subTest(draft=draft):
                self.assertTrue(
                    check_frame(
                        q, draft, "mysql", errors, allow_restructure=True, certified_lift=False
                    )
                )
        for start, draft in [
            (q.replace("x.price", "*,x.price"), good.replace("y.price", "*,y.price")),
            (
                "WITH u AS (SELECT b AS price,a FROM t) " + q,
                "WITH u AS (SELECT b AS price,a FROM t) " + good,
            ),
            (
                "SELECT x.b FROM t x WHERE EXISTS (SELECT x.price FROM t z)",
                "SELECT x.b FROM t x WHERE EXISTS (SELECT y.price FROM t z JOIN u y ON z.a=y.a)",
            ),
        ]:
            es = validator.validate_sql(start).errors
            self.assertTrue(es)
            self.assertTrue(
                check_frame(start, draft, "mysql", es, allow_restructure=True, certified_lift=False)
            )

    def test_case_sensitive_catalog_does_not_invent_uppercase_source(self):
        from postsqlfix.validation.layers.gamma import SchemaValidator

        edge = (("t", "a"), ("u", "a"))
        schema = FormalSchema(
            {"t", "u"}, {"t": {"a", "b"}, "u": {"a", "c"}}, {"u": {"a"}}, [edge], {}
        )
        gamma = SchemaValidator("mysql", schema)
        sql = "SELECT X.c FROM T X"
        errors = HierarchicalValidator(schema, "mysql").validate_sql(sql).errors
        self.assertFalse(any(e.context.get("fk_paths") for e in errors))
        self.assertFalse(schema.supports_fk((("t", "b"), ("u", "a"))))
        for fragment in [
            "INNER JOIN",
            "INNER JOIN u ON 1=1",
            "INNER JOIN u ON t.a>u.a",
            "INNER JOIN u ON a=u.a",
            "INNER JOIN u ON t.b=u.a",
            "INNER JOIN v ON t.a=u.a",
            "INNER JOIN u ON t.a=u.a JOIN u ON t.a=u.a",
        ]:
            self.assertFalse(gamma._fk_context([fragment], "u", "c")["fk_paths"], fragment)

    def test_liveness_checks_do_not_publish_or_repair_a_history(self):
        # Inject inconsistent monitoring records to exercise the offline
        # detector separately from the production commit authority.
        errors = self.v.validate_sql(self.bad).errors
        m = TemporalRepairMonitor(self.bad, errors, "mysql")
        self.assertFalse(m.check_invariant())
        self.assertFalse(m.check_safety())
        m.record_step(0, self.bad, errors)
        m.record_step(1, self.good, [])
        m.record_step(2, self.bad, errors)
        self.assertTrue(m.check_liveness()["looping"])
        self.assertTrue(m.check_safety())
        m.record_step(3, "SELECT t.qq FROM t", errors)
        m.record_step(4, "SELECT t.mm FROM t", errors)
        m.record_step(5, "SELECT t.q FROM t", errors)
        self.assertTrue(m.check_liveness()["stuck"])
        self.assertEqual(m.get_statistics()["regression_intercepts"], 1)


if __name__ == "__main__":
    unittest.main()
