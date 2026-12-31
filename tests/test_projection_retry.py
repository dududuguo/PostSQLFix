"""BEAVER menu-selected replacements must keep the producer's public column."""

import contextlib
import io
import unittest
from dataclasses import replace
from unittest.mock import Mock, patch

from postsqlfix.analysis.mysql_lookup import RebindPlan, render_plan
from postsqlfix.api.validator_api import verified_output
from postsqlfix.core.cqs import FormalSchema
from postsqlfix.core.sql_parser import SQLParser
from postsqlfix.diagnostics.dialect.loader import load_dialect_config
from postsqlfix.repair.feedback import EMPTY
from postsqlfix.repair.frame import check_frame
from postsqlfix.repair.mysql_export import binding_view, retry_export
from postsqlfix.repair.repair_context import RepairContext
from postsqlfix.repair.repair_orchestrator import RepairOrchestrator
from postsqlfix.validation.validator import HierarchicalValidator

ERROR = "1054 Unknown column 'd.SCHOOL_AREA_NAME' in 'field list'"
INNER = "SELECT d.SCHOOL_AREA_NAME FROM sis_department d"
SQL = "WITH x AS (" + INNER + ") SELECT x.SCHOOL_AREA_NAME FROM x"
TWO = (
    "WITH x AS (SELECT d.SCHOOL_AREA_NAME, d.DEPARTMENT_BUDGET_CODE FROM sis_department d) "
    "SELECT x.SCHOOL_AREA_NAME, x.DEPARTMENT_BUDGET_CODE FROM x"
)
PLAN = RebindPlan(0, "d.SCHOOL_AREA_NAME", "d", "sis_department", "SCHOOL_NAME")
EXPECTED = SQL.replace("d.SCHOOL_AREA_NAME", "`d`.`SCHOOL_NAME` AS `SCHOOL_AREA_NAME`")


def catalog():
    tables = {"sis_department": {"SCHOOL_NAME", "DEPARTMENT_CODE"}}
    return FormalSchema(
        set(tables),
        tables,
        {},
        [],
        {(t, f): "varchar" for t in tables for f in tables[t]},
        grouping_keys={k: () for k in tables},
    )


class Picker:
    structured_choices = True

    def __init__(self, vote=1):
        self.prompts = []
        self.vote = vote

    def fix_sql(self, *args, **kwargs):
        return "give up"

    def choose_lookup(self, prompt, temperature, *, option_count):
        self.prompts.append(prompt)
        return self.vote


class ProjectionRetryTests(unittest.TestCase):
    def setUp(self):
        quiet = contextlib.redirect_stdout(io.StringIO())
        quiet.__enter__()
        self.addCleanup(quiet.__exit__, None, None, None)
        self.cfg = load_dialect_config("mysql", profile="beaver")
        self.schema = catalog()
        self.parser = SQLParser("mysql")
        self.validator = HierarchicalValidator(self.schema, "mysql", dialect_config=self.cfg)
        self.picker = Picker()
        self.db = Mock()
        self.db.join_snapshot = 1
        self.loop = RepairOrchestrator(
            self.db,
            "mysql",
            dialect_config=self.cfg,
            llm_client=self.picker,
            max_candidates_per_state=5,
        )

    def errors(self, sql):
        return self.loop._validate_sql(sql, self.parser, self.validator)["errors"]

    def run_one(self, sql=SQL, outcome=([(1,)], None), execute=None):
        self.db.execute.side_effect = execute or (lambda q: (None, ERROR) if q == sql else outcome)
        ctx = RepairContext("list school names", sql, "dw", self.schema, execution_error=ERROR)
        self.loop.repair(ctx)
        return verified_output(sql, ERROR, ctx.current_sql, self.loop, self.db)

    def test_one_name_and_budget(self):
        self.assertEqual(self.run_one(), (EXPECTED, None))
        self.assertEqual(len(self.picker.prompts), 1)
        self.assertEqual(
            [(e["attempt"], e["accepted"]) for e in self.loop.audit["events"]],
            [(1, False), (2, False), (3, True)],
        )
        self.assertEqual(self.loop.audit["events"][-1]["proposal"], "selected_export")
        self.assertEqual(self.loop._role_grant, None)
        self.assertEqual(self.loop.last_verified_execution, (EXPECTED, None))
        self.assertEqual([s.sql for s in self.loop.monitor.steps], [SQL, EXPECTED])

    def test_partial_then_complete(self):
        def execute(q):
            if "d.SCHOOL_AREA_NAME" in q or "d.DEPARTMENT_BUDGET_CODE" in q:
                return None, ERROR
            return [(1,)], None

        sql, status = self.run_one(TWO, execute=execute)
        self.assertIsNone(status)
        self.assertIn("`d`.`DEPARTMENT_CODE` AS `DEPARTMENT_BUDGET_CODE`", sql)
        self.assertIn("`d`.`SCHOOL_NAME` AS `SCHOOL_AREA_NAME`", sql)
        self.assertEqual([len(s.error_objects) for s in self.loop.monitor.steps], [2, 1, 0])
        self.assertEqual([e["attempt"] for e in self.loop.audit["events"]], [1, 2, 3, 1, 2, 3])
        self.assertEqual(len(self.loop.monitor.resolved), 2)

    def test_partial_cannot_publish(self):
        self.loop.k_max = 3
        self.assertEqual(self.run_one(TWO, execute=lambda _: (None, ERROR)), (TWO, ERROR))
        self.assertEqual(self.loop.audit["accepted"], 1)
        self.assertIsNone(self.loop.last_verified_execution)

    def test_retry_may_only_retire_its_own_obligation(self):
        # Simulate a faulty analysis that drops the untouched second reference.
        validate = self.loop._validate_sql

        def lose_other(sql, *args):
            result = validate(sql, *args)
            if " AS `SCHOOL_AREA_NAME`" in sql or " AS `DEPARTMENT_BUDGET_CODE`" in sql:
                return {**result, "errors": []}
            return result

        self.loop.k_max = 3
        with patch.object(self.loop, "_validate_sql", side_effect=lose_other):
            self.assertEqual(self.run_one(TWO), (TWO, ERROR))
        event = self.loop.audit["events"][-1]
        self.assertEqual(event["proposal"], "selected_export")
        self.assertIn("only the selected binding", event["reason"])
        self.assertFalse(self.loop.monitor.resolved)
        self.assertEqual([s.sql for s in self.loop.monitor.steps], [TWO])

    def test_unavailable_and_stale_receipt_are_not_success(self):
        for err in ("1054", "3024 timeout", "2013 Lost connection"):
            with self.subTest(err=err):
                self.assertEqual(self.run_one(outcome=(None, err)), (SQL, ERROR))
                self.assertIsNone(self.loop.last_verified_execution)
                self.assertFalse(self.loop.monitor.resolved)
                self.assertIsNone(self.loop._role_grant)
        self.assertEqual(self.run_one(outcome=([], EMPTY)), (EXPECTED, EMPTY))
        self.db.join_snapshot = 2
        self.assertEqual(verified_output(SQL, ERROR, EXPECTED, self.loop, self.db), (SQL, ERROR))

    def test_lost_receipt_charges_the_retry_but_stops_further_proposals(self):
        for status in ("2013 Lost connection", "3024 timeout", "1054 Unknown column 'timeout'"):
            with self.subTest(status=status):
                self.picker.fix_sql = Mock(return_value="SELECT 1")
                self.assertEqual(self.run_one(outcome=(None, status)), (SQL, ERROR))
                self.assertFalse(self.loop.monitor.resolved)
                self.assertIsNone(self.loop.last_verified_execution)
                self.assertIsNone(self.loop._role_grant)
                self.assertEqual(self.loop.audit["events"][2]["proposal"], "selected_export")
                if status.startswith("1054"):
                    self.assertGreater(self.picker.fix_sql.call_count, 1)
                    self.assertNotEqual(self.loop.audit["stop"], "unavailable")
                else:
                    self.assertEqual(self.loop.audit["stop"], "unavailable")
                    self.assertEqual(self.loop.audit["attempts"], 3)
                    self.assertEqual(self.picker.fix_sql.call_count, 1)

    def test_exhaustion_and_abstention(self):
        self.loop.k_max = 2
        self.assertEqual(self.run_one(), (SQL, ERROR))
        self.assertEqual(self.loop.audit["attempts"], 2)
        self.loop.k_max = None
        self.picker.vote = 0
        self.assertEqual(self.run_one(), (SQL, ERROR))
        self.assertFalse(
            any(e.get("proposal") == "selected_export" for e in self.loop.audit["events"])
        )

    def test_state_limit_and_no_reusable_authority(self):
        # A plan alone cannot create authority or initialize a repair session.
        valid, detail = self.loop._verify_repair_candidate(
            SQL, EXPECTED, self.errors(SQL), self.parser, self.validator, projection=PLAN
        )
        self.assertFalse(valid)
        self.assertEqual(detail["reason"], "Missing current binding choice")
        self.assertIsNone(self.loop.monitor)
        self.loop.max_candidates_per_state = 2
        self.assertEqual(self.run_one(), (SQL, ERROR))
        self.assertEqual([e["attempt"] for e in self.loop.audit["events"]], [1, 2])
        self.assertEqual(self.loop.audit["events"][-1]["proposal"], "local_retry")
        self.loop.max_candidates_per_state = 5
        valid, detail = self.loop._verify_repair_candidate(
            SQL, EXPECTED, self.errors(SQL), self.parser, self.validator, projection=PLAN
        )
        self.assertFalse(valid)
        self.assertEqual(detail["reason"], "Missing current binding choice")
        self.assertFalse(self.loop.monitor.resolved)

    def test_opt_out_and_source_receipt(self):
        self.assertEqual(self.run_one(execute=lambda _: (None, "1064 syntax error")), (SQL, ERROR))
        self.assertEqual(self.run_one(), (EXPECTED, None))
        original_prompt = self.picker.prompts[-1]
        with patch.dict(self.cfg.structural_rules, retry_selected_export=False):
            self.assertEqual(self.run_one(), (SQL, ERROR))
        self.assertEqual(original_prompt, self.picker.prompts[-1])

    def test_keep_existing_terminal_choice_and_non_projection_work(self):
        self.schema.columns["sis_department"].add("AREA_NAME")
        # A suffix candidate has an older, independently verified repair route.
        self.assertEqual(self.run_one(), (EXPECTED.replace("`SCHOOL_NAME`", "`AREA_NAME`"), None))
        self.assertEqual(self.loop.audit["events"][-1]["proposal"], "binding_export")
        self.picker.vote = 2
        self.assertEqual(self.run_one(), (SQL, ERROR))
        self.assertEqual(self.loop.audit["events"][1]["replacement"], "SCHOOL_NAME")
        self.assertFalse(
            any(e.get("proposal") == "selected_export" for e in self.loop.audit["events"])
        )
        for q in (
            TWO.replace("x.SCHOOL_AREA_NAME, x.DEPARTMENT_BUDGET_CODE", "x.SCHOOL_AREA_NAME"),
            SQL.replace(" FROM sis_department d)", " FROM sis_department d WHERE d.MISSING = 3)"),
            SQL.replace("SELECT x.SCHOOL_AREA_NAME", "SELECT x.SCHOOL_AREA_NAME, x.OTHER"),
        ):
            with self.subTest(q=q):
                self.assertIsNone(
                    retry_export(q, render_plan(q, PLAN), PLAN, self.errors(q), self.schema)
                )

    def test_snapshot_switch_during_choice(self):
        def choose(*args, **kw):
            self.db.join_snapshot = 2
            return 1

        self.picker.choose_lookup = choose
        self.assertEqual(self.run_one(), (SQL, ERROR))
        self.assertFalse(self.loop.monitor.resolved)

    def test_frame_needs_exact_selection_and_cannot_borrow(self):
        errors = self.errors(SQL)
        plain = render_plan(SQL, PLAN)
        self.assertEqual(retry_export(SQL, plain, PLAN, errors, self.schema), EXPECTED)
        self.assertEqual(binding_view(SQL, EXPECTED, PLAN, errors, self.schema), plain)

        def reasons(s, plan=None):
            return check_frame(
                SQL,
                s,
                "mysql",
                errors,
                allow_restructure=False,
                certified_lift=False,
                mysql_config=self.cfg,
                schema=self.schema,
                projection=plan,
            )

        self.assertTrue(reasons(EXPECTED))
        self.assertFalse(reasons(EXPECTED, PLAN))
        for damaged in (
            EXPECTED + " LIMIT 1",
            EXPECTED.replace("`SCHOOL_AREA_NAME`", "`other`"),
            EXPECTED.replace("x.SCHOOL_AREA_NAME", "x.SCHOOL_NAME"),
            EXPECTED.replace("`SCHOOL_NAME`", "`DEPARTMENT_CODE`"),
            EXPECTED.replace("SELECT `d`", "SELECT DISTINCT `d`"),
        ):
            self.assertTrue(reasons(damaged, PLAN), damaged)
        for p in (
            replace(PLAN, alias="other"),
            replace(PLAN, block=-1),
            replace(PLAN, column="missing"),
            replace(PLAN, table="elsewhere"),
            replace(PLAN, extra=(("d.x", "SCHOOL_NAME"),)),
        ):
            self.assertIsNone(retry_export(SQL, plain, p, errors, self.schema))
            self.assertTrue(reasons(EXPECTED, p))
        self.assertIsNone(retry_export(SQL, plain + " LIMIT 1", PLAN, errors, self.schema))

    def test_only_direct_unique_consumed_physical_output(self):
        for q in (
            SQL.replace("x AS (", "x(SCHOOL_AREA_NAME) AS ("),
            SQL.replace("WITH ", "WITH RECURSIVE "),
            SQL.replace("SELECT x.SCHOOL_AREA_NAME", "SELECT 1"),
            SQL.replace(" FROM sis", ",d.* FROM sis"),
            SQL.replace(" FROM sis", ",d.SCHOOL_NAME AS school_area_name FROM sis"),
            SQL.replace(" FROM sis", " AS SCHOOL_AREA_NAME FROM sis"),
            SQL.replace("d.SCHOOL_AREA_NAME", "LOWER(d.SCHOOL_AREA_NAME)"),
            SQL + " JOIN sis_department z ON x.SCHOOL_AREA_NAME=z.SCHOOL_NAME",
            SQL.replace(" d)", " d JOIN sis_department e ON d.SCHOOL_AREA_NAME=e.SCHOOL_NAME)"),
        ):
            with self.subTest(q=q):
                self.assertIsNone(
                    retry_export(q, render_plan(q, PLAN), PLAN, self.errors(q), self.schema)
                )
        for flag in (
            "diagnostic_only",
            "qualifier_owners",
            "keep_role",
            "recursive_slot",
            "lookup_plans",
            "fk_paths",
        ):
            e = self.errors(SQL)[0]
            e.context[flag] = True
            self.assertIsNone(retry_export(SQL, render_plan(SQL, PLAN), PLAN, [e], self.schema))
        self.assertIsNone(retry_export(SQL, render_plan(SQL, PLAN), PLAN, [], self.schema))

    def test_alias_in_derived_table_and_repeated_uses(self):
        q = (
            "SELECT x.SCHOOL_AREA_NAME FROM (SELECT d.SCHOOL_AREA_NAME, COUNT(*) AS n "
            "FROM sis_department d WHERE d.SCHOOL_AREA_NAME <> 'Other' GROUP BY d.SCHOOL_AREA_NAME) x"
        )
        sql, status = self.run_one(q)
        self.assertIsNone(status)
        self.assertEqual(sql.count("`d`.`SCHOOL_NAME`"), 3)
        self.assertEqual(sql.count(" AS `SCHOOL_AREA_NAME`"), 1)
        self.assertTrue(sql.startswith("SELECT x.SCHOOL_AREA_NAME FROM ("))
