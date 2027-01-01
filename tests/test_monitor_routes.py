"""End-to-end arbitration. Test the menu and the independent monitor together."""

import unittest
from copy import deepcopy
from unittest.mock import Mock

from postsqlfix import FormalSchema
from postsqlfix.api.validator_api import verified_output
from postsqlfix.core.sql_parser import SQLParser
from postsqlfix.diagnostics.dialect.loader import load_dialect_config
from postsqlfix.repair.dialects.sqlite import catalog_choices, catalog_patch
from postsqlfix.repair.repair_context import RepairContext
from postsqlfix.repair.repair_executor import SQLiteExecutor
from postsqlfix.repair.repair_orchestrator import RepairOrchestrator
from postsqlfix.validation.validator import HierarchicalValidator


class JoinAlternatives(unittest.TestCase):
    sql = (
        "SELECT SUM(a.n) FROM authors a JOIN topics t ON t.topic=a.topic AND a.author_id>0 "
        "WHERE t.topic=(SELECT MIN(local.topic) FROM topics local)"
    )

    def setUp(self):
        self.db = SQLiteExecutor({"database": ":memory:"})
        self.db.connect()
        self.addCleanup(self.db.close)
        self.db.conn.executescript("""
            CREATE TABLE authors(author_id INTEGER PRIMARY KEY, n INTEGER);
            CREATE TABLE topics(topic INTEGER PRIMARY KEY);
            CREATE TABLE tags(author_id INT REFERENCES authors, topic INT REFERENCES topics);
            INSERT INTO authors VALUES (1, 6000000000000000000);
            INSERT INTO topics VALUES (11), (12);
            INSERT INTO tags VALUES (1,11), (1,11), (1,12);
        """)
        self.schema = FormalSchema.from_connection(self.db.conn, dialect="sqlite")
        self.v = HierarchicalValidator(
            self.schema, "sqlite", dialect_config=deepcopy(load_dialect_config("sqlite"))
        )
        self.cfg = self.v.dialect_config
        self.p = SQLParser("sqlite")
        self.model = Mock()
        self.loop = RepairOrchestrator(
            self.db, "sqlite", llm_client=self.model, dialect_config=self.cfg, k_max=2
        )
        self.errors = self.loop._validate_sql(self.sql, self.p, self.v)["errors"]
        self.direct = catalog_patch(self.sql, self.errors, self.schema, self.cfg)
        (self.menu,) = catalog_choices(self.sql, self.errors, self.schema, self.cfg)

    def test_independent_menu_plan_after_failed_join(self):
        # Each author contributes once. The join over duplicate tags overflows
        # in SQLite itself, whereas tuple membership still returns one row.
        self.assertEqual(self.direct.action, "joint_path")
        self.assertEqual(self.menu.action, "tuple_membership")
        self.assertIn("overflow", self.db.execute(self.direct.sql)[1])
        self.assertEqual(self.db.execute(self.menu.sql)[0], [(6000000000000000000,)])
        self.model.fix_sql.return_value = "Option 1"
        failure = self.db.execute(self.sql)[1]
        ctx = RepairContext(
            "Sum each tagged author once",
            self.sql,
            "db",
            self.schema,
            "sqlite",
            execution_error=failure,
            max_iterations=1,
        )
        self.loop.repair(ctx)
        final, error = verified_output(self.sql, failure, ctx.current_sql, self.loop, self.db)
        self.assertIsNone(error)
        self.assertEqual(final, self.menu.sql)
        self.assertEqual(self.loop.audit["certificate"], "rows")
        self.assertEqual(
            [(e["attempt"], e["accepted"]) for e in self.loop.audit["events"]],
            [(1, False), (2, True)],
        )
        self.assertEqual(len(self.loop.monitor.steps), 2)

    def test_menu_grant_does_not_include_other_edits(self):
        candidate = self.menu.sql
        for bad in (
            candidate.replace("a.author_id>0", "a.author_id>1"),
            candidate.replace("MIN(", "MAX("),
            candidate.replace("SUM(a.n)", "SUM(1)"),
            candidate + " UNION ALL SELECT 1",
            candidate.replace("t.topic) IN", "a.author_id) IN"),
            candidate.replace(
                "JOIN topics", 'JOIN "tags" ON a.author_id="tags".author_id JOIN topics'
            ),
        ):
            self.assertNotEqual(bad, candidate)
            ok, _ = self.loop._verify_repair_candidate(
                self.sql, bad, self.errors, self.p, self.v, True
            )
            self.assertFalse(ok, bad)
            self.assertFalse(self.loop.monitor.resolved)
            self.assertIsNone(self.loop.last_verified_execution)

    def test_both_plans_remain_eligible_under_their_own_contracts(self):
        self.db.conn.execute("UPDATE authors SET n=5")
        for choice in (self.direct, self.menu):
            loop = RepairOrchestrator(
                self.db, "sqlite", llm_client=self.model, dialect_config=self.cfg
            )
            ok, _ = loop._verify_repair_candidate(
                self.sql, choice.sql, self.errors, self.p, self.v, True
            )
            self.assertTrue(ok, choice.action)
        self.assertEqual(self.db.execute(self.direct.sql)[0], [(10,)])
        self.assertEqual(self.db.execute(self.menu.sql)[0], [(5,)])

    def test_disabling_membership_removes_only_its_witness(self):
        self.cfg.structural_rules["tuple_membership"] = False
        self.assertFalse(
            self.loop._verify_repair_candidate(
                self.sql, self.menu.sql, self.errors, self.p, self.v, True
            )[0]
        )
        self.db.conn.execute("UPDATE authors SET n=5")
        self.assertTrue(
            self.loop._verify_repair_candidate(
                self.sql, self.direct.sql, self.errors, self.p, self.v, True
            )[0]
        )


class Picker:
    structured_choices = True

    def __init__(self, letters=()):
        self.menus = []
        self.letters = iter(letters)

    def fix_sql(self, **kwargs):
        return "give up"

    def choose_lookup(self, prompt, temperature, *, option_count):
        self.menus.append((prompt, option_count))
        return next(self.letters, 1)


class SourceWindow(unittest.TestCase):
    sql = "SELECT d.id, d.title, COUNT(*) FROM dept d GROUP BY d.id"

    def run_case(self, k, depth, local, keys, letters=()):
        cols = {f"dept_{i}": {"id", "title"} for i in range(10)}
        schema = FormalSchema(
            set(cols),
            cols,
            {f"dept_{i}": {"id"} for i in keys},
            [],
            {(t, c): "int" for t in cols for c in cols[t]},
        )
        cfg = load_dialect_config("mysql", profile="beaver")
        picker = Picker(letters)
        db = Mock()
        db.execute.return_value = ([(1, 2, 1)], None)
        loop = RepairOrchestrator(
            db,
            "mysql",
            llm_client=picker,
            dialect_config=cfg,
            k_max=k,
            max_candidates_per_state=local,
        )
        ctx = RepairContext(
            "titles", self.sql, "db", schema, "mysql", execution_error="1146", max_iterations=depth
        )
        loop.repair(ctx)
        return ctx, loop, picker.menus

    def test_scan_past_partial_plans_on_last_global_or_depth_slot(self):
        for k, depth in ((2, 5), (None, 1)):
            with self.subTest(k=k, depth=depth):
                ctx, loop, menus = self.run_case(k, depth, 5, [9])
                self.assertEqual(len(menus), 1)
                self.assertEqual(menus[0][1], 1)
                self.assertIn("dept_9", ctx.current_sql)
                self.assertEqual(loop.audit["attempts"], 2)
                self.assertEqual(loop.audit["certificate"], "rows")
                self.assertEqual(loop.monitor.regression_intercept_count, 0)

    def test_last_local_slot_can_still_commit_partial(self):
        ctx, loop, menus = self.run_case(None, 5, 2, [9])
        self.assertEqual(menus[0][1], 8)
        self.assertIn("dept_0", ctx.repair_attempts[0])
        self.assertEqual(loop.audit["events"][1]["attempt"], 2)
        self.assertTrue(loop.audit["events"][1]["accepted"])

    def test_survivors_stay_ordered_and_new_options_fill_gaps(self):
        _, loop, menus = self.run_case(2, 5, 5, [2, 5, 9])
        prompt, count = menus[0]
        self.assertEqual(count, 3)
        for letter, name in zip("ABC", ("dept_2", "dept_5", "dept_9")):
            self.assertIn(f"{letter}. `dept` -> `{name}`", prompt)
        self.assertEqual(loop.audit["attempts"], 2)

    def test_spent_budget_does_not_reopen_a_menu(self):
        ctx, loop, menus = self.run_case(1, 5, 5, [9])
        self.assertFalse(menus)
        self.assertEqual(ctx.current_sql, self.sql)
        self.assertEqual(loop.audit["attempts"], 1)

    def test_last_global_trial_recomputes_visible_sources(self):
        ctx, loop, menus = self.run_case(3, 5, 5, [5, 8], [None, 2])
        self.assertEqual([size for _, size in menus], [8, 2])
        self.assertIn("A. `dept` -> `dept_5`", menus[1][0])
        self.assertIn("B. `dept` -> `dept_8`", menus[1][0])
        self.assertIn("dept_8", ctx.current_sql)
        self.assertEqual([e["accepted"] for e in loop.audit["events"]], [False, False, True])
        self.assertEqual(len(loop.monitor.steps), 2)
        self.assertEqual(loop.audit["certificate"], "rows")

    def test_no_closing_source_does_not_commit_a_dead_end(self):
        ctx, loop, menus = self.run_case(3, 5, 5, [], [None])
        self.assertEqual(len(menus), 1)
        self.assertFalse(loop.monitor.resolved)
        self.assertEqual(loop.audit["attempts"], 2)
        self.assertEqual(ctx.current_sql, self.sql)

    def test_failed_native_function_spacing_does_not_hide_the_source_repair(self):
        schema = FormalSchema(
            {"dept_9"}, {"dept_9": {"id", "title"}}, {"dept_9": {"id"}}, [], {}
        )
        cfg = load_dialect_config("mysql", profile="beaver")
        good = self.sql.replace("FROM dept", "FROM `dept_9`")
        bad = good.replace("COUNT(", "COUNT (")
        picker = Picker()
        picker.fix_sql = Mock(side_effect=[bad, "give up"])
        db = Mock()
        db.execute.side_effect = [(None, "Error executing SQL: 1064 syntax error"), ([(1,2,1)], None)]
        loop = RepairOrchestrator(db, "mysql", llm_client=picker, dialect_config=cfg, k_max=3)
        ctx = RepairContext("titles", self.sql, "db", schema, execution_error="1146")
        loop.repair(ctx)
        self.assertEqual(ctx.current_sql, good)
        self.assertEqual(loop.audit["certificate"], "rows")
        self.assertEqual([call.args[0] for call in db.execute.call_args_list], [bad, good])
        self.assertEqual(loop.audit["attempts"], 3)
        self.assertEqual(loop._proposal_key(good, "mysql"),
                         loop._proposal_key(good.replace("FROM ", "FROM   "), "mysql"))
        self.assertNotEqual(loop._proposal_key(good, "mysql"), loop._proposal_key(bad, "mysql"))
