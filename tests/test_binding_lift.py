import io
import sqlite3
import unittest
from contextlib import redirect_stdout
from unittest.mock import patch

from postsqlfix.core.cqs import FormalSchema
from postsqlfix.repair.repair_context import RepairContext
from postsqlfix.repair.repair_executor import SQLiteExecutor
from postsqlfix.repair.repair_orchestrator import RepairOrchestrator
from postsqlfix.validation.validator import HierarchicalValidator

ORIGINAL = """SELECT MAX(COUNT(o.order_id))
FROM `order` o JOIN account a ON o.acct_id = a.account_id
WHERE a.district_id = 5 GROUP BY a.account_id"""
LIFT = """WITH per_acct AS (
  SELECT a.account_id AS aid, COUNT(o.order_id) AS n
  FROM `order` o JOIN account a ON o.acct_id = a.account_id
  WHERE a.district_id = 5 GROUP BY a.account_id)
SELECT MAX(n) FROM per_acct"""


class MemorySQLite(SQLiteExecutor):
    def connect(self):
        if self.conn is None:
            self.conn = sqlite3.connect(":memory:")


class BindingLiftTests(unittest.TestCase):
    def setUp(self):
        self.db = MemorySQLite({"database": ":memory:"})
        self.db.connect()
        self.addCleanup(self.db.conn.close)
        self.db.conn.executescript("""
            CREATE TABLE account(account_id INTEGER PRIMARY KEY, district_id INTEGER);
            CREATE TABLE "order"(order_id INTEGER PRIMARY KEY, account_id INTEGER REFERENCES account);
            INSERT INTO account VALUES(10,5),(20,6);
            INSERT INTO "order" VALUES(1,10),(2,10),(3,20);
        """)
        columns = {"order": {"order_id", "account_id"}, "account": {"account_id", "district_id"}}
        self.schema = FormalSchema(
            set(columns),
            columns,
            {"order": {"order_id"}, "account": {"account_id"}},
            [(("order", "account_id"), ("account", "account_id"))],
            {(t, c): "INTEGER" for t, cs in columns.items() for c in cs},
        )

    def run_repair(self, *proposals, original=ORIGINAL):
        # Replay fixed proposals, preserving the real parser, diagnostics, retry loop and monitor.
        with (
            redirect_stdout(io.StringIO()),
            patch("postsqlfix.repair.repair_orchestrator.LLMClient"),
        ):
            validator = HierarchicalValidator(self.schema, dialect="sqlite")
            sql = validator.dialect_config.normalize_identifier_quotes(
                validator._escape_reserved_keywords(original)
            )
            errors = validator.validate_sql(sql).errors
            context = RepairContext(
                query="",
                original_sql=sql,
                current_sql=sql,
                dialect="sqlite",
                schema=self.schema,
                max_iterations=5,
                db_id="example",
                validation_errors=errors,
                execution_error=self.db.execute(original)[1],
            )
            sequence = iter(proposals)
            orchestrator = RepairOrchestrator(sql_executor=self.db, dialect="sqlite")
            orchestrator._call_llm_repair_with_temporal_guidance = lambda *a, **kw: next(
                sequence, "give up"
            )
            result = orchestrator.repair(context)
        return result.current_sql, orchestrator.monitor

    def test_move_preserves_binding_and_predicates_even_with_new_aliases(self):
        renamed = LIFT.replace("`order` o", "`order` ord").replace("o.", "ord.")
        for sql in (LIFT, renamed):
            with self.subTest(sql=sql):
                final, monitor = self.run_repair(sql)
                self.assertEqual(final, sql)
                first, second = monitor.steps[:2]
                self.assertEqual(len(first.error_objects), 2)
                self.assertEqual([e.error_type for e in second.error_objects], ["COLUMN_NOT_FOUND"])
                old = next(e for e in first.error_objects if e.target == "o.acct_id")
                self.assertNotIn(old.message, monitor.fixed_errors)
                self.assertFalse(second.diff_from_previous.where_removed)
                self.assertFalse(second.diff_from_previous.joins_removed)

    def test_staged_mapping_cannot_relabel_active_key(self):
        from postsqlfix.temporal.identity import violation_key

        _, monitor = self.run_repair()
        errors = monitor.steps[0].error_objects
        a, b = map(violation_key, errors)
        self.assertIsNotNone(monitor.assess(errors, [errors[0]], {a: b})[2])
        self.assertFalse(monitor.resolved)
        self.assertFalse(monitor.carried_bindings(errors))

    def test_real_fix_can_follow_the_lift(self):
        fixed = LIFT.replace("o.acct_id", "o.account_id")
        final, monitor = self.run_repair(LIFT, fixed)
        self.assertEqual(final, fixed)
        self.assertEqual(self.db.conn.execute(final).fetchall(), [(2,)])
        old = next(e for e in monitor.initial_errors if e.target == "o.acct_id")
        self.assertIn(old.message, monitor.fixed_errors)
        self.assertIsNone(monitor.candidate_lift_bindings([], [old]))

    def test_carried_identity_does_not_authorize_a_stale_source(self):
        from postsqlfix.api.validator_api import verified_output
        from postsqlfix.core.sql_parser import SQLParser

        lifted = LIFT.replace("`order` o", "`order` ord").replace("o.", "ord.")
        fixed = lifted.replace("ord.acct_id", "ord.account_id")
        _, monitor = self.run_repair(lifted)
        old = [e for e in monitor.steps[0].error_objects if e.target == "o.acct_id"]
        current = monitor.steps[-1].error_objects
        self.assertEqual(monitor._history_keys(old).keys(), monitor._history_keys(current).keys())
        self.assertFalse(monitor.current_diagnostics(old))
        aliases = monitor.candidate_lift_bindings([])
        self.assertIn("stale", monitor.assess(old, [], aliases)[2])
        with (
            redirect_stdout(io.StringIO()),
            patch("postsqlfix.repair.repair_orchestrator.LLMClient"),
        ):
            validator = HierarchicalValidator(self.schema, dialect="sqlite")
            parser = SQLParser("sqlite")
            loop = RepairOrchestrator(self.db, "sqlite")
            loop.monitor = monitor
            snapshot = (dict(monitor.resolved), dict(monitor._lift_bindings), len(monitor.steps))
            ok, why = loop._verify_repair_candidate(lifted, fixed, old, parser, validator, True)
            self.assertFalse(ok)
            self.assertIn("stale", why["reason"])
            self.assertEqual(
                snapshot, (monitor.resolved, monitor._lift_bindings, len(monitor.steps))
            )
            source = monitor.initial_sql
            self.assertEqual(
                verified_output(source, "1054", fixed, loop, self.db), (source, "1054")
            )
            self.assertTrue(
                loop._verify_repair_candidate(lifted, fixed, current, parser, validator, True)[0]
            )
            self.assertEqual(verified_output(source, "1054", fixed, loop, self.db), (fixed, None))
        self.assertEqual(monitor.steps[-1].sql, fixed)
        self.assertEqual(self.db.conn.execute(fixed).fetchall(), [(2,)])

    def test_fixing_the_binding_first_keeps_the_later_lift_checked(self):
        rebound = ORIGINAL.replace("o.acct_id", "o.account_id")
        good = LIFT.replace("o.acct_id", "o.account_id")
        final, _ = self.run_repair(rebound, good)
        self.assertEqual(final, good)
        final, _ = self.run_repair(rebound, good.replace("= 5", "= 6"))
        self.assertEqual(final, rebound)

    def test_reject_unmatched_or_executable_but_changed_frames(self):
        candidates = [
            LIFT.replace("= 5", "= 6"),
            LIFT.replace("WHERE a.district_id = 5", ""),
            LIFT.replace("o.acct_id = a.account_id", "o.acct_id = a.district_id"),
            LIFT.replace("JOIN account", "LEFT JOIN account"),
            LIFT.replace("SELECT MAX(n)", "SELECT MIN(n)"),
            LIFT.replace("COUNT(o.order_id)", "COUNT(o.another_missing_column)"),
            LIFT.replace("o.acct_id", "o.account_id").replace("= 5", "= 6"),
            LIFT.replace(
                "SELECT MAX(n) FROM per_acct",
                ", actual AS (SELECT 42 AS n) SELECT MAX(n) FROM actual",
            ),
        ]
        for candidate in candidates:
            with self.subTest(candidate=candidate):
                final, monitor = self.run_repair(candidate)
                self.assertEqual(final, monitor.initial_sql)
                self.assertFalse(monitor.fixed_errors)

    def test_ambiguous_self_join_and_valid_derived_table(self):
        extra = " JOIN account other ON other.account_id = a.account_id "
        original = ORIGINAL.replace("WHERE", extra + "WHERE")
        ambiguous = LIFT.replace("WHERE", extra + "WHERE")
        final, monitor = self.run_repair(ambiguous, original=original)
        self.assertEqual(final, monitor.initial_sql)
        derived = (
            "SELECT MAX(n) FROM ("
            + LIFT.split("AS (", 1)[1].split(")\nSELECT MAX(n)", 1)[0]
            + ") AS g"
        )
        final, _ = self.run_repair(derived)
        self.assertEqual(final, derived)

    def test_binding_followup_cannot_silently_change_the_district(self):
        altered = LIFT.replace("o.acct_id", "o.account_id").replace("= 5", "= 6")
        self.assertEqual(self.db.conn.execute(altered).fetchall(), [(1,)])
        final, monitor = self.run_repair(LIFT, altered)
        self.assertEqual(final, LIFT)
        old = next(e for e in monitor.initial_errors if e.target == "o.acct_id")
        self.assertNotIn(old.message, monitor.fixed_errors)


if __name__ == "__main__":
    unittest.main()
