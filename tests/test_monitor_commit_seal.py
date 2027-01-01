"""Exercise the same commit boundaries for all three SQL adapters."""

import unittest
from unittest.mock import Mock

from postsqlfix import FormalSchema
from postsqlfix.api.validator_api import verified_output
from postsqlfix.core.sql_parser import SQLParser
from postsqlfix.repair.repair_context import RepairContext
from postsqlfix.repair.repair_orchestrator import RepairOrchestrator
from postsqlfix.temporal.repair_monitor import TemporalRepairMonitor
from postsqlfix.validation.validator import HierarchicalValidator


class CommitSealTests(unittest.TestCase):
    dialects = ("mysql", "sqlite", "postgres")
    start = "SELECT t.xx, t.yy FROM t"
    mid = "SELECT t.a, t.yy FROM t"
    final = "SELECT t.a, t.b FROM t"

    def setUp(self):
        self.schema = FormalSchema({"t"}, {"t": {"a", "b"}}, {}, [], {})

    def prepare(self, dialect):
        self.db = Mock(spec=["execute"])
        self.db.execute.return_value = ([(1, 2)], None)
        self.loop = RepairOrchestrator(self.db, dialect, llm_client=Mock())
        self.validator = HierarchicalValidator(self.schema, dialect)
        self.parser = SQLParser(dialect)

    def submit(self, sql, after):
        errors = self.loop._validate_sql(sql, self.parser, self.validator)["errors"]
        return self.loop._verify_repair_candidate(sql, after, errors, self.parser, self.validator)[
            0
        ]

    def test_ancestor_mutation_cannot_be_published(self):
        for dialect in self.dialects:
            with self.subTest(dialect=dialect):
                self.prepare(dialect)
                self.assertTrue(self.submit(self.start, self.mid))
                self.assertTrue(self.submit(self.mid, self.final))

                def publish():
                    return verified_output(self.start, "bad", self.final, self.loop, self.db)[0]

                self.assertEqual(publish(), self.final)
                self.loop.monitor.steps[0].error_objects[0].context.clear()
                self.assertEqual(publish(), self.start)

    def test_engine_hint_needs_a_fresh_failure_and_complete_trace(self):
        sql = "SELECT ROUND(a, 2) FROM t"
        failure = "function round(double precision, integer) does not exist"
        for status in (failure, None, "No result returned", "connection closed"):
            with self.subTest(status=status):
                self.prepare("postgres")
                self.db.execute.side_effect = [(None if status else [(1,)], status), ([(1,)], None)]
                ctx = RepairContext(
                    "round", sql, "db", self.schema, "postgres", execution_error=failure
                )
                candidate = self.loop.repair(ctx).current_sql
                output = verified_output(sql, failure, candidate, self.loop, self.db)[0]
                if status == failure:
                    self.assertNotEqual(candidate, sql)
                    self.assertEqual(output, candidate)
                    self.assertEqual(self.loop.audit["certificate"], "rows")
                    self.assertEqual(len(self.loop.monitor.resolved), 1)
                else:
                    self.assertEqual(output, sql)
                    self.assertEqual(self.db.execute.call_count, 1)

    def test_erased_trail_is_not_a_fresh_session(self):
        for dialect in self.dialects:
            with self.subTest(dialect=dialect):
                self.prepare(dialect)
                self.assertTrue(self.submit(self.start, self.mid))
                self.loop.monitor.steps.clear()
                self.assertFalse(self.submit(self.start, self.final))
                self.db.execute.assert_not_called()

    def test_commit_rechecks_progress_and_transport(self):
        for dialect in self.dialects:
            self.prepare(dialect)
            errors = self.validator.validate_sql(self.start).errors
            for aliases, sql, proposed in (
                ({}, self.start, errors),
                ({"orphan": "orphan"}, self.final, []),
            ):
                with self.subTest(dialect=dialect, aliases=aliases):
                    m = TemporalRepairMonitor(self.start, errors, dialect)
                    m.record_step(0, self.start, errors)
                    old = m.ledger_stamp()
                    with self.assertRaises(ValueError):
                        m.accept_transition(aliases, None, sql, proposed)
                    self.assertEqual(m.ledger_stamp(), old)

    def test_replaying_context_does_not_refill_budget(self):
        for dialect in self.dialects:
            with self.subTest(dialect=dialect):
                self.prepare(dialect)
                self.loop.llm_client.fix_sql.return_value = self.start
                self.db.execute.return_value = (None, "no such column: t.xx")
                ctx = RepairContext(
                    "q",
                    self.start,
                    "db",
                    self.schema,
                    dialect,
                    execution_error="no such column: t.xx",
                )
                self.loop.repair(ctx)
                charged = self.loop.llm_client.fix_sql.call_count
                self.assertGreater(charged, 0)
                self.loop.repair(ctx)
                self.assertEqual(self.loop.llm_client.fix_sql.call_count, charged)
                events = self.loop.audit["events"].copy()
                self.assertFalse(self.loop._has_budget())
                ok, _ = self.loop._attempt(
                    "auto",
                    self.start,
                    self.final,
                    self.loop.monitor.steps[0].error_objects,
                    self.parser,
                    self.validator,
                )
                self.assertFalse(ok)
                self.assertEqual(self.loop.audit["events"], events)
