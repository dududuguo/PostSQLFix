"""A rejected attempt cannot confer authority or suppress a later valid repair."""

import unittest
from unittest.mock import Mock, patch

from postsqlfix import FormalSchema
from postsqlfix.api.validator_api import verified_output
from postsqlfix.core.sql_parser import SQLParser
from postsqlfix.repair.repair_executor import SQLiteExecutor
from postsqlfix.repair.repair_orchestrator import RepairOrchestrator
from postsqlfix.validation.validator import HierarchicalValidator


class IsolationTests(unittest.TestCase):
    original = "SELECT a FROM t WHERE b='O'Neil'"
    fixed = original.replace("O'Neil", "O''Neil")

    def setUp(self):
        self.db = SQLiteExecutor({"database": ":memory:"})
        self.db.connect()
        self.addCleanup(self.db.close)
        self.db.conn.executescript(
            "CREATE TABLE t(a INT,b TEXT); INSERT INTO t VALUES(1,'O''Neil'),(2,'other');"
        )
        self.db.join_snapshot = 1
        schema = FormalSchema.from_connection(self.db.conn, dialect="sqlite")
        self.parser = SQLParser("sqlite")
        self.v = HierarchicalValidator(schema, "sqlite")
        self.loop = RepairOrchestrator(
            self.db, "sqlite", llm_client=Mock(), dialect_config=self.v.dialect_config
        )
        self.err = self.loop._validate_sql(self.original, self.parser, self.v)["errors"]

    def propose(self, draft):
        return self.loop._verify_repair_candidate(
            self.original, draft, self.err, self.parser, self.v
        )[0]

    def publish(self):
        return verified_output(self.original, "syntax error", self.fixed, self.loop, self.db)[0]

    def test_rejected_raw_variants_do_not_poison_exact_reconstruction(self):
        for changed in ("  FROM", "from", "/* gap */ FROM"):
            draft = self.fixed.replace("FROM", changed)
            self.assertEqual(
                self.loop._sql_state_key(draft, "sqlite"),
                self.loop._sql_state_key(self.fixed, "sqlite"),
            )
            self.assertFalse(self.propose(draft))
            self.assertFalse(self.loop.monitor.resolved)
        self.assertFalse(self.propose(self.fixed + " OR 1=1"))
        self.assertTrue(self.propose(self.fixed))
        self.assertEqual(self.publish(), self.fixed)

    def test_receipt_invalidated_during_execution(self):
        execute = self.db.execute

        def drift(*args, **kw):
            result = execute(*args, **kw)
            self.db.join_snapshot += 1
            return result

        with patch.object(self.db, "execute", side_effect=drift):
            self.assertFalse(self.propose(self.fixed))
        self.assertIsNone(self.loop.last_verified_execution)
        self.assertFalse(self.loop.monitor.resolved)
        self.assertTrue(self.propose(self.fixed))

    def test_receipt_invalidated_after_execution(self):
        self.assertTrue(self.propose(self.fixed))
        self.assertEqual(self.publish(), self.fixed)
        self.db.join_snapshot += 1
        self.assertEqual(self.publish(), self.original)

    def test_rows_cannot_authorize_empty_alignment(self):
        self.assertTrue(self.propose(self.fixed))
        self.loop.last_verified_execution = (self.fixed, "No result returned")
        self.assertEqual(self.publish(), self.original)
