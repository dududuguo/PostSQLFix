"""Negative and positive controls for the relation checks before execution."""

import unittest
from unittest.mock import patch

from postsqlfix import FormalSchema, repair_query
from postsqlfix.core.sql_parser import SQLParser
from postsqlfix.diagnostics.dialect.loader import load_dialect_config
from postsqlfix.repair.frame import check_frame
from postsqlfix.repair.llm_client import LLMClient
from postsqlfix.repair.postgres_plan import ScopedPlan
from postsqlfix.repair.repair_executor import SQLiteExecutor
from postsqlfix.repair.repair_orchestrator import RepairOrchestrator
from postsqlfix.validation.validator import HierarchicalValidator


class RelationFrameTests(unittest.TestCase):
    def setUp(self):
        self.db = self.enterContext(SQLiteExecutor({"database": ":memory:"}))
        self.db.conn.executescript("""
            CREATE TABLE farm(id INTEGER PRIMARY KEY, rate INTEGER, code INTEGER);
            CREATE TABLE bay(id INTEGER PRIMARY KEY, farm_id INTEGER REFERENCES farm(id));
            INSERT INTO farm VALUES (1,1,4),(2,3,7);
            INSERT INTO bay VALUES (3,1);
        """)
        self.schema = FormalSchema.from_connection(self.db.conn, dialect="sqlite")

    def diagnostics(self, old, dialect="postgres"):
        validator = HierarchicalValidator(self.schema, dialect)
        return RepairOrchestrator._validate_sql(None, old, SQLParser(dialect), validator)["errors"]

    def check(self, old, new, dialect="postgres", **opts):
        errors = self.diagnostics(old, dialect)
        self.assertTrue(errors, old)
        return check_frame(
            old,
            new,
            dialect,
            errors,
            schema=self.schema,
            allow_restructure=True,
            certified_lift=False,
            terminal=True,
            **opts,
        )

    def test_operand_identity_is_resolved_per_predicate(self):
        for condition in (
            "bad=id",
            "id=(bad)",
            "bad <> id",
            "bad>=id",
            "bad IS NOT DISTINCT FROM id",
            "COALESCE(bad,0)=COALESCE(id,0)",
            "bad IN (id)",
            "bad BETWEEN id AND 8",
            "bad=id OR id=id",
        ):
            old = "SELECT rate FROM farm f WHERE " + condition
            with self.subTest(sql=old):
                self.assertTrue(self.check(old, old.replace("bad", "f.id")))
                self.assertFalse(self.check(old, old.replace("bad", "f.rate")))
        # An unrelated old reflexive comparison isn't a ban on repairs.
        old = "SELECT bad FROM farm WHERE id=id"
        self.assertFalse(self.check(old, old.replace("bad", "rate")))
        old = "SELECT rate FROM farm WHERE bad = rate + 1"
        self.assertFalse(self.check(old, old.replace("bad", "rate")))

    def test_roles_are_occurrences(self):
        q = "SELECT a.id FROM farm a JOIN farm b ON a.id=b.id WHERE a.bad=b.id"
        self.assertFalse(self.check(q, q.replace("a.bad", "a.id")))
        self.assertTrue(self.check(q, q.replace("a.bad", "b.rate")))
        self.assertTrue(self.check(q, q.replace("a.bad", "b.id")))

    def test_preserve_each_outer_read(self):
        for q in (
            "SELECT f.id FROM farm f WHERE EXISTS (SELECT 1 FROM bay b WHERE b.farm_id=f.bad)",
            "SELECT f.id FROM farm f WHERE EXISTS (SELECT 1 FROM bay b WHERE b.farm_id=f.bad AND b.id=f.rate)",
            "WITH p AS (SELECT id,rate FROM farm) SELECT f.id FROM p f WHERE EXISTS (SELECT 1 FROM bay b WHERE b.farm_id=f.bad)",
            "SELECT f.id FROM farm f WHERE EXISTS (SELECT 1 FROM farm g WHERE EXISTS (SELECT 1 FROM bay b WHERE b.farm_id=f.bad))",
            "SELECT f.id FROM farm f WHERE f.id IN (SELECT b.id FROM bay b WHERE b.farm_id=f.bad)",
            "SELECT f.id FROM farm f WHERE EXISTS (SELECT 1 FROM bay b WHERE f.bad>0)",
        ):
            with self.subTest(q=q):
                self.assertFalse(self.check(q, q.replace("f.bad", "f.id")))
                self.assertTrue(self.check(q, q.replace("f.bad", "b.id")))
                self.assertTrue(self.check(q, q.replace("f.bad", "id")))
        old = "SELECT f.id FROM farm f JOIN farm g ON f.id=g.id WHERE EXISTS (SELECT 1 FROM bay b WHERE b.farm_id=f.bad)"
        self.assertTrue(self.check(old, old.replace("f.bad", "g.id")))
        self.assertFalse(self.check(old, old.replace("f.bad", "f.id")))

    def test_nearest_declaration_wins(self):
        q = "SELECT f.id FROM farm f WHERE EXISTS (SELECT 1 FROM bay f WHERE f.bad=f.farm_id)"
        self.assertFalse(self.check(q, q.replace("f.bad", "f.id")))
        q = "SELECT f.id FROM farm f WHERE EXISTS (SELECT 1 FROM bay b WHERE b.farm_id=f.bad)"
        self.assertFalse(self.check(q, q.replace("f.bad", "rate")))

    def test_reconstructed_repair_has_no_exemption(self):
        q = "SELECT id FROM farm WHERE farm_id=id"
        cfg = load_dialect_config("postgres")
        errors = self.diagnostics(q)
        plan = ScopedPlan("")
        proposal = plan.rebuild(q, errors, self.schema, cfg)
        self.assertIsNotNone(proposal)
        self.assertIn("itself", str(self.check(q, proposal, closing=(plan, cfg))))

    def test_recovered_syntax_cannot_hide_an_outer_read(self):
        q = "SELECT f.`id` FROM farm f WHERE EXISTS (SELECT 1 FROM bay b WHERE b.id=f.farm_id)"
        config = load_dialect_config("postgres")
        plan = ScopedPlan("")
        errors = self.diagnostics(q)
        self.assertEqual(errors[0].error_type, "PARSE_ERROR")
        candidate = plan.rebuild(q, errors, self.schema, config)
        self.assertIsNotNone(candidate)
        self.assertIn("correlated", str(self.check(q, candidate, closing=(plan, config))))

    def test_sqlite_reject_before_execution_then_retry(self):
        for q, site, wrong, correct in (
            ("SELECT id FROM farm WHERE bad=id ORDER BY id", "bad", "farm.id", "rate"),
            (
                "SELECT f.id FROM farm f WHERE EXISTS (SELECT 1 FROM bay b WHERE b.farm_id=f.bad)",
                "f.bad",
                "b.id",
                "f.id",
            ),
        ):
            bad, good = (q.replace(site, value) for value in (wrong, correct))
            self.assertNotEqual(self.db.execute(bad), self.db.execute(good))
            with (
                patch.object(LLMClient, "fix_sql", side_effect=[bad, good]),
                patch.object(self.db, "execute", wraps=self.db.execute) as run,
            ):
                result = repair_query(
                    q, executor=self.db, schema=self.schema, dialect="sqlite", max_attempts=2
                )
                self.assertEqual(
                    (result.sql, result.status, result.attempts), (good, "repaired", 2)
                )
                self.assertEqual([x.args[0] for x in run.call_args_list], [q, good])
            with patch.object(LLMClient, "fix_sql", return_value=bad):
                limited = repair_query(
                    q, executor=self.db, schema=self.schema, dialect="sqlite", max_attempts=1
                )
                self.assertEqual(
                    (limited.sql, limited.status, limited.attempts), (q, "unresolved", 1)
                )
