import io
import sqlite3
import unittest
from contextlib import closing, redirect_stdout
from unittest.mock import Mock

from postsqlfix.analysis.mysql_fields import direct, field_options, profile_fields, prompt, valid
from postsqlfix.core.cqs import FormalSchema
from postsqlfix.diagnostics.dialect.loader import load_dialect_config
from postsqlfix.repair.frame import check_frame
from postsqlfix.repair.repair_context import RepairContext
from postsqlfix.repair.repair_orchestrator import RepairOrchestrator
from postsqlfix.validation.validator import HierarchicalValidator


class Client:
    structured_choices = direct_roles = True

    def __init__(self, letter=1):
        self.letter = letter
        self.prompts = []

    def fix_sql(self, **kw):
        self.prompts.append("draft")
        return "give up"

    def choose_lookup(self, prompt, temperature, *, option_count):
        self.prompts.append(prompt)
        return self.letter


class Fields(unittest.TestCase):
    q = "SELECT s.academic_year FROM offerings s WHERE s.term_code>0"
    join = (
        "SELECT a.academic_year FROM terms a JOIN offerings s "
        "ON a.academic_year=s.academic_year WHERE s.term_code>0"
    )
    rules = [
        dict(
            sources=["offerings"],
            target="terms",
            field="academic_year",
            keys=[["term_code", "term_code"]],
            role="term year",
            canonical=True,
        )
    ]

    def setUp(self):
        cols = {"offerings": {"term_code", "k"}, "terms": {"term_code", "academic_year", "k"}}
        self.sc = FormalSchema(
            set(cols), cols, {}, [], {(t, c): "int" for t in cols for c in cols[t]}
        )
        self.cfg = load_dialect_config("mysql", profile="beaver")
        self.val = HierarchicalValidator(self.sc, "mysql", dialect_config=self.cfg)
        self.sc.field_lookups = self.profile()

    def profile(self, extra="", rules=None):
        with closing(sqlite3.connect(":memory:")) as db:
            db.executescript(
                """
                CREATE TABLE offerings(term_code INT,k INT);
                CREATE TABLE terms(term_code INT,academic_year INT,k INT);
                INSERT INTO offerings VALUES (1,5),(1,5),(2,8);
                INSERT INTO terms VALUES (1,2020,5),(2,2020,8);
            """
                + extra
            )
            return profile_fields(self.sc, db.cursor(), rules or self.rules)

    def options(self, q):
        return field_options(q, self.val.validate_sql(q).errors, self.sc)

    def test_no_fanout_and_nonempty_values(self):
        for change in [
            "INSERT INTO terms VALUES (1,2020,5);",
            "UPDATE terms SET academic_year=NULL;",
            "DELETE FROM terms;",
        ]:
            self.assertFalse(self.profile(change))
        self.assertFalse(valid(True, 1, 1, 1, 0))
        self.assertFalse(valid(1, 1, 1, 2, 0))
        self.assertFalse(valid(1, 1, 1, 1, 1))
        self.assertFalse(
            self.profile("UPDATE terms SET k=0;", [dict(self.rules[0], corroborate=["k", "k"])])
        )
        self.sc.field_lookups = self.profile(
            "UPDATE terms SET academic_year=NULL WHERE term_code=2;"
        )
        plans = self.options(self.q)
        self.assertEqual(plans[0].receipt.populated, 2)
        self.assertIsNone(direct(plans))
        self.assertIn("2/3", prompt(self.q, "year", plans))

    def test_exact_frame(self):
        for q in (self.q, self.join):
            (p,) = self.options(q)
            self.assertEqual(p.on, q == self.join)
            self.assertEqual(direct([p]) is None, p.on)
            self.assertIsNone(direct([p, p]))

            def reasons(s):
                return check_frame(
                    q,
                    s,
                    "mysql",
                    self.val.validate_sql(q).errors,
                    allow_restructure=True,
                    certified_lift=False,
                    schema=self.sc,
                )

            self.assertFalse(reasons(p.sql))
            self.assertTrue(reasons(p.sql.replace(">0", ">9")))
            self.assertTrue(reasons(p.sql.replace("`term_code`", "`k`")))
            self.assertFalse(self.val.validate_sql(p.sql).errors)

    def test_scope_and_shadow(self):
        for q in [
            "SELECT s.academic_year,s.* FROM offerings s",
            "SELECT s.other FROM offerings s",
            "WITH terms AS (SELECT 1 AS academic_year) " + self.q,
            "SELECT s.academic_year FROM offerings s WHERE EXISTS (SELECT terms.k)",
            self.join.replace("a.academic_year=s.", "a.k=s."),
        ]:
            self.assertFalse(self.options(q), q)
        shadow = self.q + " AND EXISTS (SELECT terms.k FROM terms)"
        (p,) = self.options(shadow)
        self.assertIn("EXISTS (SELECT terms.k FROM terms)", p.sql)

    def test_gate_and_budget(self):
        for q, letter, cap, success in [
            (self.q, 0, 1, True),
            (self.join, 1, 2, True),
            (self.join, 0, 2, False),
            (self.join, 1, 1, False),
        ]:
            picker = Client(letter)
            db = Mock()
            db.execute.return_value = ([(2020,)], None)
            loop = RepairOrchestrator(
                db,
                "mysql",
                llm_client=picker,
                dialect_config=self.cfg,
                max_candidates_per_state=5,
                k_max=cap,
            )
            ctx = RepairContext("year of offering", q, "db", self.sc, execution_error="1054")
            with redirect_stdout(io.StringIO()):
                loop.repair(ctx)
            self.assertLessEqual(loop.audit["attempts"], cap)
            self.assertEqual(ctx.current_sql != q, success, loop.audit)
            if q == self.q:
                self.assertFalse(picker.prompts)
            if success:
                self.assertTrue(db.execute.called)
                self.assertEqual(loop.audit["events"][-1]["proposal"], "field_lookup")

    def test_reject_failed_receipt_and_skip_executable(self):
        for err in [None, "1054"]:
            db = Mock()
            db.execute.return_value = (None, "1055") if err else ([(7,)], None)
            picker = Client()
            loop = RepairOrchestrator(
                db, "mysql", llm_client=picker, dialect_config=self.cfg, k_max=1
            )
            ctx = RepairContext("year", self.q, "db", self.sc, execution_error=err)
            with redirect_stdout(io.StringIO()):
                loop.repair(ctx)
            self.assertEqual(ctx.current_sql, self.q)
            self.assertFalse(picker.prompts)
            self.assertEqual(loop.audit["accepted"], 0)
