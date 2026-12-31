import io
import sqlite3
import unittest
from contextlib import closing, redirect_stdout
from unittest.mock import Mock

from postsqlfix.analysis.mysql_composite import eligible, paired_options, profile_pairs
from postsqlfix.analysis.mysql_lookup import lookup_prompt, render_plan
from postsqlfix.api.validator_api import verified_output
from postsqlfix.core.cqs import FormalSchema
from postsqlfix.diagnostics.dialect.loader import load_dialect_config
from postsqlfix.repair.frame import check_frame
from postsqlfix.repair.repair_context import RepairContext
from postsqlfix.repair.repair_orchestrator import RepairOrchestrator
from postsqlfix.validation.validator import HierarchicalValidator


class Picker:
    structured_choices = True

    def __init__(self, choice):
        self.choice = choice
        self.prompts = []

    def fix_sql(self, **kwargs):
        return "give up"

    def choose_lookup(self, prompt, temperature, *, option_count):
        self.prompts.append(prompt)
        return self.choice


class PairTests(unittest.TestCase):
    q = "SELECT x.grade FROM t x WHERE x.id > 0"
    rules = [
        dict(
            sources=["t"],
            target="u",
            keys=[["id", "sid"], ["term", "sem"]],
            corroborate=["dept", "dept"],
        )
    ]

    def setUp(self):
        cols = {"t": {"id", "term", "dept"}, "u": {"sid", "sem", "grade", "dept", "score"}}
        self.sc = FormalSchema(
            set(cols), cols, {}, [], {(t, k): "int" for t in cols for k in cols[t]}
        )
        self.cfg = load_dialect_config("mysql", profile="beaver")
        self.v = HierarchicalValidator(self.sc, "mysql", dialect_config=self.cfg)
        self.sc.composite_lookups = self.profile()

    def profile(self, extra=""):
        with closing(sqlite3.connect(":memory:")) as db:
            db.executescript(
                """
                CREATE TABLE t(id INT, term INT, dept INT);
                CREATE TABLE u(sid INT, sem INT, grade INT, dept INT, score INT);
                INSERT INTO t VALUES(1,2,3),(1,2,3),(2,NULL,3),(3,4,5);
                INSERT INTO u VALUES(1,2,90,3,4),(1,1,91,3,2),(2,NULL,0,3,6);
            """
                + extra
            )
            return profile_pairs(self.sc, db.cursor(), self.rules)

    def menu(self, q):
        return paired_options(q, self.v.validate_sql(q).errors, self.sc)

    def test_profile_is_directed_and_null_aware(self):
        (edge,) = self.sc.composite_lookups
        self.assertEqual((edge.rows, edge.matched), (4, 2))
        self.assertFalse(self.sc.lookup_edges or self.sc.foreign_keys)
        for update in (
            "INSERT INTO u VALUES(1,2,90,3,4);",
            "DELETE FROM u;",
            "UPDATE u SET dept=4;",
            "UPDATE u SET dept=NULL;",
        ):
            self.assertFalse(self.profile(update))
        self.sc.types["u", "sem"] = "text"
        self.assertFalse(self.profile())
        for counts in [(1, 2, 1, 0), (3, 3, 0, 0), (1, 1, 2, 0), (1, 1, 1, 1), (1, 1, True, 0)]:
            self.assertFalse(eligible(*counts))

    def test_permissions(self):
        (p,) = self.menu(self.q)
        text = render_plan(self.q, p)
        errors = self.v.validate_sql(self.q).errors

        def reject(sql):
            return check_frame(
                self.q,
                sql,
                "mysql",
                errors,
                allow_restructure=True,
                certified_lift=False,
                schema=self.sc,
            )

        self.assertFalse(reject(text))
        self.assertIn("Both keys", lookup_prompt([p], self.q, "Q"))
        for sql in (
            text.replace(" AND ", " OR "),
            text.replace("LEFT JOIN", "JOIN"),
            text.replace(" > 0", " > 1"),
            text.replace("`sem`", "`sid`"),
            text.split(" AND ")[0] + " WHERE x.id > 0",
        ):
            self.assertTrue(reject(sql), sql)
        self.sc.composite_lookups = ()
        self.assertTrue(reject(text))

    def test_no_endpoint_or_capture(self):
        for q in (
            "SELECT * FROM t x WHERE x.grade=1",
            "SELECT grade FROM t x",
            "SELECT x.id FROM t x JOIN u y ON x.grade=y.sid",
            "SELECT x.grade FROM t x JOIN t y ON x.id=y.id AND x.grade=y.term",
            "WITH u AS (SELECT id FROM t) SELECT x.grade FROM t x",
            "SELECT x.grade FROM t x WHERE EXISTS(SELECT u.score FROM t y)",
        ):
            self.assertFalse(self.menu(q), q)

    def test_batched_same_role(self):
        q = "SELECT x.grade,x.score FROM t x"
        p = self.menu(q)[0]
        self.assertEqual(len(p.extra), 1)
        self.assertEqual(render_plan(q, p).count("LEFT JOIN"), 1)

    def test_retry_is_optional_and_charged(self):
        for choice, k, success in [(1, 2, True), (0, 2, False), (1, 1, False)]:
            picker = Picker(choice)
            db = Mock()
            db.execute.return_value = ([(90,)], None)
            loop = RepairOrchestrator(
                db, "mysql", llm_client=picker, dialect_config=self.cfg, k_max=k
            )
            ctx = RepairContext("grades by term", self.q, "db", self.sc, execution_error="1054")
            with redirect_stdout(io.StringIO()):
                loop.repair(ctx)
            final, _ = verified_output(self.q, "1054", ctx.current_sql, loop, db)
            self.assertEqual(final != self.q, success, loop.audit)
            self.assertLessEqual(loop.audit["attempts"], k)
            if success:
                self.assertIn("Both keys", picker.prompts[0])
                self.assertEqual(loop.audit["events"][-1]["proposal"], "paired_lookup")
                self.assertEqual(loop.audit["attempts"], 2)
                db.execute.assert_called_once_with(final)

    def test_preserve_early_retries(self):
        for drafts, expected in (([self.q] * 4, 5), ([self.q, "give up"], 3)):
            picker = Picker(1)
            picker.fix_sql = Mock(side_effect=drafts)
            db = Mock()
            db.execute.return_value = ([(90,)], None)
            loop = RepairOrchestrator(
                db, "mysql", llm_client=picker, dialect_config=self.cfg, max_candidates_per_state=5
            )
            ctx = RepairContext("grades by term", self.q, "db", self.sc, execution_error="1054")
            with redirect_stdout(io.StringIO()):
                loop.repair(ctx)
            self.assertEqual(loop.audit["attempts"], expected, loop.audit)
            self.assertEqual(picker.fix_sql.call_count, len(drafts))
            self.assertEqual(loop.audit["events"][-1]["proposal"], "paired_lookup")
            self.assertTrue(loop.audit["events"][-1]["accepted"])
