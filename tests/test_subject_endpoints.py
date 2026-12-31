import io
import sqlite3
import unittest
from contextlib import closing, redirect_stdout
from unittest.mock import Mock

from postsqlfix.analysis.mysql_endpoints import endpoint_sites, priority, profile_endpoints
from postsqlfix.analysis.mysql_lookup import render_plan
from postsqlfix.api.validator_api import verified_output
from postsqlfix.core.cqs import FormalSchema
from postsqlfix.repair.frame import check_frame
from postsqlfix.repair.mysql_hints import binding_hints, retry_bindings, retry_prompt
from postsqlfix.repair.repair_context import RepairContext
from postsqlfix.repair.repair_orchestrator import RepairOrchestrator
from postsqlfix.validation.validator import HierarchicalValidator

RULE = dict(
    sources=["course_data"],
    missing="course_number",
    peers=["codes"],
    candidate="course",
    exclude=["course_title", "course_option"],
    witness=["dept", "department"],
)
QUERY = "SELECT d.id FROM course_data d JOIN codes c ON d.course_number=c.course_number"


class SubjectEndpointTests(unittest.TestCase):
    def setUp(self):
        cols = {
            "course_data": {
                "id",
                "course",
                "course_option",
                "course_title",
                "course_number_old",
                "dept",
            },
            "codes": {"course_number", "department"},
            "other": {"course_number"},
        }
        self.sc = FormalSchema(
            set(cols), cols, {}, [], {(t, k): "text" for t in cols for k in cols[t]}
        )
        self.sc.endpoint_roles = self.profile()
        self.v = HierarchicalValidator(self.sc, "mysql")

    def profile(self, extra="", rule=RULE):
        with closing(sqlite3.connect(":memory:")) as db:
            db.executescript(
                """
                CREATE TABLE course_data(course TEXT,dept TEXT,course_option TEXT);
                CREATE TABLE codes(course_number TEXT,department TEXT);
                INSERT INTO course_data VALUES ('a','A','a'),('b','B','a'),('c','C','a'),('x','X','a');
                INSERT INTO codes VALUES ('a','A'),('b','B'),('c','Z');
            """
                + extra
            )
            return profile_endpoints(self.sc, db.cursor(), [rule])

    def menu(self, q=QUERY):
        return retry_bindings(q, self.v.validate_sql(q).errors, self.sc)

    def reject(self, q, name):
        return check_frame(
            q,
            q.replace("d.course_number", "d." + name),
            "mysql",
            self.v.validate_sql(q).errors,
            allow_restructure=True,
            certified_lift=False,
            schema=self.sc,
        )

    def test_evidence_before_spelling(self):
        plans = self.menu()
        self.assertEqual([p.column for p in plans], ["course", "course_number_old"])
        for text in (
            retry_prompt(QUERY, "question", plans, self.sc),
            binding_hints(QUERY, self.v.validate_sql(QUERY).errors, self.sc),
        ):
            self.assertIn("3/4 base rows", text)
            self.assertIn("2/3 agree", text)
        self.assertFalse(self.reject(QUERY, "course"))
        for col in ("course_title", "course_option"):
            self.assertTrue(self.reject(QUERY, col))

    def test_unknown_zero_fanout_tie_and_no_witness_are_neutral(self):
        for extra in (
            "DELETE FROM codes;",
            "DELETE FROM codes WHERE course_number='a';",
            "INSERT INTO codes VALUES ('a','A');",
            "UPDATE codes SET department=NULL;",
        ):
            self.sc.endpoint_roles = self.profile(extra)
            p = next(p for p in self.menu() if p.column == "course")
            self.assertEqual(priority(endpoint_sites(QUERY, self.sc), p), 2)
            self.assertFalse(self.reject(QUERY, "course"))
        self.sc.endpoint_roles = self.profile(
            rule={k: v for k, v in RULE.items() if k != "witness"}
        )
        self.assertEqual(self.menu()[0].column, "course_number_old")
        self.sc.types["course_data", "course"] = "int"
        self.sc.endpoint_roles = self.profile()
        self.assertTrue(self.reject(QUERY, "course_title"))
        self.assertNotIn("base rows", retry_prompt(QUERY, "?", self.menu(), self.sc))

    def test_only_declared_pair_and_changed_field(self):
        for q in (
            QUERY.replace("codes c", "other c"),
            "WITH codes AS (SELECT course_number FROM other) " + QUERY,
            "SELECT d.course_number FROM course_data d",
        ):
            self.assertFalse(self.reject(q, "course_title"), q)
        existing = QUERY.replace("d.course_number", "d.course_title")
        # A visible exact owner restricts this projection to a qualifier edit.
        self.assertTrue(self.reject(existing.replace("d.id", "d.course_number"), "course_title"))
        unrelated = existing.replace("d.id", "d.unknown")
        self.assertFalse(
            check_frame(
                unrelated,
                existing,
                "mysql",
                self.v.validate_sql(unrelated).errors,
                allow_restructure=True,
                certified_lift=False,
                schema=self.sc,
            )
        )
        for q in (
            QUERY.replace("d.course_number=c.course_number", "c.course_number=d.course_number"),
            "WITH x AS (" + QUERY + ") SELECT id FROM x",
        ):
            self.assertTrue(self.reject(q, "course_title"))

    def test_title_is_not_a_subject_id(self):
        cols = {"s": {"subject_title", "subject_id"}, "r": {"subject_code"}}
        sc = FormalSchema(set(cols), cols, {}, [], {})
        rule = dict(
            sources=["s"],
            missing="subject_code",
            peers=["r"],
            candidate="subject_id",
            exclude=["subject_title"],
        )
        sc.endpoint_roles = profile_endpoints(sc, None, [rule])
        q = "SELECT s.subject_title FROM s JOIN r ON r.subject_code=s.subject_code"
        err = HierarchicalValidator(sc, "mysql").validate_sql(q).errors
        menu = retry_bindings(q, err, sc)
        self.assertEqual([p.column for p in menu], ["subject_id"])
        self.assertTrue(
            check_frame(
                q,
                q.replace("s.subject_code", "s.subject_title"),
                "mysql",
                err,
                allow_restructure=True,
                certified_lift=False,
                schema=sc,
            )
        )

    def test_caution_is_not_authority(self):
        self.sc.endpoint_roles = self.profile(
            rule=dict(RULE, exclude=[], caution=["course_option"])
        )
        self.assertFalse(self.reject(QUERY, "course_option"))
        self.assertIn("Different key role", retry_prompt(QUERY, "?", self.menu(), self.sc))
        with self.assertRaises(ValueError):
            self.profile(rule=dict(RULE, exclude=["course"]))

    def test_repair_loop(self):
        class Picker:
            structured_choices = True

            def fix_sql(self, **kwargs):
                return QUERY.replace("d.course_number", "d.course_title")

            def choose_lookup(self, prompt, temperature, *, option_count):
                return 1

        db = Mock()
        db.execute.return_value = ([(1,)], None)
        loop = RepairOrchestrator(db, "mysql", llm_client=Picker(), max_candidates_per_state=5)
        ctx = RepairContext("course", QUERY, "db", self.sc, execution_error="1054")
        with redirect_stdout(io.StringIO()):
            loop.repair(ctx)
        fixed = render_plan(QUERY, self.menu()[0])
        self.assertEqual(verified_output(QUERY, "1054", ctx.current_sql, loop, db), (fixed, None))
        self.assertEqual([e["accepted"] for e in loop.audit["events"]], [False, True])
        db.execute.assert_called_once_with(fixed)
