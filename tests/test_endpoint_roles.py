import io
import sqlite3
import unittest
from contextlib import closing, redirect_stdout
from unittest.mock import Mock

from postsqlfix.analysis.mysql_endpoints import (
    Evidence,
    endpoint_sites,
    priority,
    profile_endpoints,
    rank,
)
from postsqlfix.analysis.mysql_lookup import RebindPlan, render_plan
from postsqlfix.api.validator_api import verified_output
from postsqlfix.core.cqs import FormalSchema
from postsqlfix.repair.frame import check_frame
from postsqlfix.repair.mysql_hints import binding_hints, retry_bindings, retry_prompt
from postsqlfix.repair.repair_context import RepairContext
from postsqlfix.repair.repair_orchestrator import RepairOrchestrator
from postsqlfix.validation.validator import HierarchicalValidator

RULE = dict(
    sources=["courses"], missing="dept_code", label="dept_name", candidate="dept", peers=["units"]
)
SQL = "SELECT c.id FROM courses c JOIN units u ON c.dept_code=u.dept_code"


class EndpointRoles(unittest.TestCase):
    def setUp(self):
        cs = {
            "courses": {"id", "dept", "dept_name", "dept_code_old"},
            "units": {"dept_code", "dept_name"},
        }
        self.sc = FormalSchema(set(cs), cs, {}, [], {(t, k): "text" for t in cs for k in cs[t]})
        self.sc.endpoint_roles = self.profile()
        self.v = HierarchicalValidator(self.sc, "mysql")

    def profile(self, extra=""):
        with closing(sqlite3.connect(":memory:")) as db:
            db.executescript(
                """
                CREATE TABLE courses(id TEXT, dept TEXT, dept_name TEXT, dept_code_old TEXT);
                CREATE TABLE units(dept_code TEXT, dept_name TEXT);
                INSERT INTO courses VALUES ('1','A','Math','Q'),('2','A','Math','Q');
                INSERT INTO units VALUES ('A','Math');
            """
                + extra
            )
            return profile_endpoints(self.sc, db.cursor(), [RULE])

    def errors(self, q):
        return self.v.validate_sql(q).errors

    def reject(self, q, text):
        return check_frame(
            q,
            text,
            "mysql",
            self.errors(q),
            allow_restructure=True,
            certified_lift=False,
            schema=self.sc,
        )

    def test_priority_and_prompt(self):
        es = self.errors(SQL)
        menu = retry_bindings(SQL, es, self.sc)
        self.assertEqual([p.column for p in menu], ["dept", "dept_code_old"])
        self.assertIn("2/2 base rows", retry_prompt(SQL, "?", menu, self.sc))
        hints = binding_hints(SQL, es, self.sc)
        self.assertIn("2/2 base rows", hints)
        self.assertNotIn("c.dept_name (", hints)
        self.assertFalse(self.reject(SQL, render_plan(SQL, menu[0])))
        self.assertEqual(
            [
                p.column
                for p in retry_bindings(SQL, es, self.sc, lambda q: q != render_plan(SQL, menu[0]))
            ],
            ["dept_code_old"],
        )

    def test_reversed_and_nested(self):
        for q in [
            SQL,
            SQL.replace("c.dept_code=u.dept_code", "u.dept_code=c.dept_code"),
            "WITH m AS (" + SQL + ") SELECT m.id FROM m",
            SQL.replace("c.id", "c.dept_code").replace(" JOIN ", " LEFT JOIN "),
        ]:
            self.assertTrue(self.reject(q, q.replace("c.dept_code", "c.dept_name")), q)
            self.assertFalse(self.reject(q, q.replace("c.dept_code", "c.dept")), q)

    def test_bad_evidence_withholds_but_does_not_veto(self):
        for update in [
            "DELETE FROM units;",
            "UPDATE units SET dept_name='Other';",
            "INSERT INTO units VALUES ('A','Math');",
            "UPDATE units SET dept_name=NULL;",
        ]:
            self.sc.endpoint_roles = self.profile(update)
            menu = retry_bindings(SQL, self.errors(SQL), self.sc)
            self.assertNotIn("dept", [p.column for p in menu])
            self.assertFalse(self.reject(SQL, SQL.replace("c.dept_code", "c.dept")))
            self.assertTrue(self.reject(SQL, SQL.replace("c.dept_code", "c.dept_name")))

    def test_partial_and_unknown(self):
        self.sc.endpoint_roles = self.profile("INSERT INTO courses VALUES('3',NULL,NULL,NULL);")
        menu = retry_bindings(SQL, self.errors(SQL), self.sc)
        self.assertEqual(priority(endpoint_sites(SQL, self.sc), menu[0]), 1)
        self.assertIn("2/3 base rows", retry_prompt(SQL, "?", menu, self.sc))
        self.sc.endpoint_roles = ()
        self.assertFalse(self.reject(SQL, SQL.replace("c.dept_code", "c.dept_name")))
        self.assertEqual(rank(True, False, True, None), 2)
        self.assertEqual(rank(False, True, True, Evidence(5, 5, 1, 0)), 2)

    def test_multiple_sites_and_non_on(self):
        q = SQL + " JOIN units v ON v.dept_code=c.dept_code"
        sites = endpoint_sites(q, self.sc)
        self.assertEqual(len(sites[0, "c.dept_code"]), 2)
        q = "SELECT c.dept_code FROM courses c WHERE c.id='2'"
        self.assertFalse(self.reject(q, q.replace("c.dept_code", "c.dept_name")))
        q = "WITH courses AS (SELECT dept_name FROM units) " + SQL
        self.assertFalse(endpoint_sites(q, self.sc))

    def test_only_the_changed_side_is_checked(self):
        q = SQL.replace("c.dept_code", "c.dept_name").replace("c.id", "c.missing")
        self.assertFalse(self.reject(q, q.replace("c.missing", "c.id")))
        self.assertFalse(
            self.reject(
                SQL.replace("u.dept_code", "u.dept_name"),
                SQL.replace("u.dept_code", "u.dept_name").replace("c.dept_code", "c.dept_name"),
            )
        )
        self.assertTrue(self.reject(SQL, SQL.replace("c.dept_code", "c.dept") + " WHERE c.id='1'"))

    def test_reject_bad_draft_then_retry_same_state(self):
        class Picker:
            structured_choices = True

            def fix_sql(self, **kwargs):
                return SQL.replace("c.dept_code", "c.dept_name")

            def choose_lookup(self, prompt, temperature, *, option_count):
                self.prompt = prompt
                return 1

        model = Picker()
        db = Mock()
        db.execute.return_value = ([(1,)], None)
        loop = RepairOrchestrator(db, "mysql", llm_client=model, max_candidates_per_state=5)
        ctx = RepairContext("Which courses?", SQL, "db", self.sc, execution_error="1054")
        with redirect_stdout(io.StringIO()):
            loop.repair(ctx)
        fixed = render_plan(SQL, RebindPlan(0, "c.dept_code", "c", "courses", "dept"))
        self.assertEqual(verified_output(SQL, "1054", ctx.current_sql, loop, db), (fixed, None))
        self.assertEqual([e["accepted"] for e in loop.audit["events"]], [False, True])
        self.assertIn("2/2 base rows", model.prompt)
        db.execute.assert_called_once_with(fixed)
