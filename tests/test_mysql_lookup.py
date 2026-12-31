import io
import sqlite3
import unittest
from contextlib import redirect_stdout
from unittest.mock import Mock

from postsqlfix.analysis.mysql_lookup import lookup_plans, profile_lookups, render_plan
from postsqlfix.core.cqs import FormalSchema
from postsqlfix.repair.frame import check_frame
from postsqlfix.repair.repair_context import RepairContext
from postsqlfix.repair.repair_orchestrator import RepairOrchestrator
from postsqlfix.validation.validator import HierarchicalValidator


class Chooser:
    def __init__(self, *answers):
        self.answers = iter(answers)
        self.prompts = []

    def choose_lookup(self, prompt, temperature):
        self.prompts.append(prompt)
        return next(self.answers)


class LookupTest(unittest.TestCase):
    def setUp(self):
        self.db = sqlite3.connect(":memory:")
        self.addCleanup(self.db.close)
        self.db.executescript("""
          CREATE TABLE floors(building_key INT, floor INT, id INT);
          CREATE TABLE buildings(building_key INT, name TEXT, id INT);
          INSERT INTO floors VALUES(1,3,1),(1,2,2),(2,4,3),(3,6,4);
          INSERT INTO buildings VALUES(1,'a',1),(2,'b',2);
        """)
        cols = {
            "floors": {"building_key", "floor", "id"},
            "buildings": {"building_key", "name", "id"},
        }
        self.s = FormalSchema(
            set(cols), cols, {}, [], {(t, c): "int" for t in cols for c in cols[t]}
        )
        self.s.lookup_edges = profile_lookups(
            self.s, self.db.cursor(), key_suffixes=("_key",), allow_table_prefix=True
        )
        self.v = HierarchicalValidator(self.s, "mysql")
        self.sql = (
            "SELECT f.name, f.floor FROM floors f WHERE f.floor>1 ORDER BY f.floor DESC LIMIT 4"
        )

    def plans(self, sql):
        return lookup_plans(self.v.validate_sql(sql).errors)

    def test_evidence_and_null_extension(self):
        (plan,) = self.plans(self.sql)
        self.assertEqual((plan.edge.matched, plan.edge.rows), (3, 4))
        self.assertEqual(
            self.db.execute(render_plan(self.sql, plan)).fetchall(),
            [(None, 6), ("b", 4), ("a", 3), ("a", 2)],
        )
        self.assertFalse(self.s.foreign_keys)
        self.s.types["buildings", "building_key"] = "text"
        self.assertFalse(
            profile_lookups(
                self.s, self.db.cursor(), key_suffixes=("_key",), allow_table_prefix=True
            )
        )
        self.s.types["buildings", "building_key"] = "int"
        self.db.execute("UPDATE buildings SET building_key=building_key+100")
        self.assertFalse(
            profile_lookups(
                self.s, self.db.cursor(), key_suffixes=("_key",), allow_table_prefix=True
            )
        )
        self.db.execute("INSERT INTO buildings VALUES(101,'dup',3)")
        self.assertFalse(
            profile_lookups(
                self.s, self.db.cursor(), key_suffixes=("_key",), allow_table_prefix=True
            )
        )

    def test_frame_rejects_unplanned_changes(self):
        es = self.v.validate_sql(self.sql).errors
        good = render_plan(self.sql, self.plans(self.sql)[0])
        for candidate in [
            good,
            good.replace("LEFT JOIN", "INNER JOIN"),
            good.replace("LIMIT 4", "LIMIT 1"),
            good.replace("> 1", "> 0"),
            good.replace("`f`.`building_key`", "f.id"),
            good.replace("WHERE", "JOIN floors g ON g.id=f.id WHERE"),
            good.replace("`buildings`.`name`", "f.floor"),
        ]:
            reasons = check_frame(
                self.sql, candidate, "mysql", es, allow_restructure=True, certified_lift=False
            )
            self.assertEqual(bool(reasons), candidate != good, candidate)

    def test_dotted_identifiers_do_not_share_write_permissions(self):
        self.s.columns["floors"].add("f.name")
        self.s.columns["buildings"].add("foo.name")
        self.db.executescript("""
          ALTER TABLE floors ADD COLUMN `f.name` TEXT DEFAULT 'original';
          ALTER TABLE buildings ADD COLUMN `foo.name` TEXT DEFAULT 'dotted';
        """)
        sql = "SELECT f.name, `f.name` FROM floors f WHERE f.id=1"
        (plan,) = self.plans(sql)
        fixed = render_plan(sql, plan)
        self.assertEqual(self.db.execute(fixed).fetchall(), [("a", "original")])
        for candidate in (fixed, fixed.replace("`f.name`", "`buildings`.`name`")):
            self.assertEqual(
                bool(
                    check_frame(
                        sql,
                        candidate,
                        "mysql",
                        self.v.validate_sql(sql).errors,
                        allow_restructure=True,
                        certified_lift=False,
                    )
                ),
                candidate != fixed,
            )
        sql = "SELECT `f.x`.`foo.name` FROM floors `f.x` WHERE `f.x`.id=1"
        (plan,) = self.plans(sql)
        self.assertEqual(plan.column, "foo.name")
        self.assertEqual(self.db.execute(render_plan(sql, plan)).fetchall(), [("dotted",)])

    def test_table_namespace_and_existing_source(self):
        self.db.execute("ALTER TABLE buildings RENAME TO dw_building")
        self.db.execute("ALTER TABLE dw_building RENAME COLUMN building_key TO dw_building_key")
        self.s.tables.remove("buildings")
        self.s.tables.add("dw_building")
        del self.s.columns["buildings"]
        self.s.columns["dw_building"] = {"dw_building_key", "name", "id"}
        self.s.types["dw_building", "dw_building_key"] = "int"
        self.s.lookup_edges = profile_lookups(
            self.s, self.db.cursor(), key_suffixes=("_key",), allow_table_prefix=True
        )
        (plan,) = self.plans(self.sql)
        self.assertEqual(plan.edge.target_key, "dw_building_key")
        sql = (
            "SELECT f.name FROM floors f LEFT JOIN dw_building d "
            "ON f.building_key=d.dw_building_key"
        )
        (local,) = self.plans(sql)
        fixed = render_plan(sql, local)
        self.assertIn("`d`.`name`", fixed)
        self.assertEqual(fixed.count("JOIN"), 1)
        self.assertFalse(self.v.validate_sql(fixed).errors)
        self.assertFalse(
            check_frame(
                sql,
                fixed,
                "mysql",
                self.v.validate_sql(sql).errors,
                allow_restructure=False,
                certified_lift=False,
            )
        )

    def test_plan_stays_in_cte(self):
        sql = "WITH q AS (" + self.sql + ") SELECT q.name FROM q"
        (plan,) = self.plans(sql)
        fixed = render_plan(sql, plan)
        self.assertFalse(self.v.validate_sql(fixed).errors)
        self.assertIn("LEFT JOIN", fixed.split(") SELECT q.name")[0])
        self.assertFalse(self.plans("SELECT *, f.name FROM floors f"))
        self.assertFalse(self.plans("SELECT 1 FROM floors f JOIN floors g ON f.name=g.id"))

    def test_join_does_not_make_original_key_ambiguous(self):
        sql = "SELECT building_key, name FROM floors f ORDER BY building_key"
        (plan,) = self.plans(sql)
        fixed = render_plan(sql, plan)
        self.assertFalse(self.v.validate_sql(fixed).errors)
        self.assertIn("`f`.building_key", fixed)
        self.assertEqual(self.db.execute(fixed).fetchall()[-1], (3, None))

    def test_lookup_preserves_mysql_function_spelling_and_comments(self):
        sql = (
            "SELECT f.name, VAR_POP(f.floor), 'f.name' FROM floors f /* keep */ "
            "GROUP BY f.name ORDER BY f.name;"
        )
        (plan,) = self.plans(sql)
        fixed = render_plan(sql, plan)
        self.assertIn("VAR_POP(f.floor), 'f.name'", fixed)
        self.assertIn("/* keep */", fixed)
        self.assertEqual(fixed.count("`buildings`.`name`"), 3)
        self.assertFalse(
            check_frame(
                sql,
                fixed,
                "mysql",
                self.v.validate_sql(sql).errors,
                allow_restructure=True,
                certified_lift=False,
            )
        )

    def test_do_not_collapse_a_join_predicate(self):
        sql = "SELECT f.floor FROM floors f JOIN buildings b ON f.name=b.name"
        self.assertFalse(self.plans(sql))
        rejected = check_frame(
            sql,
            sql.replace("f.name", "b.name"),
            "mysql",
            self.v.validate_sql(sql).errors,
            allow_restructure=True,
            certified_lift=False,
        )
        self.assertIn("itself", str(rejected))

    def test_same_source_group_has_one_join_and_stays_in_one_block(self):
        self.db.execute("ALTER TABLE buildings ADD COLUMN city TEXT")
        self.s.columns["buildings"].add("city")
        for source in (
            "floors f",
            "floors f LEFT JOIN buildings b ON f.building_key=b.building_key",
        ):
            sql = (
                f"SELECT f.name, f.city, 'f.city' FROM {source} WHERE f.floor > 0 "
                "AND EXISTS (SELECT f.city FROM buildings f)"
            )
            plan = self.plans(sql)[0]
            self.assertEqual(len(plan.extra), 1)
            fixed = render_plan(sql, plan)
            self.assertIn("EXISTS (SELECT f.city FROM buildings f)", fixed)
            self.assertIn("'f.city'", fixed)
            self.assertEqual(fixed.count("LEFT JOIN"), 1)
            self.assertFalse(self.v.validate_sql(fixed).errors)
            for proposed in (fixed, fixed.replace("f.floor > 0", "f.floor > 1")):
                rejected = check_frame(
                    sql,
                    proposed,
                    "mysql",
                    self.v.validate_sql(sql).errors,
                    allow_restructure=True,
                    certified_lift=False,
                )
                self.assertEqual(bool(rejected), proposed != fixed)

    def test_unparsed_input_cannot_be_replaced_by_arbitrary_executable_sql(self):
        sql = "SELECT (f.floor FROM floors f WHERE f.id > 1"
        errors = self.v.validate_sql(sql).errors
        for proposed in ("SELECT 1", "SELECT f.floor FROM floors f WHERE f.id > 1"):
            reasons = check_frame(
                sql, proposed, "mysql", errors, allow_restructure=True, certified_lift=False
            )
            self.assertEqual(bool(reasons), proposed == "SELECT 1")

    def test_invalid_choice_and_retry_do_not_commit_a_rejected_plan(self):
        self.db.executescript("""
          CREATE TABLE other(building_key INT, name TEXT);
          INSERT INTO other VALUES(1,'c'),(2,'d');
        """)
        self.s.tables.add("other")
        self.s.columns["other"] = {"building_key", "name"}
        self.s.types["other", "building_key"] = "int"
        self.s.lookup_edges = profile_lookups(
            self.s, self.db.cursor(), key_suffixes=("_key",), allow_table_prefix=True
        )
        self.assertEqual(len(self.plans(self.sql)), 2)
        db = Mock()
        db.execute.side_effect = [(None, "timeout"), ([(1,)], None)]
        choice = Chooser(1, 1)
        ctx = RepairContext("List names", self.sql, "dw", self.s, execution_error="1054")
        loop = RepairOrchestrator(db, "mysql", llm_client=choice)
        with redirect_stdout(io.StringIO()):
            loop.repair(ctx)
        self.assertEqual(len(choice.prompts), 2)
        self.assertIn("B. Block", choice.prompts[0])
        self.assertIn("timeout", choice.prompts[1])
        self.assertIn("joined buildings", choice.prompts[1])
        self.assertNotIn("LEFT JOIN `buildings`", choice.prompts[1])
        self.assertIn("LEFT JOIN `other`", ctx.current_sql)
        self.assertEqual(len(loop.monitor.steps), 2)

    def test_option_choice_and_abstention(self):
        for answer in (0, 1, 2):
            db = Mock()
            db.execute.return_value = ([(1,)], None)
            choice = Chooser(answer)
            loop = RepairOrchestrator(db, "mysql", llm_client=choice)
            ctx = RepairContext("List names", self.sql, "dw", self.s, execution_error="1054")
            with redirect_stdout(io.StringIO()):
                loop.repair(ctx)
            self.assertIn(self.plans(self.sql)[0].join_sql, choice.prompts[0])
            self.assertIn("3/4", choice.prompts[0])
            self.assertIn("INVALID", choice.prompts[0])
            self.assertIn("NONE", choice.prompts[0])
            self.assertEqual(ctx.current_sql != self.sql, answer == 1)
            self.assertEqual(len(loop.monitor.resolved), int(answer == 1))
            self.assertEqual(db.execute.call_count, int(answer == 1))
