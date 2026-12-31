import unittest
from contextlib import redirect_stdout
from io import StringIO
from unittest.mock import Mock

from postsqlfix.core.cqs import FormalSchema
from postsqlfix.repair.repair_context import RepairContext
from postsqlfix.repair.repair_orchestrator import RepairOrchestrator
from postsqlfix.repair.sqlite_hints import join_instruction, reference_instruction
from postsqlfix.validation.validator import HierarchicalValidator


class SQLiteJoinPromptTests(unittest.TestCase):
    def setUp(self):
        cols = {
            "tests": {"ticket", "patient_id"},
            "people": {"id", "name"},
            "labs": {"id", "wbc", "rnp"},
        }
        edges = [(("tests", "patient_id"), ("people", "id")), (("labs", "id"), ("people", "id"))]
        self.schema = FormalSchema(
            set(cols), cols, {"people": {"id"}}, edges, {}, single_column_fks=frozenset(edges)
        )
        self.validator = HierarchicalValidator(self.schema, "sqlite")

    def hint(self, q):
        return join_instruction(q, self.validator.validate_sql(q).errors, self.schema)

    def test_real_client_receives_current_query_after_endpoint_fix(self):
        q = "SELECT p.name FROM tests t JOIN people p ON t.person=p.id WHERE t.wbc<4 AND t.rnp=1"
        client, db = Mock(), Mock()
        client.fix_sql.return_value = "give up"
        db.execute.return_value = (None, "Error executing SQL: no such column: t.wbc")
        ctx = RepairContext(
            "Which names?",
            q,
            "example",
            self.schema,
            dialect="sqlite",
            execution_error="Error executing SQL: no such column: t.person",
        )
        loop = RepairOrchestrator(db, "sqlite", llm_client=client, k_max=5)
        with redirect_stdout(StringIO()):
            loop.repair(ctx)
        prompt = client.fix_sql.call_args.kwargs["errors"]
        self.assertEqual(loop.audit["events"][0]["proposal"], "fk_endpoint")
        self.assertIn('t."patient_id"=p.id', prompt)
        self.assertIn("t.patient_id is already in place", prompt)
        self.assertNotIn("t.person", prompt)
        self.assertIn('JOIN "labs" ON "p"."id" = "labs"."id"', prompt)
        self.assertIn('In WHERE replace t.wbc with "labs"."wbc"', prompt)
        self.assertIn("In WHERE replace t.rnp", prompt)
        self.assertNotIn("Do NOT change query structure", prompt)

    def test_bare_column_keeps_path_and_does_not_label_anchor_as_missing(self):
        error = self.validator.validate_sql("SELECT name FROM tests").errors[0]
        self.assertEqual(error.target, "tests")
        text = reference_instruction(error)
        self.assertIn("Column 'name'", text)
        self.assertIn("JOIN `people`", text)
        self.assertNotIn("Unresolved references: tests", text)

    def test_visible_alias_not_physical_table(self):
        q = "SELECT COUNT(t.name) FROM tests AS t WHERE t.name='test'"
        text = self.hint(q)
        self.assertIn('ON "t"."patient_id" = "people"."id"', text)
        self.assertIn("In SELECT replace t.name", text)
        self.assertIn("In WHERE replace t.name", text)
        self.assertIn("""Use "people"."name" = 'test'""", text)
        self.assertNotIn("in the JOIN ON condition", text)

    def test_absent_table_reuses_original_names(self):
        text = self.hint("SELECT people.name FROM tests t WHERE people.id>0")
        self.assertIn("Keep people.name in SELECT", text)
        self.assertIn("Keep people.id in WHERE", text)

    def test_abstain_on_capture_ambiguous_roles_or_incomplete_metadata(self):
        for sql in (
            "SELECT *,t.name FROM tests t",
            "SELECT x.name FROM tests x JOIN tests y ON x.ticket=y.ticket",
            "SELECT t.name FROM tests t WHERE id=1",
            "SELECT t.name FROM tests t WHERE EXISTS (SELECT 1 FROM tests t)",
            "SELECT p.name FROM tests t JOIN people p ON t.name=p.id",
        ):
            self.assertFalse(self.hint(sql), sql)
        self.schema.single_column_fks = None
        self.assertFalse(self.hint("SELECT t.name FROM tests t"))
