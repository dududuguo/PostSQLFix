from unittest import TestCase

from postsqlfix.analysis.mysql_lookup import RebindPlan, render_plan
from postsqlfix.core.cqs import FormalSchema
from postsqlfix.repair.mysql_hints import _screened, binding_hints, fresh_options
from postsqlfix.repair.repair_orchestrator import RepairOrchestrator
from postsqlfix.repair.retry_evidence import _changes
from postsqlfix.validation.validator import HierarchicalValidator


class PromptFrameTests(TestCase):
    def test_guided_binding_keeps_the_join_role_and_names_the_peer(self):
        from postsqlfix.repair.mysql_hints import guided_bindings, retry_prompt

        cols = {"t": {"id", "dept_code", "dept_name"}, "u": {"id", "department_code"}}
        schema = FormalSchema(set(cols), cols, {}, [], {})
        q = "SELECT t.id FROM t JOIN u ON t.department_code=u.department_code"
        errors = HierarchicalValidator(schema, "mysql").validate_sql(q).errors
        (p,) = guided_bindings(q, errors, schema, spelling_only=True)
        self.assertEqual((p.alias, p.column), ("t", "dept_code"))
        self.assertEqual(render_plan(q, p), q.replace("t.department_code", "`t`.`dept_code`"))
        self.assertIn("opposite side stays u.department_code", retry_prompt(q, "?", [p], schema))

    def test_guided_derived_export_does_not_edit_the_producer(self):
        from postsqlfix.repair.mysql_hints import guided_bindings, retry_prompt

        q = "SELECT p.TermCode FROM (SELECT term_code FROM detail) p"
        (p,) = guided_bindings(q, self.v.validate_sql(q).errors, self.schema, spelling_only=True)
        self.assertIsNone(p.table)
        self.assertIn("derived", retry_prompt(q, "?", [p], self.schema))
        self.assertEqual(render_plan(q, p), q.replace("p.TermCode", "`p`.`term_code`"))

    def test_generic_key_and_unknown_exports_are_not_evidence(self):
        from postsqlfix.repair.mysql_hints import guided_bindings

        for q in (
            "SELECT s.unknown_key FROM session s",
            "SELECT p.TermCode FROM (SELECT * FROM detail) p",
        ):
            self.assertFalse(guided_bindings(q, self.v.validate_sql(q).errors, self.schema))

    def setUp(self):
        cols = {
            "detail": {"id", "term_code"},
            "session": {"id", "term_key"},
            "terms": {"term_code", "id"},
        }
        self.schema = FormalSchema(set(cols), cols, {}, [], {})
        self.v = HierarchicalValidator(self.schema, "mysql")
        self.q = (
            "SELECT d.id FROM detail d JOIN session s ON d.id=s.id "
            "JOIN terms t ON s.term_code=t.term_code WHERE d.id>1"
        )

    def hints(self, q):
        return binding_hints(q, self.v.validate_sql(q).errors, self.schema)

    def test_pinned_and_peer(self):
        hints = self.hints(self.q)
        self.assertIn("Keep JOIN alias s.", hints)
        self.assertIn("Keep the opposite ON operand t.term_code unchanged", hints)
        self.assertIn("s.term_key (", hints)
        self.assertNotIn("d.term_code (", hints)
        self.assertNotIn("t.term_code (", hints)

    def test_mixed_hints_prioritize_only_untried_edits(self):
        q = "SELECT s.zzz, s.term_code, s.xyz FROM session s"
        errors = self.v.validate_sql(q).errors
        hints = binding_hints(q, errors, self.schema)
        header = "No screened suggestion"
        self.assertIn(header, hints)
        ready, pending = hints.split(header)
        self.assertIn("invalid s.term_code.", ready)
        self.assertLess(pending.index("s.zzz"), pending.index("s.xyz"))
        self.assertEqual(hints.count("Block 1, invalid"), 3)
        veto = binding_hints(q, errors, self.schema, keep=lambda _: False)
        self.assertNotIn(header, veto)
        self.assertNotIn("s.term_key (", veto)
        self.assertNotIn(header, self.hints(self.q))

    def test_prefix_at_earliest_use(self):
        q = "SELECT bad.term_code FROM session s JOIN detail d ON s.id=bad.term_code JOIN terms t ON d.id=t.id"
        hints = self.hints(q)
        self.assertIn("d.term_code (", hints)
        self.assertNotIn("t.term_code (", hints)
        self.assertNotIn("t=terms", hints)

    def test_hint_omits_only_the_rejected_complete_edit(self):
        from postsqlfix.repair.mysql_hints import new_option_filter

        plan = RebindPlan(0, "s.term_code", "s", "session", "term_key")
        proposal = render_plan(self.q, plan)

        def hints(rejected):
            return binding_hints(
                self.q,
                self.v.validate_sql(self.q).errors,
                self.schema,
                keep=new_option_filter([rejected], RepairOrchestrator._sql_state_key),
            )

        self.assertNotIn("s.term_key (", hints(proposal))
        self.assertIn("s.term_key (", hints(proposal.replace(">1", ">2")))
        self.assertIn("Keep JOIN alias s.", hints(proposal))

    def test_limit_after_veto(self):
        plans = [
            RebindPlan(0, "s.term_code", "t", "terms", "term_code"),
            RebindPlan(0, "s.term_code", "d", "detail", "term_code"),
            RebindPlan(0, "s.term_code", "s", "session", "term_key"),
        ]
        self.assertEqual(
            _screened(self.q, self.v.validate_sql(self.q).errors, self.schema, plans, 1), plans[-1:]
        )

    def test_whole_draft_key(self):
        p = RebindPlan(0, "s.term_code", "s", "session", "term_key")
        clean = render_plan(self.q, p)
        key = RepairOrchestrator._sql_state_key
        self.assertEqual(fresh_options(self.q, [p, p], [clean.replace(">1", ">2")], key), [p])
        self.assertEqual(fresh_options(self.q, [p], [clean + "  "], key), [])

    def test_on_delta_and_dropped_filter(self):
        changed = self.q.replace("s.term_code", "d.term_code")
        msg = _changes(self.q, changed.split(" WHERE")[0])
        self.assertIn("removed WHERE", msg)
        self.assertIn("s.term_code -> d.term_code", msg)
        self.assertNotIn("joined t", msg)
        self.assertIn(
            "joined z",
            _changes(self.q, self.q.replace(" WHERE", " JOIN terms z ON d.id=z.id WHERE")),
        )

    def test_binding_feedback_explains_the_first_protected_site(self):
        from postsqlfix.repair.retry_evidence import binding_feedback

        q = "SELECT d.bad,d.id FROM detail d WHERE d.bad>1"
        errors = self.v.validate_sql(q).errors
        changed = q.replace("d.bad", "d.term_code").replace("d.id", "d.term_code")
        self.assertIn("Block 1, d.id: preserve", binding_feedback(q, changed, errors))
        draft = q.replace("d.bad", "d.term_code", 1)
        self.assertIn("same replacement", binding_feedback(q, draft, errors))
