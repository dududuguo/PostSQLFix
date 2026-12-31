import unittest
from dataclasses import replace

from postsqlfix.analysis.mysql_lookup import CompositeEdge, LookupEdge
from postsqlfix.core.cqs import FormalSchema
from postsqlfix.diagnostics.dialect.loader import load_dialect_config
from postsqlfix.repair.table_menu import table_choices, table_prompt
from postsqlfix.validation.validator import HierarchicalValidator


class CoveredSourceTests(unittest.TestCase):
    q = "SELECT t.title FROM facts f JOIN old_term t ON f.term_code=t.term_code"
    edge = LookupEdge("facts", "term_code", "terms", "term_code", 4, 4, 4)

    def setUp(self):
        cols = {
            "facts": {"term_code", "flag"},
            "terms": {"term_code", "title"},
            "other_term": {"term_code", "title"},
            "more": {"term_code"},
        }
        self.sc = FormalSchema(
            set(cols), cols, {}, [], {(t, c): "int" for t in cols for c in cols[t]}
        )
        self.sc.lookup_edges = (self.edge,)
        self.cfg = load_dialect_config("mysql", profile="beaver")
        self.val = HierarchicalValidator(self.sc, "mysql", dialect_config=self.cfg)

    def plans(self, sql=None, *, use=True, keep=None):
        sql = sql or self.q
        return table_choices(sql, self.val.validate_sql(sql).errors, self.sc, keep, profiled=use)

    def test_old_prefix_and_exact_edit(self):
        (old,) = self.plans(use=False)
        current, new = self.plans()
        self.assertEqual(current, old)
        self.assertEqual(new.covered, (("facts", "term_code", 4),))
        self.assertEqual(new.sql, self.q.replace("old_term", "`terms`"))
        self.assertEqual(self.plans(keep=lambda s: s != new.sql), [old])
        prompt = table_prompt(self.q, "Which term?", [old, new])
        self.assertIn("facts.term_code (4 rows)", prompt)
        self.assertIn("NONE", prompt)
        self.assertNotIn("facts.term_code (4 rows)", table_prompt(self.q, "Which term?", [old]))
        flip = self.q.replace("f.term_code=t.term_code", "t.term_code=f.term_code")
        self.assertEqual(self.plans(flip)[1].covered, new.covered)

    def test_no_partial_or_ambiguous_profile(self):
        for key, value in [
            ("rows", 0),
            ("matched", 3),
            ("nonnull_rows", None),
            ("nonnull_rows", 3),
            ("target", "more"),
            ("key", "flag"),
            ("target_key", "title"),
            ("source", "more"),
            ("matched", True),
        ]:
            self.sc.lookup_edges = (replace(self.edge, **{key: value}),)
            self.assertEqual([p.column for p in self.plans()], ["other_term"])
        for profile in [
            (),
            (self.edge, self.edge),
            (
                CompositeEdge(
                    "facts", "term_code", "terms", "term_code", 4, 4, 4, (("flag", "title"),)
                ),
            ),
        ]:
            self.sc.lookup_edges = profile
            self.assertEqual([p.column for p in self.plans()], ["other_term"])

    def test_reject_other_owners_and_predicates(self):
        for q in (
            self.q.replace("JOIN", "RIGHT JOIN"),
            self.q + " OR f.flag=1",
            self.q.replace("=", "<=>"),
            self.q.replace("f.term_code", "f.flag"),
            self.q.replace("f.term_code", "term_code"),
            self.q.replace("facts f", "(SELECT term_code FROM facts) f"),
            self.q.replace("facts f", "db.facts f"),
            self.q.replace("old_term t", "db.old_term t"),
            self.q.replace("facts f", "more f"),
            self.q.replace("t.title", "t.absent"),
            self.q + " JOIN terms s ON s.term_code=f.term_code",
        ):
            self.assertNotIn("terms", [p.column for p in self.plans(q)], q)

    def test_witness_required_at_every_occurrence(self):
        both = self.q + " UNION ALL " + self.q
        p, new = self.plans(both)
        self.assertEqual(len(new.covered), 2)
        self.assertEqual(new.sql.count("`terms`"), 2)
        mixed = self.q + " UNION ALL " + self.q.replace("facts f", "more f")
        self.assertNotIn("terms", [p.column for p in self.plans(mixed)])

    def test_direct_order_alias_needs_no_source_column(self):
        q = self.q.replace("SELECT t.title", "SELECT t.title, COUNT(*) AS total_rows")
        q += " GROUP BY t.title ORDER BY TOTAL_ROWS DESC, t.title"
        self.assertFalse(self.plans(q, use=False))
        self.assertEqual([p.column for p in self.plans(q)], ["other_term", "terms"])
        for p in self.plans(q):
            self.assertEqual(p.fields, ("term_code", "title"))
            self.assertEqual(p.sql, q.replace("old_term", "`" + p.column + "`"))

    def test_order_alias_never_exempts_an_input_or_competing_name(self):
        q = self.q.replace("t.title", "t.title, f.flag AS n")
        for unsafe in [
            q + " WHERE n = 1",
            q + " GROUP BY n",
            q + " HAVING n > 0",
            q + " ORDER BY n + 1",
            q + " ORDER BY m",
            q.replace(" AS n", " AS title") + " ORDER BY title",
            q.replace(" AS n", " AS N, f.flag AS n") + " ORDER BY n",
            q.replace(" AS n", " AS n, ROW_NUMBER() OVER (ORDER BY n) AS r"),
            q.replace("facts f", "(SELECT * FROM facts) f") + " ORDER BY n",
            q.replace(" AS n", " AS n, n AS label") + " ORDER BY n",
        ]:
            self.assertEqual(self.plans(unsafe), [], unsafe)
        self.sc.columns["terms"].add("n")
        self.assertEqual(self.plans(q + " ORDER BY n"), [])
