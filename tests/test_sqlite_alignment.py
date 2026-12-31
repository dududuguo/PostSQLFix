import sqlite3
import unittest
from types import SimpleNamespace

from postsqlfix.core.cqs import FormalSchema
from postsqlfix.repair.alignment import correct_sql_using_schema
from postsqlfix.validation.validator import HierarchicalValidator


class SQLiteAlignmentTest(unittest.TestCase):
    def setUp(self):
        self.conn = sqlite3.connect(":memory:")
        self.addCleanup(self.conn.close)
        self.conn.executescript("""
            CREATE TABLE items (marker TEXT, old TEXT, a TEXT, b TEXT, qty INTEGER);
            INSERT INTO items VALUES ('t.old', 'unchanged', 'needle', 'needle', 2);
            INSERT INTO items VALUES ('other', 'unchanged', 'spare', 'spare', 3);
        """)
        columns = {r[1]: r[2] for r in self.conn.execute("PRAGMA table_info(items)")}
        schema = FormalSchema(
            {"items"},
            {"items": set(columns)},
            {},
            [],
            {("items", name): typ for name, typ in columns.items()},
        )
        self.schema = {"Cols": schema.columns}
        self.validator = HierarchicalValidator(schema, dialect="sqlite")

    def align(self, query, validator=None):
        return correct_sql_using_schema(query, self.schema, self.conn, validator or self.validator)

    def test_edit_only_the_failing_occurrence_and_probe_for_existence(self):
        query = (
            "SELECT t.old FROM items AS t WHERE t.marker = 't.old' "
            "AND t.old = 'needle' ORDER BY t.old"
        )
        trace = []
        self.conn.set_trace_callback(trace.append)
        result = self.align(query)
        self.assertEqual(result, query.replace("AND t.old =", 'AND "t"."a" ='))
        self.assertEqual(self.conn.execute(result).fetchall(), [("unchanged",)])
        probes = [s for s in trace if s.startswith("SELECT 1 ")]
        self.assertTrue(probes)
        self.assertTrue(all(s.endswith("LIMIT 1") for s in probes))

    def test_next_data_supported_candidate_after_static_rejection(self):
        checked = []

        def validate(query):
            checked.append(query)
            return SimpleNamespace(errors=["blocked"] if '"a"' in query else [])

        query = "SELECT old FROM items AS t WHERE t.old IN ('needle', 'absent')"
        result = self.align(query, SimpleNamespace(dialect="sqlite", validate_sql=validate))
        self.assertEqual(result, query.replace("t.old IN", '"t"."b" IN'))
        self.assertEqual(checked, [query, query.replace("t.old IN", '"t"."a" IN'), result])

    def test_empty_combination_keeps_input(self):
        query = "SELECT old FROM items t WHERE t.old='needle' AND t.marker='other'"
        self.assertEqual(self.align(query), query)

    def test_failing_nonliteral_filter_keeps_input(self):
        query = "SELECT old FROM items t WHERE length(t.a)=99 AND t.old='needle'"
        self.assertEqual(self.align(query), query)

    def test_numeric_alignment_does_not_select_a_text_column_by_sqlite_sort_order(self):
        self.conn.execute("ALTER TABLE items ADD COLUMN wrong INTEGER DEFAULT 0")
        self.schema["Cols"]["items"].add("wrong")
        self.validator.schema.types["items", "wrong"] = "INTEGER"
        query = "SELECT old FROM items t WHERE t.wrong > 1"
        self.assertEqual(self.align(query), query.replace("t.wrong", '"t"."qty"'))

    def test_derived_source_uses_exports_and_preserves_inner_filter(self):
        query = (
            "WITH x AS (SELECT old, a FROM items t WHERE t.old='unchanged') "
            "SELECT old FROM x WHERE old='needle'"
        )
        # Isolate exported-name substitution from the independent validator's CTE rules.
        validator = SimpleNamespace(
            dialect="sqlite", validate_sql=lambda _: SimpleNamespace(errors=[])
        )
        result = self.align(query, validator)
        self.assertEqual(result, query.replace("FROM x WHERE old=", 'FROM x WHERE "x"."a"='))
        self.assertEqual(self.conn.execute(result).fetchall(), [("unchanged",)])

    def test_direct_entry_cannot_enlarge_nonempty_disjunction(self):
        # EngineeringAlignmentLoop.standaloneBypass.
        self.conn.executescript(
            "CREATE TABLE t(a INT,b INT,z INT); INSERT INTO t VALUES(0,0,1),(0,2,3);"
        )
        schema = FormalSchema(
            {"t"}, {"t": {"a", "b", "z"}}, {}, [], {("t", c): "INT" for c in "abz"}
        )
        v = HierarchicalValidator(schema, "sqlite")
        q = "SELECT f.z FROM t AS f WHERE f.z=1 OR f.z=2"
        result = correct_sql_using_schema(q, {"Cols": schema.columns}, self.conn, v)
        self.assertEqual(result, q)
        self.assertEqual(self.conn.execute(result).fetchall(), [(1,)])

    def test_multi_edit_requires_a_joint_witness(self):
        q = "SELECT t.qty FROM items t WHERE t.old='needle' AND t.old='spare'"
        self.assertEqual(self.align(q), q)
        ok = "SELECT t.qty FROM items t WHERE t.old='needle' AND t.old='t.old'"
        result = self.align(ok)
        self.assertEqual(
            result, 'SELECT t.qty FROM items t WHERE "t"."a"=\'needle\' AND "t"."marker"=\'t.old\''
        )
        self.assertEqual(self.conn.execute(result).fetchall(), [(2,)])
        self.assertEqual(
            self.align(ok.replace("'t.old'", "'absent'")), ok.replace("'t.old'", "'absent'")
        )

    def test_qualified_column_edit_keeps_comment_and_literal(self):
        q = "SELECT t.old FROM items t WHERE t./*only here*/old='needle' ORDER BY t.old"
        self.assertEqual(self.align(q), q.replace("t./*only here*/old", '"t"./*only here*/"a"'))

    def test_empty_input_must_pass_initial_static_check(self):
        q = "SELECT t.old FROM items t WHERE t.old='needle'"
        seen = []

        def reject(sql):
            seen.append(sql)
            return SimpleNamespace(errors=["blocked"])

        self.assertEqual(self.align(q, SimpleNamespace(dialect="sqlite", validate_sql=reject)), q)
        self.assertEqual(seen, [q])


if __name__ == "__main__":
    unittest.main()
