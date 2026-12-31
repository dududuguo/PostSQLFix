"""Cross-dialect tests for position-sensitive grants and the public repair path."""

import unittest
from unittest.mock import patch

from postsqlfix import FormalSchema, repair_query
from postsqlfix.public import LLMClient
from postsqlfix.repair.frame import _query, check_frame
from postsqlfix.repair.repair_executor import SQLiteExecutor
from postsqlfix.repair.structural_frame import cells, first_denied
from postsqlfix.validation.validator import HierarchicalValidator


class StructuralFrameTests(unittest.TestCase):
    def setUp(self):
        self.db = SQLiteExecutor({"database": ":memory:"})
        self.db.connect()
        self.addCleanup(self.db.close)
        self.db.conn.executescript("""
            CREATE TABLE clients (id INTEGER PRIMARY KEY, city TEXT);
            CREATE TABLE bills (id INTEGER PRIMARY KEY, buyer INTEGER REFERENCES clients(id), cost INTEGER);
            INSERT INTO clients VALUES (1,'York'),(2,'Dover');
            INSERT INTO bills VALUES (1,2,10),(2,1,20);
        """)
        self.schema = FormalSchema.from_connection(self.db.conn, dialect="sqlite")

    def check(self, old, new, dialect="sqlite", allow=True):
        errors = HierarchicalValidator(self.schema, dialect).validate_sql(old).errors
        self.assertTrue(errors, old)
        return check_frame(
            old,
            new,
            dialect,
            errors,
            allow_restructure=allow,
            certified_lift=False,
            schema=self.schema,
        )

    def test_public_loop_charges_wrong_constant_and_then_publishes(self):
        old = "SELECT c.city FROM bills b WHERE b.id=1"
        good = "SELECT c.city FROM bills b JOIN clients c ON b.buyer=c.id WHERE b.id=1"
        wrong = good.replace("b.id=1", "b.id=2")
        self.assertEqual(self.db.conn.execute(wrong).fetchall(), [("York",)])
        self.assertEqual(self.db.conn.execute(good).fetchall(), [("Dover",)])
        with patch.object(LLMClient, "fix_sql", side_effect=[wrong, good]) as propose:
            result = repair_query(old, executor=self.db, schema=self.schema, max_attempts=2)
        self.assertEqual((result.status, result.sql, propose.call_count), ("repaired", good, 2))
        self.assertIn("protected WHERE", propose.call_args.kwargs["errors"])

    def test_single_rejected_draft_returns_original(self):
        old = "SELECT clients.city FROM bills WHERE bills.id=1"
        wrong = (
            "SELECT clients.city FROM bills JOIN clients ON bills.buyer=clients.id WHERE bills.id=2"
        )
        with patch.object(LLMClient, "fix_sql", return_value=wrong):
            result = repair_query(old, executor=self.db, schema=self.schema, max_attempts=1)
        self.assertEqual((result.status, result.sql), ("unresolved", old))

    def test_arbitrary_predicates_operators_and_values(self):
        changes = [
            ("b.id=1", "b.id=2"),
            ("b.id BETWEEN 1 AND 5", "b.id BETWEEN 1 AND 7"),
            ("b.id=1", "b.buyer=1"),
            ("b.cost>3", "b.cost>=3"),
            ("b.cost=1", "b.cost='1'"),
            ("b.cost IN (1,2)", "b.cost IN (2,1)"),
            ("b.cost>0", "b.cost>0 OR 1=1"),
            ("b.id=1 AND b.cost>0", "b.id=1 OR b.cost>0"),
            ("COALESCE(b.cost,3)=1", "COALESCE(b.cost,9)=1"),
            ("'a B'='A b'", "'a b'='A b'"),
        ]
        for d in ("sqlite", "postgres", "mysql"):
            for pred, mutant in changes:
                with self.subTest(dialect=d, predicate=pred, mutant=mutant):
                    old = "SELECT b.costs FROM bills b WHERE " + pred
                    good = old.replace("b.costs", "b.cost")
                    self.assertFalse(self.check(old, good, d))
                    self.assertTrue(self.check(old, good.replace(pred, mutant), d))

    def test_nested_sibling_and_correlated_scopes(self):
        for d in ("sqlite", "postgres"):
            for src, valid, bad in [
                (
                    "WITH e AS (SELECT b.costs FROM bills b WHERE b.id=1) SELECT * FROM e",
                    "b.id=1",
                    "b.id=2",
                ),
                (
                    "SELECT b.costs FROM bills b WHERE EXISTS(SELECT 1 FROM clients b WHERE b.id=1)",
                    "b.id=1",
                    "b.id=2",
                ),
                (
                    "SELECT b.costs FROM bills b UNION ALL SELECT b.id FROM clients b WHERE b.id=1",
                    "b.id=1",
                    "b.id=2",
                ),
                (
                    "SELECT b.costs FROM bills b WHERE EXISTS(SELECT 1 FROM clients c WHERE c.id=b.buyer)",
                    "c.id=b.buyer",
                    "c.id=b.id",
                ),
            ]:
                with self.subTest(d=d, src=src):
                    good = src.replace("costs", "cost")
                    self.assertFalse(self.check(src, good, d))
                    self.assertTrue(self.check(src, good.replace(valid, bad), d))

    def test_consistency_in_one_scope_and_independence_across_scopes(self):
        src = "SELECT b.z FROM bills b WHERE b.z>5"
        self.assertFalse(self.check(src, src.replace("b.z", "b.cost")))
        self.assertTrue(self.check(src, "SELECT b.cost FROM bills b WHERE b.id>5"))
        two = "SELECT b.z FROM bills b UNION ALL SELECT b.z FROM clients b"
        self.assertFalse(
            self.check(two, "SELECT b.cost FROM bills b UNION ALL SELECT b.city FROM clients b")
        )
        shadow = "SELECT b.z FROM bills b WHERE EXISTS (SELECT b.city FROM clients b WHERE b.id=2)"
        self.assertTrue(
            self.check(shadow, shadow.replace("b.z", "b.cost").replace("b.city", "b.id"))
        )

    def test_column_in_filter_remains_editable_without_granting_parent(self):
        for d in ("sqlite", "postgres"):
            src = "SELECT b.id FROM bills b WHERE b.costs+3>0 ORDER BY b.id LIMIT 1"
            valid = src.replace("costs", "cost")
            self.assertFalse(self.check(src, valid, d))
            for old, new in [
                ("+3", "+4"),
                (">0", "<0"),
                ("LIMIT 1", "LIMIT 9"),
                ("BY b.id", "BY b.cost"),
                ("b.cost+3", "ABS(b.cost)+3"),
            ]:
                self.assertTrue(self.check(src, valid.replace(old, new), d))

    def test_join_extension_is_local_and_must_use_the_new_source(self):
        for d in ("sqlite", "postgres"):
            old = "SELECT b.city FROM bills b WHERE b.city='York'"
            fixed = "SELECT c.city FROM bills b JOIN clients c ON b.buyer=c.id WHERE c.city='York'"
            self.assertFalse(self.check(old, fixed, d))
            for variant in (
                fixed.replace("b.buyer=c.id", "b.buyer=b.id"),
                fixed.replace("b.buyer=c.id", "b.buyer=c.id AND c.id=1"),
                fixed.replace("'York'", "'Dover'"),
                fixed.replace(" WHERE", " JOIN clients q ON b.buyer=q.id WHERE"),
                fixed.replace("SELECT c.city", "SELECT c.id"),
            ):
                self.assertTrue(self.check(old, variant, d), variant)
            self.assertTrue(self.check(old, fixed, d, False))

    def test_join_endpoint_cannot_disconnect_a_role(self):
        src = "SELECT b.id FROM bills b JOIN clients c ON b.person=c.id WHERE b.cost>8"
        ok = src.replace("b.person", "b.buyer")
        self.assertFalse(self.check(src, ok))
        self.assertTrue(self.check(src, src.replace("b.person", "c.id")))
        self.assertTrue(self.check(src, ok.replace("c.id", "b.id")))

    def test_group_and_exposed_order_name(self):
        old = "SELECT costs FROM bills WHERE id>0 GROUP BY costs ORDER BY costs LIMIT 2"
        self.assertFalse(self.check(old, old.replace("costs", "cost")))
        self.assertTrue(
            self.check(old, old.replace("costs", "cost").replace("BY cost LIMIT", "BY id LIMIT"))
        )
        src = "SELECT b.cost,b.buyer,COUNT(*) FROM bills b GROUP BY b.cost HAVING COUNT(*)>2"
        fixed = src.replace("GROUP BY b.cost", "GROUP BY b.cost,b.buyer")
        self.assertFalse(self.check(src, fixed, "postgres"))
        self.assertTrue(self.check(src, fixed.replace(">2", ">0"), "postgres"))
        self.assertTrue(
            self.check(src, fixed.replace("b.cost,b.buyer HAVING", "b.buyer HAVING"), "postgres")
        )

    def test_one_statement_even_with_lift_flag(self):
        src = "SELECT b.costs FROM bills b"
        for d in ("sqlite", "postgres", "mysql"):
            self.assertTrue(self.check(src, "SELECT b.cost FROM bills b; SELECT 1", d))
            self.assertTrue(
                check_frame(
                    src, "SELECT 1; SELECT 2", d, [], allow_restructure=True, certified_lift=True
                )
            )
            self.assertFalse(self.check(src, "SELECT b.cost FROM bills b;", d))

    def test_walk_is_read_only_and_path_sensitive(self):
        old = _query("SELECT id FROM bills WHERE cost > 10", "sqlite")
        new = _query("SELECT id FROM bills WHERE cost > 30", "sqlite")
        before = list(cells(old))
        self.assertEqual(
            first_denied(before, cells(new), lambda *_: False),
            (("where", None), ("this", None), ("expression", None), ("this", None)),
        )
        self.assertIsNotNone(first_denied(before, before[:-1], lambda *_: True))
        self.assertIsNotNone(first_denied(before, before[::-1], lambda *_: True))
        self.assertEqual(list(cells(old)), before)

    def test_reconstructed_operator_authorizes_its_own_delta_only(self):
        source = "SELECT cost FROM bills WHERE ROUND(cost,2)>10"
        reference = source.replace("ROUND(cost", "ROUND(CAST(cost AS NUMERIC)")
        for draft, expected in ((reference, True), (reference.replace(">10", ">11"), False)):
            self.assertEqual(
                not check_frame(
                    source,
                    draft,
                    "postgres",
                    [],
                    allow_restructure=False,
                    certified_lift=False,
                    reference_sql=reference,
                ),
                expected,
            )

    def test_extra_cast_needs_its_own_grant(self):
        original = "SELECT clients.city FROM bills WHERE bills.id=1"
        extra = "SELECT CAST(clients.city AS TEXT) FROM bills JOIN clients ON bills.buyer=clients.id WHERE bills.id=1"
        self.assertTrue(self.check(original, extra))
        typed = original.replace("clients.city", "CAST(clients.city AS TEXT)")
        self.assertFalse(self.check(typed, extra))

    def test_missing_source_and_unused_new_join(self):
        original = "SELECT c.city FROM bills b WHERE b.id=1"
        good = "SELECT c.city FROM bills b JOIN clients c ON b.buyer=c.id WHERE b.id=1"
        self.assertFalse(self.check(original, good))
        self.assertTrue(self.check(original, good.replace("b.id=1", "b.id=2")))
        self.assertTrue(self.check(original, good.replace("c.city", "b.cost")))

    def test_identical_sibling_references_have_separate_grants(self):
        body = "SELECT b.costs FROM bills b"
        sql = f"WITH x AS ({body}), y AS ({body}) SELECT * FROM x,y"
        errors = HierarchicalValidator(self.schema, "sqlite").validate_sql(sql).errors
        self.assertEqual(len(errors), 2)
        self.assertNotEqual(errors[0].context["scope_path"], errors[1].context["scope_path"])
        for i, error in enumerate(errors):
            for j, name in enumerate(("x", "y")):
                before = f"{name} AS ({body})"
                candidate = sql.replace(before, before.replace("b.costs", "b.cost"))
                rejected = check_frame(
                    sql, candidate, "sqlite", [error], allow_restructure=True,
                    certified_lift=False, schema=self.schema,
                )
                self.assertEqual(bool(rejected), i != j)

    def test_nested_scope_does_not_lend_its_grant_to_the_parent(self):
        old = "WITH c AS (SELECT b.buyer FROM bills b WHERE b.unknown=1) SELECT id FROM bills WHERE id=1"
        good = old.replace("b.unknown", "b.id")
        self.assertFalse(self.check(old, good))
        self.assertTrue(self.check(old, good.replace(" WHERE id=1", " WHERE buyer=1")))

    def test_join_preserves_inner_bindings_and_rejects_capture(self):
        for d in ("sqlite", "postgres"):
            for col in ("id", "c.id"):
                old = f"SELECT c.city FROM bills b WHERE EXISTS (SELECT 1 FROM clients c WHERE {col}=b.buyer)"
                new = old.replace("b WHERE", "b JOIN clients c ON b.buyer=c.id WHERE")
                self.assertFalse(self.check(old, new, d))
            old = "SELECT b.city FROM bills b WHERE EXISTS (SELECT 1 FROM bills b2 WHERE b2.buyer=b.id)"
            good = old.replace("b.city", "c.city").replace(
                "b WHERE", "b JOIN clients c ON b.buyer=c.id WHERE"
            )
            self.assertFalse(self.check(old, good, d))
            self.assertTrue(self.check(old, good.replace("b2.buyer=b.id", "b2.buyer=c.id"), d))

    def test_grouping_edit_cannot_add_an_unreported_key(self):
        src = "SELECT b.cost,b.buyer,COUNT(*) FROM bills b GROUP BY b.cost"
        self.assertTrue(self.check(src, src + ",b.buyer,b.id", "postgres"))
        self.assertTrue(self.check(src, src + ",b.buyer,b.buyer", "postgres"))

    def test_group_key_does_not_authorize_unrelated_edits(self):
        old = "SELECT b.cost,b.buyer,COUNT(*) FROM bills b GROUP BY b.cost"
        fixed = old + ",b.buyer"
        for dialect in ("postgres", "mysql"):
            self.assertFalse(self.check(old, fixed, dialect))
            for bad in (
                fixed.replace("COUNT(*)", "MAX(1)"),
                fixed.replace("COUNT(*)", "SUM(b.cost)"),
                fixed.replace("SELECT ", "SELECT 42,"),
                fixed.replace(" GROUP", " CROSS JOIN clients c GROUP"),
                fixed.replace("SELECT b.cost", "SELECT b.cost+1"),
            ):
                with self.subTest(dialect=dialect, bad=bad):
                    self.assertTrue(self.check(old, bad, dialect))

    def test_group_aggregate_is_local_to_the_reported_column(self):
        old = "SELECT b.cost,b.buyer AS who,COUNT(*) FROM bills b GROUP BY b.cost"
        fixed = old.replace("b.buyer AS", "MAX(b.buyer) AS")
        self.assertFalse(self.check(old, fixed, "postgres"))
        for bad in (
            fixed.replace("MAX(b.buyer)", "MAX(b.id)"),
            fixed.replace("MAX(b.buyer)", "MAX(b.buyer+1)"),
            fixed.replace("AS who", "AS other"),
            fixed.replace("COUNT(*)", "SUM(b.id)"),
            fixed + ",b.buyer",
        ):
            with self.subTest(bad=bad):
                self.assertTrue(self.check(old, bad, "postgres"))
        self.assertFalse(self.check(old, fixed, "postgres"))
