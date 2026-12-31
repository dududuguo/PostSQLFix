"""Offline regression cases for join predicate link."""

import io
import sqlite3
import unittest
from contextlib import redirect_stdout
from pathlib import Path

from postsqlfix.api.validator_api import verified_output
from postsqlfix.core.cqs import FormalSchema
from postsqlfix.core.sql_parser import parse_mysql_query
from postsqlfix.repair.binding_contract import binding_violation, nested_join_violation
from postsqlfix.repair.frame import check_frame
from postsqlfix.repair.repair_context import RepairContext
from postsqlfix.repair.repair_orchestrator import RepairOrchestrator
from postsqlfix.validation.validator import HierarchicalValidator

TABLE = Path(__file__).parent / "fixtures/join-predicate-link.tsv"
SHAPES = [
    "{} <=> {}",
    "{} < {}",
    "{} = {} + 0",
    "CAST({} AS SIGNED) = {}",
    "{} IN ({}, 7)",
    "NOT ({} <=> {})",
    "({} >= {} OR 1 = 0)",
    "{} BETWEEN {} AND 9",
    "COALESCE({}, {}) IS NULL",
    "r0.k = r0.k AND {} LIKE {}",
]


class JoinPredicateLink(unittest.TestCase):
    def setUp(self):
        cols = {"t": {"a", "b"}, "u": {"id", "k"}, "v": {"id", "m"}}
        self.schema = FormalSchema(set(cols), cols, {}, [], {})

    def test_reference_decisions(self):
        def query(i, shape, x, y):
            term = shape.format(*(f"r{r}.c{c}" for r, c in (x, y)))
            ons = ["r0.k = r1.k", "r1.k = r2.k"]
            ons[i - 1] = term
            return parse_mysql_query(
                f"SELECT 1 FROM t r0 JOIN t r1 ON {ons[0]} JOIN t r2 ON {ons[1]}"
            )

        rows = [
            tuple(map(int, r.split("\t"))) for r in TABLE.read_text(encoding="utf8").splitlines()
        ]
        self.assertEqual(len(rows), 800)
        for n, (i, a, c, cc, b, d, dc, accept, edge) in enumerate(rows):
            for shape, expected in ((SHAPES[n % len(SHAPES)], accept), ("{} = {}", edge)):
                reason = nested_join_violation(
                    query(i, shape, (a, 0), (b, 0)), query(i, shape, (c, cc), (d, dc)), [], None
                )
                if (reason is None) != bool(expected):
                    self.fail((shape, rows[n], reason))

    def check(self, old, new):
        with redirect_stdout(io.StringIO()):
            errors = HierarchicalValidator(self.schema, "mysql").validate_sql(old).errors
        self.assertTrue(errors)
        return check_frame(
            old,
            new,
            "mysql",
            errors,
            allow_restructure=True,
            certified_lift=False,
            schema=self.schema,
        )

    def test_frame_uses_the_rule_in_every_block(self):
        base = "SELECT t.a FROM t JOIN u ON {}"
        for wrap in (
            "{}",
            "SELECT x.a FROM ({}) x",
            "WITH x AS ({}) SELECT x.a FROM x",
            "{} UNION ALL SELECT 1",
        ):
            for op in ("t.a <=> {}", "t.a < {} + 1", "t.a = CAST({} AS SIGNED)"):
                old = wrap.format(base.format(op.format("u.zz")))
                self.assertEqual(self.check(old, old.replace("u.zz", "u.k")), [], old)
                self.assertIn("disconnected", self.check(old, old.replace("u.zz", "t.b"))[0], old)
        old = "SELECT t.a FROM t JOIN u ON t.a <=> u.id AND u.zz > 5"
        self.assertEqual(self.check(old, old.replace("u.zz", "u.k")), [])
        old = "SELECT t.a FROM t JOIN u ON t.a = u.id JOIN v ON u.k = v.id AND t.a < u.zz"
        self.assertEqual(self.check(old, old.replace("u.zz", "u.k")), [])
        self.assertTrue(self.check(old, old.replace("u.zz", "v.m")))
        self.assertIn("qualified", self.check(old, old.replace("u.zz", "m"))[0])

    def test_condition_shape_and_evidence(self):
        base = "SELECT r0.a FROM t r0 JOIN t r1 ON r0.k = r1.k JOIN t r2 ON r0.a < r2.b"
        moved = base.replace("r0.a <", "r1.a <")

        def reason(new, old=base, **evidence):
            return binding_violation(
                parse_mysql_query(old), parse_mysql_query(new), [], None, **evidence
            )

        self.assertIsNone(reason(base.replace("r2.b", "r2.c")))
        # Only independent data evidence can move a visible role, for either kind of predicate.
        for old, new in ((base, moved), (base.replace("<", "="), moved.replace("<", "="))):
            self.assertIn("keep visible", reason(new, old))
            self.assertIn("keep visible", reason(new, old, authorize=lambda: False))
            self.assertIsNone(reason(new, old, authorize=lambda: True))
        # Evidence for a route does not permit a disconnected or later role.
        self.assertIn("disconnected", reason(base.replace("r2.b", "r1.b"), authorize=lambda: True))
        self.assertIn(
            "not visible",
            reason(
                base.replace("r0.k = r1.k", "r0.k < r2.k"),
                base.replace("r0.k = r1.k", "r0.k < r1.k"),
                authorize=lambda: True,
            ),
        )
        for new in (
            base.replace(" ON r0.a < r2.b", ""),
            base.replace("r0.a < r2.b", "r0.a < r2.b AND r0.a > 1"),
            base.replace("r0.a < r2.b", "r0.a = r2.b"),
        ):
            self.assertTrue(
                nested_join_violation(parse_mysql_query(base), parse_mysql_query(new), [], None),
                new,
            )
        for same in (
            "SELECT 1 FROM t r0 JOIN t r1",
            "SELECT 1 FROM t r0 JOIN t r1 ON k < b",
            "SELECT 1 FROM t r0 JOIN t r1 ON r0.k < (SELECT MAX(x.b) FROM t x WHERE x.a = r1.a)",
        ):
            self.assertIsNone(
                nested_join_violation(parse_mysql_query(same), parse_mysql_query(same), [], None),
                same,
            )

    def test_unqualified_column_has_a_unique_visible_role(self):
        # a belongs only to t. A later JOIN cannot change that resolution.
        for pred in (
            "a = u.zz",
            "a <=> u.zz",
            "a = u.zz + 0",
            "CAST(a AS SIGNED) < u.zz",
            "u.zz > a",
        ):
            for wrap in ("{}", "WITH s AS ({}) SELECT s.a FROM s", "{} UNION ALL SELECT 1"):
                old = wrap.format("SELECT t.a FROM t JOIN u ON " + pred)
                self.assertTrue(self.check(old, old.replace("u.zz", "t.b")), old)
                self.assertEqual(self.check(old, old.replace("u.zz", "u.k")), [], old)
        old = "SELECT t.a FROM t JOIN u ON a = u.zz + 0 JOIN t v ON v.a=t.a"
        self.assertTrue(self.check(old, old.replace("u.zz", "t.b")))
        self.assertFalse(self.check(old, old.replace("u.zz", "u.k")))

    def test_unresolved_and_ambiguous_names_do_not_claim_a_role(self):
        from sqlglot import exp

        from postsqlfix.repair.binding_contract import _with_owner

        sources = {"l": exp.to_table("t"), "r": exp.to_table("t")}
        for name in ("a", "missing"):
            col = exp.column(name)
            self.assertIs(_with_owner(col, set(sources), sources, self.schema), col)
        sources["r"] = exp.to_table("absent")
        col = exp.column("a")
        self.assertIs(_with_owner(col, set(sources), sources, self.schema), col)

    def test_missing_bare_endpoint_needs_a_local_link(self):
        for pred in ("t.a = zz", "zz <=> a", "a = zz + 0", "CAST(zz AS SIGNED) = t.a"):
            for wrap in ("{}", "WITH s AS ({}) SELECT s.a FROM s", "{} UNION ALL SELECT 1"):
                old = wrap.format("SELECT t.a FROM t JOIN u ON " + pred)
                for col in ("t.b", "b"):
                    self.assertIn(
                        "bare JOIN edit needs a link to the introduced role",
                        self.check(old, old.replace("zz", col)),
                        (old, col),
                    )
                for col in ("u.k", "k"):
                    self.assertFalse(self.check(old, old.replace("zz", col)), (old, col))

    def test_bare_join_filters_and_mandatory_links(self):
        base = "SELECT t.a FROM t JOIN u ON "
        for pred in ("zz > 0", "t.a=zz AND (t.b=u.id)", "(a <=> u.k) AND t.a=zz"):
            old = base + pred
            self.assertFalse(self.check(old, old.replace("zz", "t.b")), old)
        for pred in (
            "t.a=zz OR t.b=u.id",
            "t.a=zz AND (t.b=u.id OR u.k=1)",
            "t.a=zz AND u.id>0",
            "t.a=zz AND EXISTS (SELECT 1 FROM u WHERE t.b=u.id)",
            "t.a=u.id JOIN v ON t.a=zz",
        ):
            old = base + pred
            self.assertTrue(
                self.check(old, old.replace("zz", "u.k" if "JOIN v" in pred else "t.b")), old
            )

    def test_cross_product_is_not_published(self):
        db = sqlite3.connect(":memory:")
        self.addCleanup(db.close)
        db.executescript(
            "CREATE TABLE t(a int, b int); CREATE TABLE u(id int, k int);"
            "INSERT INTO t VALUES(1,1),(2,2); INSERT INTO u VALUES(1,1),(2,2),(3,3);"
        )
        q = "SELECT t.a FROM t JOIN u ON t.a = u.zz + 0"
        bad, good = q.replace("u.zz", "t.b"), q.replace("u.zz", "u.k")
        self.assertEqual([len(db.execute(s).fetchall()) for s in (bad, good)], [6, 2])
        seen = []

        class Engine:
            def execute(self, sql):
                seen.append(sql)
                return db.execute(sql).fetchall(), None

        for budget, expected, executed in ((1, q, []), (2, good, [good])):
            seen.clear()
            drafts = iter([bad, good])

            class Client:
                def fix_sql(self, **kw):
                    return next(drafts)

            engine = Engine()
            ctx = RepairContext("q", q, "fixture", self.schema, execution_error="1054")
            with redirect_stdout(io.StringIO()):
                loop = RepairOrchestrator(engine, "mysql", llm_client=Client(), k_max=budget)
                final, _ = verified_output(q, "1054", loop.repair(ctx).current_sql, loop, engine)
            self.assertEqual(final, expected)
            self.assertEqual(seen, executed)


if __name__ == "__main__":
    unittest.main()
