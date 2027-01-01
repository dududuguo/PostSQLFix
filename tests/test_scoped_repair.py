import unittest
from copy import deepcopy
from itertools import product
from unittest.mock import Mock

from postsqlfix import FormalSchema
from postsqlfix.api.validator_api import verified_output
from postsqlfix.repair.key_constraints import unique_keys
from postsqlfix.repair.llm_client import LLMClient
from postsqlfix.repair.repair_context import RepairContext
from postsqlfix.repair.repair_executor import PostgreSQLExecutor, PostgreSQLFailure
from postsqlfix.repair.postgres_runtime import receipt, runtime_plan
from postsqlfix.core.sql_parser import SQLParser
from postsqlfix.repair.repair_orchestrator import RepairOrchestrator
from postsqlfix.repair.frame import check_frame
from postsqlfix.repair.postgres_plan import compose, ScopedPlan
from postsqlfix.validation.validator import HierarchicalValidator
from postsqlfix.diagnostics.dialect.loader import load_dialect_config


def catalog(*extra):
    cols = {
        "farm": {
            "id": "integer",
            "name": "text",
            "kind": "text",
            "created": "date",
            "rate": "integer",
        },
        "bay": {
            "id": "integer",
            "farm_id": "integer",
            "kind": "text",
            "label": "text",
            "reading": "integer",
        },
        "sample": {
            "id": "integer",
            "bay_id": "integer",
            "elapsed": "text",
            "ion-count": "integer",
            "x": "integer",
        },
        "log": {"id": "integer", "farm_id": "integer", "price": "integer"},
    }
    fks = [
        (("bay", "farm_id"), ("farm", "id")),
        (("sample", "bay_id"), ("bay", "id")),
        (("log", "farm_id"), ("farm", "id")),
        *extra,
    ]
    return FormalSchema(
        set(cols),
        {k: set(v) for k, v in cols.items()},
        {k: {"id"} for k in cols},
        fks,
        {(k, c): t for k, v in cols.items() for c, t in v.items()},
        single_column_fks=frozenset(fks),
    )


def diagnostics(q, s):
    val = HierarchicalValidator(s, "postgres")
    return RepairOrchestrator._validate_sql(None, q, SQLParser("postgres"), val)["errors"]


def denied(q, next_sql, s, **options):
    return check_frame(
        q,
        next_sql,
        "postgres",
        diagnostics(q, s),
        schema=s,
        allow_restructure=True,
        certified_lift=False,
        terminal=True,
        **options,
    )


def plan(q, s, question="", hint=None):
    return compose(
        q, diagnostics(q, s), s, load_dialect_config("postgres"), question=question, hint=hint
    )


class ScopedRepair(unittest.TestCase):
    def setUp(self):
        self.s = catalog()
        self.config = load_dialect_config("postgres")

    def exact(self, sql, question="", hint=None):
        fixed = plan(sql, self.s, question, hint)
        self.assertIsNotNone(fixed, sql)
        closing = (ScopedPlan(question, hint), self.config)
        self.assertFalse(denied(sql, fixed, self.s, closing=closing))
        self.assertTrue(denied(sql, fixed + " OFFSET 1", self.s, closing=closing))
        return fixed

    def test_aliases_are_occurrences(self):
        old = "SELECT a.bad,a.name FROM farm a JOIN farm b ON a.id=b.id WHERE a.rate=2"
        new = "SELECT x.rate,x.name FROM farm x JOIN farm y ON x.id=y.id WHERE x.rate=2"
        self.assertFalse(denied(old, new, self.s))
        for bad in (
            new.replace("x.name", "y.name"),
            new.replace("x.rate=2", "y.rate=2"),
            new.replace("=2", "=3"),
            new.replace("JOIN", "LEFT JOIN"),
        ):
            self.assertTrue(denied(old, bad, self.s), bad)
        old = "SELECT a.bad FROM farm a WHERE EXISTS (SELECT a.id FROM farm b)"
        self.assertTrue(denied(old, old.replace("a.bad", "a.rate").replace("a.id", "b.id"), self.s))

    def test_hint_selects_a_visible_slot_only(self):
        old = "SELECT kind FROM farm f JOIN bay b ON f.id=b.farm_id WHERE f.rate=2"
        hint = "SELECT b.kind FROM farm f JOIN bay b ON 1=1 WHERE f.rate=99"
        self.assertIsNone(plan(old, self.s))
        fixed = self.exact(old, hint=hint)
        self.assertIn('"b"."kind"', fixed)
        self.assertIn("f.id = b.farm_id", fixed)
        self.assertTrue(fixed.endswith("f.rate = 2"))
        for bad in (
            hint.replace("b.kind", "b.label"),
            hint.replace("b.kind", "LOWER(b.kind)"),
            hint + "; SELECT 2",
        ):
            self.assertIsNone(plan(old, self.s, hint=bad))

    def test_provider_cannot_capture_an_existing_binding(self):
        old = "SELECT id FROM sample WHERE label='R'"
        self.assertIn('"sample".id', self.exact(old))
        self.assertIsNone(plan(old.replace("id", "*"), self.s))
        self.assertIsNone(plan(old + " AND EXISTS(SELECT 1 WHERE id=1)", self.s))
        forged = "SELECT x FROM sample JOIN bay ON sample.x=bay.id WHERE label='R'"
        self.assertTrue(denied(old.replace("id", "x"), forged, self.s))
        self.s.single_column_fks = None
        self.assertIsNone(plan(old, self.s))

    def test_only_one_witness_can_insert_a_bridge(self):
        q = "SELECT f.name,s.elapsed FROM farm f JOIN sample s ON f.id=s.farm_id WHERE f.id>3"
        fixed = self.exact(q)
        self.assertIn('"f"."id" = "bay"."farm_id"', fixed)
        self.assertIn('"bay"."id" = "s"."bay_id"', fixed)
        self.assertTrue(fixed.endswith("f.id > 3"))
        for stmt in (
            q.replace(" JOIN", " LEFT JOIN"),
            q.replace("f.id=s.", "f.rate=s."),
            q.replace("f.id=s.", "f.id+0=s."),
        ):
            self.assertIsNone(plan(stmt, self.s), stmt)
        other = catalog((("sample", "x"), ("bay", "id")))
        self.assertIsNone(plan(q, other))

    def test_known_join_does_not_accept_an_unrelated_id(self):
        q = "SELECT f.name FROM farm f JOIN bay b ON f.id=b.bad"
        self.assertFalse(denied(q, q.replace("b.bad", "b.farm_id"), self.s))
        self.assertTrue(denied(q, q.replace("b.bad", "b.id"), self.s))
        self.assertTrue(denied(q, q.replace("f.id=b.bad", "f.rate=b.farm_id"), self.s))

    def test_alias_alignment_does_not_grant_a_join_or_move_a_sort_key(self):
        old = "SELECT name FROM sample ORDER BY x LIMIT 1"
        valid = (
            "SELECT f.name FROM sample s INNER JOIN bay b ON s.bay_id=b.id "
            "INNER JOIN farm f ON f.id=b.farm_id ORDER BY s.x LIMIT 1"
        )
        self.assertFalse(denied(old, valid, self.s))
        for change in (
            ("s.bay_id", "s.id"),
            ("b.farm_id", "b.id"),
            ("f.name", "f.kind"),
            ("s.x", "b.id"),
            ("LIMIT 1", "LIMIT 2"),
            (" ORDER", " AND b.id=1 ORDER"),
        ):
            self.assertTrue(denied(old, valid.replace(*change), self.s), change)
        collision = valid.replace("bay b", "bay sample").replace("b.", "sample.")
        self.assertTrue(denied(old, collision, self.s))

    def test_inner_alignment_consumes_every_predicate(self):
        q = "SELECT s.bad FROM sample s JOIN bay b ON s.bay_id=b.id JOIN farm f ON f.id=b.farm_id WHERE f.rate=3"
        valid = "SELECT a.x FROM farm z JOIN bay y ON z.id=y.farm_id JOIN sample a ON a.bay_id=y.id WHERE z.rate=3"
        self.assertFalse(denied(q, valid, self.s))
        for before, after in (
            ("z.id", "z.rate"),
            ("JOIN bay", "LEFT JOIN bay"),
            ("JOIN sample", "FULL JOIN sample"),
            ("z.rate=3", "z.rate=0"),
            ("y.id WHERE", "y.id AND a.id>0 WHERE"),
        ):
            self.assertTrue(denied(q, valid.replace(before, after), self.s))
        repeated = (
            "SELECT a.bad FROM farm a JOIN bay b ON a.id=b.farm_id JOIN farm c ON b.farm_id=c.id"
        )
        ambiguous = (
            "SELECT c.rate FROM bay b JOIN farm c ON b.farm_id=c.id JOIN farm a ON a.id=b.farm_id"
        )
        self.assertTrue(denied(repeated, ambiguous, self.s))

    def test_all_union_arms_have_to_agree(self):
        q = (
            "SELECT wrong, count(x) FROM sample WHERE wrong IN "
            "(SELECT wrong FROM bay WHERE kind='yes' UNION SELECT wrong FROM bay WHERE kind='no') GROUP BY wrong"
        )
        fixed = self.exact(q)
        self.assertEqual(fixed.count('"sample"."bay_id"'), 3)
        self.assertEqual(fixed.count('"bay"."id"'), 2)
        self.assertTrue(denied(q, fixed.replace('"bay"."id"', '"bay"."reading"', 1), self.s))
        self.assertTrue(denied(q, fixed.replace('"sample"."bay_id"', '"sample"."id"'), self.s))
        self.assertIsNone(plan(q, catalog((("sample", "x"), ("bay", "id")))))

    def test_intersection_against_enumerated_assignments(self):
        pairs = list(product(range(2), repeat=2))
        sets = [{p for i, p in enumerate(pairs) if mask & 1 << i} for mask in range(16)]
        for arms in product(sets, repeat=3):
            witnesses = [
                (x, list(ys))
                for x in range(2)
                for ys in product(range(2), repeat=3)
                if all((x, y) in a for a, y in zip(arms, ys))
            ]
            result = unique_keys([(None, None, a) for a in arms])
            self.assertEqual(result, witnesses[0] if len(witnesses) == 1 else None)

    def test_protected_call_heads_and_operators(self):
        q = 'SELECT "YEAR"(created),MONTH(created) FROM farm'
        self.assertIsNone(plan(q, self.s))
        self.assertTrue(denied(q, q.replace('"YEAR"', "YEAR"), self.s))
        # A qualified function whose name the parser retained is opaque.
        q = 'SELECT public."YEAR"(created),MONTH(created) FROM farm'
        self.assertIn('public."YEAR"(created)', self.exact(q))
        self.assertTrue(denied(q, q.replace('public."YEAR"', "YEAR"), self.s))
        q = "SELECT YEAR(f.created), MONTH(f.created) FROM farm f WHERE f.rate>2"
        fixed = self.exact(q)
        self.assertIn("EXTRACT(YEAR FROM f.created)", fixed)
        self.assertIn("EXTRACT(MONTH FROM f.created)", fixed)
        self.assertTrue(denied(q, q.replace("YEAR(f.created)", "0"), self.s))
        self.assertTrue(
            denied(q, fixed.replace(" > 2", " > 0"), self.s, closing=(ScopedPlan(""), self.config))
        )
        self.assertIn('"s"."ion-count"', self.exact("SELECT s.ion-count FROM sample s"))
        self.assertIsNone(plan("SELECT s.ion - count FROM sample s", self.s))

    def test_typed_term_cannot_be_swapped(self):
        q = "SELECT AVG(elapsed) FROM sample WHERE id=2"
        fixed = self.exact(q)
        self.assertIn("CAST(elapsed AS DECIMAL)", fixed)
        for expr in ("AVG(x)", "MAX(x)", "2"):
            self.assertTrue(denied(q, q.replace("AVG(elapsed)", expr), self.s))

    def test_literals_are_not_free_writes(self):
        q = "SELECT id FROM farm WHERE name='"
        self.assertEqual(self.exact(q, "Evidence: name = 'Bob'"), q + "Bob'")
        self.assertIn("O''Brien", self.exact(q + "O'Brien'"))
        for text in (
            "name = 'A'",
            "Evidence: kind = 'A'",
            "Evidence: name = 'A'; name='B'",
            "Evidence: name = 'A;B'",
            "Evidence: name='A'\nEvidence: name='B'",
        ):
            self.assertIsNone(plan(q, self.s, text), text)
        self.assertIsNone(plan(q + "Bob'", self.s, "Evidence: name = 'Alice'"))

    def test_vocabulary_and_local_foreign_key(self):
        self.s = catalog((("sample", "x"), ("farm", "id")))
        q = "SELECT period FROM sample WHERE farm_id='57'"
        claim = "Evidence: period means elapsed"
        self.assertEqual(
            self.exact(q, claim),
            """SELECT "sample"."elapsed" FROM sample WHERE "sample"."x" = '57'""",
        )
        for text in (
            "period means elapsed",
            claim + "; period means x",
            claim + " FROM other",
            "Evidence: period means lower(elapsed)",
        ):
            self.assertIsNone(plan(q, self.s, text))
        two = catalog((("sample", "x"), ("farm", "id")), (("sample", "id"), ("farm", "id")))
        self.assertIsNone(plan(q, two, claim))
        joined = "SELECT farm_id FROM sample s JOIN farm f ON s.x=f.id"
        self.assertIn('SELECT "f"."id"', self.exact(joined))

    def test_value_and_rank_evidence(self):
        q = "SELECT f.name FROM farm f WHERE f.test_name='rate' AND f.result>100"
        self.assertIn('"f"."rate" > 100', self.exact(q, "Evidence: rate refers to rate > 100"))
        for text in (
            "rate refers to rate > 10",
            "rate refers to rate < 100",
            "rate means name > 100",
        ):
            self.assertIsNone(plan(q, self.s, "Evidence: " + text))
        q = "SELECT f.name FROM farm f WHERE f.rate_rank=1"
        allowed = "Evidence: rank by rate in descending order"
        self.assertIn('MAX("f"."rate")', self.exact(q, allowed))
        for query in (q + " AND kind='A'", q.replace("=1", "=2")):
            self.assertIsNone(plan(query, self.s, allowed))
        self.assertIsNone(plan(q, self.s, allowed + "; rank by rate in ascending order"))

    def test_lift_preserves_the_group_domain(self):
        q = "SELECT bay_id, MAX(SUM(x)) AS m FROM sample WHERE id>0 GROUP BY bay_id ORDER BY m LIMIT 3"
        fixed = self.exact(q)
        self.assertEqual(fixed.count("GROUP BY"), 2)
        self.assertEqual(fixed.count("WHERE id > 0"), 1)
        self.assertTrue(fixed.endswith("ORDER BY m LIMIT 3"))
        self.assertIsNone(plan(q.replace("GROUP BY bay_id", "GROUP BY bay_id,id"), self.s))

    def test_runtime_repairs_are_narrow(self):
        def apply(sql, code="21000", msg="wrong cardinality"):
            return runtime_plan(PostgreSQLFailure(object(), sql, code, msg), self.s, self.config)

        stmt = "id=(SELECT bay_id FROM sample)"
        self.assertIn(" IN (", apply("SELECT id FROM bay WHERE " + stmt))
        for q in (
            "SELECT " + stmt + " FROM bay",
            "SELECT id FROM bay WHERE NOT (" + stmt + ")",
            "SELECT id FROM bay WHERE " + stmt + " OR rate>2",
            "SELECT id FROM bay WHERE " + stmt.replace("bay_id", "elapsed"),
        ):
            self.assertIsNone(apply(q))
        self.assertIsNone(apply("SELECT SUM(x)/COUNT(*) FROM sample", "08006"))
        self.assertIsNone(apply("SELECT SUM(x)/COUNT(*),1/COUNT(*) FROM sample", "22012"))
        self.assertIn("NULLIF", apply("SELECT SUM(x)/COUNT(*) FROM sample", "22012"))
        q = "SELECT AVG(CAST(elapsed AS numeric)) FROM sample"
        msg = 'Error executing SQL: invalid input syntax for type numeric: "03:24.432"'
        self.assertIn("ELSE CAST(elapsed AS DECIMAL)", apply(q, "22P02", msg))
        for wrong in ("320", "tomorrow", "15:99.22", "10:01"):
            self.assertIsNone(apply(q, "22P02", msg.replace("03:24.432", wrong)))

    def test_publish_rechecks_path_and_outcome(self):
        old = "SELECT AVG(elapsed) FROM sample WHERE id=2"
        for field in ("history", "schema", "meter", "receipt", "connection", "question"):
            with self.subTest(field=field):
                schema = deepcopy(self.s)
                db = Mock()
                db.execute.return_value = ([(1,)], None)
                loop = RepairOrchestrator(db, "postgres", llm_client=Mock(spec=LLMClient))
                err = "Error executing SQL: aggregate function not found"
                ctx = RepairContext(
                    "query", old, "db", schema, dialect="postgres", execution_error=err
                )
                fixed = loop.repair(ctx).current_sql
                self.assertNotEqual(fixed, old)
                self.assertEqual(verified_output(old, err, fixed, loop, db), (fixed, None))
                if field == "history":
                    loop.monitor.resolved.clear()
                elif field == "schema":
                    schema.columns["sample"].discard("elapsed")
                elif field == "meter":
                    loop.audit["events"][0]["attempt"] += 1
                elif field == "receipt":
                    loop.last_verified_execution = (fixed, "No result returned")
                elif field == "connection":
                    db.conn = object()
                else:
                    ctx.query = "another query"
                self.assertEqual(verified_output(old, err, fixed, loop, db), (old, err))

    def test_error_text_alone_cannot_grant_a_runtime_edit(self):
        sql = "SELECT 1/COUNT(*) FROM sample WHERE id<0"
        error = "Error executing SQL: division by zero"
        db = PostgreSQLExecutor({})
        db.conn = conn = Mock(closed=False)
        issue = PostgreSQLFailure(conn, sql, "22012", error)
        self.assertIsNone(receipt(db, sql, error, self.config))
        db.last_failure = issue
        self.assertIs(receipt(db, sql, error, self.config), issue)
        self.assertIsNone(receipt(db, sql + " ", error, self.config))
        self.assertIsNone(receipt(db, sql, "statement timeout", self.config))
        db.conn = Mock(closed=False)
        self.assertIsNone(receipt(db, sql, error, self.config))
        db.conn = conn
        db.last_failure = PostgreSQLFailure(conn, sql, "08006", error)
        self.assertIsNone(receipt(db, sql, error, self.config))
        db.last_failure = issue
        conn.closed = True
        self.assertIsNone(receipt(db, sql, error, self.config))
