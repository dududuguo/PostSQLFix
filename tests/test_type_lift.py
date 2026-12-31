import copy
import unittest
from unittest.mock import Mock

import test_mysql_close as fixture

from postsqlfix.diagnostics.dialect.loader import load_dialect_config
from postsqlfix.repair.frame import check_frame
from postsqlfix.repair.mysql_canonical import canonical
from postsqlfix.repair.mysql_typed import confirmed_issues
from postsqlfix.repair.property_derivation import signature_rows, sole
from postsqlfix.repair.repair_context import RepairContext
from postsqlfix.repair.repair_orchestrator import RepairOrchestrator
from postsqlfix.validation.mysql_rules import apply_mysql_edits

NESTED = "Error executing SQL: 1111 (HY000): Invalid use of group function"
CAST = "SELECT MAX(CAST(t.c AS INT)) AS hi, MIN(CAST(t.c AS INT)) AS lo FROM t"
FLAT = "SELECT AVG(COUNT(t.b)) AS n FROM t WHERE t.b > 0 GROUP BY t.a"
FREE = (
    "SELECT AVG(t.a+SUM(t.c)) AS n FROM t LEFT JOIN u ON t.u_key=u.u_key WHERE t.b > 0 GROUP BY t.a"
)
BLOCK = "(SELECT AVG(COUNT(*)) FROM t GROUP BY t.a)"


def syntax(q, token="INT", line=1):
    return (
        f"Error executing SQL: 1064 (42000): You have an error in your SQL syntax; "
        f"check the manual near '{q[q.index(token) :][:80]}' at line {line}"
    )


def bad_type(op="json_type"):
    return (
        "3146 (22032): Invalid data type for JSON data in argument 1 to function "
        f"{op}; a JSON string or JSON type is required."
    )


class TypeLift(unittest.TestCase):
    def setUp(self):
        self.s = fixture.MySQLClosingTest()
        self.s.setUp()
        self.addCleanup(self.s.doCleanups)

    def issue(self, q, e, other=None, cfg=None):
        return confirmed_issues(
            q, self.s.schema, cfg or self.s.cfg, e, e if other is None else other
        )

    def lift(self, q, cfg=None):
        es = self.s.errors(q)
        kind = (
            "MYSQL_NESTED_AGGREGATE"
            if any(x.error_type == "MYSQL_NESTED_AGGREGATE" for x in es)
            else "NESTED_AGGREGATE_FUNCTION"
        )
        return canonical(q, kind, cfg or self.s.cfg, errors=es, schema=self.s.schema)

    def check(self, q, expr, rule, es=None, **kw):
        return check_frame(
            q,
            expr,
            "mysql",
            self.s.errors(q) if es is None else es,
            allow_restructure=True,
            certified_lift=kw.get("flat", False),
            terminal=kw.get("terminal", True),
            schema=self.s.schema,
            closing=(rule, self.s.cfg),
        )

    def test_template_and_cast_are_one_row(self):
        side = ((), ("format",))
        src = ("F", "num", side)
        rule = ("renderer", "G", side)
        ok = [("G", "date", side)]
        self.assertEqual(sole(signature_rows(src, ok, [rule], {"date"})), (rule, "date"))
        self.assertFalse(signature_rows(src, ok, [rule], ()))
        self.assertFalse(signature_rows(src, ok, (), {"date"}))
        self.assertFalse(signature_rows(src, ok + [src], [rule], {"date"}))
        self.assertFalse(signature_rows(src, [("G", "date", side[::-1])], [rule], {"date"}))
        self.assertIsNone(sole(signature_rows(src, ok, [rule, ("other", "G", side)], {"date"})))

    def test_cast_rewrite_is_local_and_joint(self):
        q = CAST.replace(" FROM t", ", 'AS INT' AS note FROM t")
        es = self.issue(q, syntax(q))
        self.assertEqual(len(es), 2)
        out = apply_mysql_edits(q, es)
        self.assertEqual(out, q.replace("AS INT)", "AS SIGNED)"))
        loop, ctx, picker, _ = self.s.run_query(q, syntax(q))
        self.assertEqual((ctx.current_sql, loop.audit["attempts"], picker.calls), (out, 1, []))
        self.assertEqual(len(loop.audit["typed_input"]["sites"]), 2)
        for draft in (
            out.replace("MAX", "AVG"),
            out.replace("SIGNED", "CHAR", 1),
            out.replace("SIGNED", "INT", 1),
            out + " WHERE t.a=2",
        ):
            self.assertTrue(
                check_frame(
                    q,
                    draft,
                    "mysql",
                    es,
                    allow_restructure=True,
                    certified_lift=False,
                    terminal=True,
                    schema=self.s.schema,
                )
            )

    def test_syntax_must_point_to_a_cast(self):
        for q in ("SELECT CAST(t.a AS INT) AS rank FROM t", CAST, "SELECT CAST(t.a AS INT) FROM t"):
            for e in (
                syntax(q, "SELECT"),
                syntax(q, line=2),
                "1064 (42000): syntax error",
                "3024 timeout",
                "No result returned",
                bad_type(),
                None,
            ):
                self.assertFalse(self.issue(q, e), e)
                self.assertFalse(confirmed_issues(q, self.s.schema, self.s.cfg, syntax(q), e))
        for q in (
            "SELECT CAST(t.a AS INT /*x*/) FROM t",
            "SELECT 'CAST(a AS INT)'",
            "SELECT CAST(t.a+1 AS INT) FROM t",
            "SELECT CAST(t.a AS INT(4)) FROM t",
            "SELECT CAST(t.a AS INT), CAST(t.b AS VARCHAR) FROM t",
            "SELECT CAST(t.a AS INT) FROM t; SELECT 1",
        ):
            self.assertFalse(self.issue(q, syntax(q)), q)
        self.assertFalse(self.issue(CAST, syntax(CAST), cfg=load_dialect_config("mysql")))
        cfg = copy.deepcopy(self.s.cfg)
        cfg.type_casts["UNSIGNED"]["substitute_for"] = ["INT"]
        self.assertFalse(self.issue(CAST, syntax(CAST), cfg=cfg))

    def test_json_operand_and_path(self):
        for name, arg, rest in (
            ("JSON_TYPE", "t.c", ""),
            ("JSON_LENGTH", "a", ""),
            ("JSON_DEPTH", "1", ""),
            ("JSON_EXTRACT", "t.b", ", '$'"),
        ):
            q = f"SELECT {name}({arg}{rest}) FROM t WHERE t.a > 0"
            loop, ctx, picker, _ = self.s.run_query(q, bad_type(name.lower()))
            self.assertEqual(ctx.current_sql, q.replace(f"({arg}", f"(CAST({arg} AS JSON)"))
            self.assertEqual((loop.audit["accepted"], picker.calls), (1, []))

    def test_no_cast_permission_for_unresolved_or_wrong_site(self):
        for arg in ("x.c", "t.x", "NULL", "'1'", "?", "t.c * 5", "t.c, '$'", "'$.a',t.c"):
            q = f"SELECT JSON_TYPE({arg}) FROM t"
            self.assertFalse(self.issue(q, bad_type()), q)
        for expr in (
            "db.JSON_TYPE(t.a)",
            "`JSON_TYPE`(t.a)",
            "JSON_TYPE(t.a), JSON_TYPE(t.b)",
            "JSON_TYPE(t.a), db.JSON_TYPE(t.c)",
            "JSON_LENGTH(t.a)",
            "JSON_TYPE/*x*/(t.c)",
        ):
            self.assertFalse(self.issue("SELECT " + expr + " FROM t", bad_type()), expr)
        q = "SELECT JSON_TYPE(t.a) FROM t"
        self.s.schema.types["t", "a"] = "varchar"
        self.assertFalse(self.issue(q, bad_type()))

    def test_failed_typed_proposal_cannot_widen_its_scope(self):
        loop, ctx, picker, _ = self.s.run_query(
            CAST, syntax(CAST), output=(None, "1054 (42S22): bad")
        )
        self.assertEqual((ctx.current_sql, loop.audit["attempts"], picker.calls), (CAST, 1, []))
        self.assertEqual(loop.audit["stop"], "function_edit_rejected")
        self.assertFalse(loop.monitor.resolved)

    def test_direct_call_needs_a_fresh_receipt_in_this_session(self):
        db = Mock()
        for observed in (None, "No result returned", "3024 timeout", "1054", syntax(CAST)):
            db.reset_mock()
            db.execute.side_effect = lambda sql: (
                (None, observed) if sql == CAST and observed else ([(1,)], None)
            )
            picker = fixture.Picker()
            loop = RepairOrchestrator(db, "mysql", llm_client=picker, dialect_config=self.s.cfg)
            ctx = RepairContext("test", CAST, "test", self.s.schema)
            loop.repair(ctx)
            expected = observed == syntax(CAST)
            self.assertEqual(
                ctx.current_sql, CAST.replace("AS INT)", "AS SIGNED)") if expected else CAST
            )
            self.assertEqual(loop.audit["accepted"], int(expected))
            self.assertEqual(db.execute.call_args_list[0].args, (CAST,))
            self.assertFalse(picker.calls)

    def test_flat_and_grouped_scalar(self):
        for q in (FLAT, FREE, FREE.replace("t.a+SUM", "t.a+t.a+SUM")):
            rule, draft = self.lift(q)
            self.assertEqual(rule, "derived_metric")
            self.assertIn(q[q.index("FROM t") :], draft)
            self.assertFalse(self.s.errors(draft))
            self.assertFalse(self.check(q, draft, rule, flat=q == FLAT))
            loop, ctx, picker, _ = self.s.run_query(q, NESTED)
            self.assertEqual(
                (ctx.current_sql, loop.audit["attempts"], picker.calls), (draft, 1, [])
            )
            self.assertEqual(loop.audit["events"][0]["proposal"], rule)

    def test_full_reconstruction_required(self):
        for q in (FREE, FLAT):
            rule, out = self.lift(q)
            for bad in (
                out.replace("WHERE t.b > 0 ", ""),
                out.replace("AVG(", "SUM("),
                out.replace("GROUP BY t.a", "GROUP BY t.b"),
                out.replace(" AS n ", " AS x "),
                out.replace("_pf_group_value", "v", 1),
                out.replace("_pf_groups", "other"),
            ):
                self.assertNotEqual(out, bad)
                self.assertTrue(self.check(q, bad, rule, flat=q == FLAT))
            self.assertTrue(self.check(q, out, rule, terminal=False))
            es = self.s.errors(q)
            es[0].target = "unrelated"
            self.assertTrue(self.check(q, out, rule, es))
        self.assertTrue(self.check(FREE, out, rule))

    def test_repeated_independent_scalars_and_collision(self):
        q = f"SELECT {BLOCK} AS _pf_groups, {BLOCK} * 1.5 AS m"
        rule, text = self.lift(q)
        self.assertEqual(text.count("AS `_pf_groups_1`"), 2)
        self.assertEqual(text.count("GROUP BY t.a"), 2)
        self.assertFalse(self.check(q, text, rule))
        self.assertEqual(self.s.run_query(q, NESTED)[1].current_sql, text)
        self.assertIsNone(self.lift(q.replace("FROM t", "FROM t WHERE t.a=u.amount", 1)))

    def test_no_new_group_keys_or_other_consumers(self):
        for q in (
            FREE.replace("t.a+", "t.b+"),
            FREE.replace("GROUP BY t.a", "GROUP BY 1"),
            FREE.replace("GROUP BY t.a", "GROUP BY t.a WITH ROLLUP"),
            FLAT + " HAVING t.a>0",
            FLAT + " LIMIT 1",
            FLAT.replace(" AS n", ""),
            FLAT.replace("t.b)", "RAND())"),
            FLAT.replace("t.b)", "SUM(t.b))"),
            FLAT + " /*hint*/",
            "SELECT * FROM " + BLOCK + " AS z",
            "SELECT u.amount FROM u WHERE u.amount IN " + BLOCK,
            "SELECT AVG(SUM(t.b)) AS x FROM t",
        ):
            self.assertIsNone(self.lift(q), q)
        self.assertFalse(self.lift(FLAT, load_dialect_config("mysql")))

    def test_old_routes_have_priority_and_receipts_remain_mandatory(self):
        self.assertEqual(self.lift(f"SELECT {BLOCK} AS n")[0], "metric_scalar")
        for code in ("1054", "3024 timeout", "No result returned", None):
            loop, ctx, _, _ = self.s.run_query(FLAT, code, max_candidates_per_state=1)
            self.assertEqual(ctx.current_sql, FLAT)
            self.assertFalse(
                any(e.get("proposal") == "derived_metric" for e in loop.audit["events"])
            )
        loop, ctx, _, _ = self.s.run_query(
            FLAT, NESTED, output=(None, "1055"), max_candidates_per_state=1
        )
        self.assertEqual(ctx.current_sql, FLAT)
        self.assertFalse(loop.monitor.resolved)
        self.assertIsNone(loop._role_grant)
