"""Regression cases extracted from the executable CTE and loop models."""

import io
import unittest
from contextlib import redirect_stdout
from copy import deepcopy
from unittest.mock import Mock

from postsqlfix.api.validator_api import get_schema, verified_output
from postsqlfix.diagnostics.dialect.loader import load_dialect_config
from postsqlfix.repair.frame import check_frame
from postsqlfix.repair.repair_context import RepairContext
from postsqlfix.repair.repair_orchestrator import RepairOrchestrator
from postsqlfix.temporal.identity import violation_key
from postsqlfix.validation.bindings import scope_sources
from postsqlfix.validation.mysql_exports import inspect_exports, parse_interfaces
from postsqlfix.validation.validator import HierarchicalValidator


class NestedContracts(unittest.TestCase):
    def setUp(self):
        self.schema = get_schema(
            dict(
                tables=["t", "u"],
                columns={"t": ["a", "b"], "u": ["a", "c"]},
                lower_case_table_names=1,
                primary_keys={},
                foreign_keys=[],
            )
        )
        self.v = HierarchicalValidator(self.schema, "mysql")

    def errors(self, sql):
        return self.v.validate_sql(sql).errors

    def kinds(self, sql):
        return {e.error_type for e in self.errors(sql)}

    def frame(self, old, new):
        return check_frame(
            old, new, "mysql", self.errors(old), allow_restructure=True, certified_lift=False
        )

    def test_width_and_visibility(self):
        sql = "WITH c AS (SELECT * FROM t), d(x) AS (SELECT c.* FROM c) SELECT x FROM d"
        self.assertEqual(self.kinds(sql), {"CTE_COLUMN_ALIAS_MISMATCH"})
        self.assertFalse(self.frame(sql, sql.replace("d(x)", "d(x,y)")))
        self.assertTrue(self.frame(sql, sql.replace("d(x)", "d(y,x)")))
        self.assertTrue(
            self.frame(sql, sql.replace("d(x)", "d(x,y)").replace("SELECT x", "SELECT 1"))
        )
        self.assertFalse(self.kinds(sql.replace("d(x)", "d(x,y)")))
        self.assertIn(
            "DERIVED_COLUMN_ALIAS_MISMATCH", self.kinds("SELECT x FROM (SELECT t.* FROM t) s(x)")
        )

    def test_left_branch_names_and_distinct_set_obligations(self):
        q = "WITH c(x,y,z) AS (SELECT t.* FROM t UNION ALL SELECT a FROM u) SELECT x FROM c"
        self.assertEqual(self.kinds(q), {"CTE_COLUMN_ALIAS_MISMATCH", "SET_ARITY_MISMATCH"})
        self.assertIn(
            "COLUMN_NOT_FOUND",
            self.kinds(
                "WITH c AS (SELECT t.* FROM t UNION ALL SELECT u.* FROM u) SELECT c.c FROM c"
            ),
        )
        self.assertFalse(
            self.kinds(
                "WITH c AS (SELECT t.* FROM t UNION ALL SELECT u.* FROM u) SELECT c.b FROM c"
            )
        )

    def test_star_coalescing_and_missing_using_keys(self):
        q = "WITH c AS (SELECT * FROM t JOIN u USING(a)) SELECT * FROM c"
        self.assertFalse(self.errors(q))
        self.assertIn(
            "DUPLICATE_EXPORT", self.kinds(q.replace("SELECT * FROM t", "SELECT t.*,u.* FROM t"))
        )
        self.assertIn("MYSQL_USING_KEY", self.kinds(q.replace("USING(a)", "USING(c)")))
        self.assertFalse(self.errors("SELECT a FROM t NATURAL JOIN u"))
        self.assertFalse(self.errors("SELECT a FROM t JOIN u USING (a,a)"))
        self.assertIn("COLUMN_AMBIGUOUS", self.kinds("SELECT a FROM t JOIN u ON t.b=u.c"))

    def test_catalog_output_order_is_not_sorted(self):
        self.schema.column_order["t"] = ("b", "a")
        tree = parse_interfaces("WITH c AS (SELECT t.* FROM t) SELECT * FROM c")
        scopes, _ = scope_sources(tree, 1)
        self.assertFalse(inspect_exports(scopes, self.schema))
        self.assertEqual(scopes.exports[next(iter(scopes))], ["b", "a"])

    def test_correlated_consumer_is_not_a_producer_scope(self):
        ok = "SELECT * FROM t x WHERE EXISTS (WITH c AS (SELECT x.b) SELECT * FROM c, u AS x)"
        self.assertFalse(self.errors(ok))
        self.assertIn("TABLE_NOT_IN_FROM", self.kinds(ok.replace("t x", "t z")))
        self.assertIn("COLUMN_NOT_FOUND", self.kinds(ok.replace("x.b", "x.c")))
        self.assertFalse(self.errors(ok.replace("SELECT x.b", "SELECT x.c FROM u x")))
        bad = "SELECT 1 FROM t x WHERE EXISTS (SELECT * FROM u y JOIN (SELECT y.a) k ON 1=1)"
        self.assertIn("TABLE_NOT_IN_FROM", self.kinds(bad))
        self.assertFalse(self.errors(bad.replace("JOIN (", "JOIN LATERAL (")))
        self.assertFalse(self.errors(bad.replace("y.a", "x.b")))

    def test_cte_shadowing_and_visibility(self):
        self.assertFalse(self.errors("WITH t AS (SELECT a FROM t) SELECT * FROM t"))
        self.assertFalse(
            self.errors(
                "WITH c AS (SELECT a FROM t), d AS (WITH C AS "
                "(SELECT c.a AS x FROM c) SELECT x FROM c) SELECT D.x FROM D"
            )
        )
        self.assertIn(
            "TABLE_NOT_FOUND",
            self.kinds(
                "WITH before_q AS (SELECT * FROM later_q),later_q AS (SELECT * FROM t) SELECT * FROM before_q"
            ),
        )
        self.assertIn(
            "COLUMN_NOT_FOUND",
            self.kinds(
                "WITH q AS (SELECT b FROM t) SELECT * FROM q WHERE EXISTS "
                "(WITH q AS (SELECT c FROM u) SELECT q.b FROM q)"
            ),
        )

    def test_expression_names_and_arity(self):
        self.assertFalse(self.errors("WITH c AS (SELECT 1+1,1 + 1) SELECT `1+1` FROM c"))
        self.assertIn(
            "DUPLICATE_EXPORT",
            self.kinds("WITH c AS (SELECT SUM(a),sum(a) FROM t) SELECT * FROM c"),
        )
        self.assertFalse(
            self.errors(
                "WITH c AS (SELECT COUNT(*),MAX(a) FROM t), "
                "d(q,r) AS (SELECT c.* FROM c) SELECT d.r FROM d"
            )
        )
        self.assertFalse(self.errors("WITH c AS (SELECT SUM(a), SUM( a ) FROM t) SELECT * FROM c"))

    def test_rename_requires_one_remaining_binder_and_no_capture(self):
        q = (
            "SELECT x.a FROM t x WHERE EXISTS (SELECT 1 FROM t x JOIN u x "
            "ON x.a=x.a WHERE EXISTS(SELECT x.a))"
        )
        self.assertTrue(
            self.frame(q, q.replace("t x JOIN u x ON x.a=x.a", "t y JOIN u z ON y.a=z.a"))
        )
        legal = q.replace("JOIN u x ON x.a=x.a", "JOIN u y ON x.a=y.a")
        self.assertFalse(self.frame(q, legal))
        self.assertFalse(self.frame(q, legal.replace("EXISTS(SELECT x.a", "EXISTS(SELECT y.a")))

    def test_padding_preserves_recursive_anchor_and_termination(self):
        q = (
            "WITH RECURSIVE c(n) AS (SELECT 1 UNION ALL SELECT n+1,NULL FROM c WHERE n<5) "
            "SELECT n FROM c"
        )
        fixed = q.replace(",NULL", "")
        self.assertFalse(self.frame(q, fixed))
        for proposal in (
            fixed.replace("SELECT 1", "SELECT 9"),
            fixed.replace("n<5", "n<6"),
            fixed.replace("SELECT n FROM", "SELECT 99 FROM"),
            fixed.replace(" ALL", ""),
            q.replace("SELECT 1", "SELECT 1,NULL"),
        ):
            self.assertTrue(self.frame(q, proposal))
        self.assertTrue(self.frame(q.replace("n+1,NULL", "NULL,n+1"), fixed))

    def test_binding_replacements_uniform_in_one_block(self):
        q = "WITH x AS (SELECT t.bad AS v FROM t WHERE t.bad>0) SELECT v FROM x"
        self.assertFalse(self.frame(q, q.replace("t.bad", "t.b")))
        self.assertTrue(self.frame(q, q.replace("t.bad", "t.b", 1).replace("t.bad", "t.a")))
        other = (
            "WITH x AS (SELECT t.bad AS v FROM t), y AS (SELECT t.bad AS u FROM t) "
            "SELECT v,u FROM x,y"
        )
        self.assertFalse(
            self.frame(other, other.replace("t.bad", "t.b", 1).replace("t.bad", "t.a"))
        )

    def test_group_preservation_and_distinct_alias_roles(self):
        q = "WITH s AS (SELECT b,COUNT(*) AS n FROM t GROUP BY a) SELECT * FROM s"
        self.assertFalse(self.frame(q, q.replace("BY a", "BY b,a")))
        for keys in ("b", "a,b,b", "a,b WITH ROLLUP", "a,b,RAND()"):
            self.assertTrue(self.frame(q, q.replace("BY a", "BY " + keys)))
        x = "SELECT tt.a,uu.a FROM t tt JOIN u uu ON uu.c=tt.a GROUP BY tt.a"
        self.assertEqual(self.kinds(x), {"GROUP_BY_INCONSISTENCY"})
        self.assertFalse(self.kinds(x + ",uu.a"))
        self.assertFalse(self.kinds(x.replace("uu.c", "uu.a")))
        self.assertFalse(self.kinds(x.replace("JOIN", "LEFT JOIN") + ",uu.a"))
        self.assertFalse(
            self.kinds("WITH c AS (SELECT b FROM t) SELECT dd.b FROM c dd GROUP BY dd.b")
        )

    def test_two_nested_headers_are_distinct_across_steps(self):
        q = (
            "WITH z AS (WITH c(a,b,extra) AS (SELECT t.* FROM t) SELECT a FROM c),"
            "w AS (WITH c(a,b,extra) AS (SELECT t.* FROM t) SELECT b FROM c) "
            "SELECT z.a,w.b FROM z JOIN w ON z.a=w.b"
        )
        keys = {violation_key(e) for e in self.errors(q)}
        self.assertEqual(len(keys), 2)
        for budget in (1, 2):
            db, client = Mock(), Mock()
            db.execute.side_effect = [(None, "1353"), ([(2, 2)], None)]
            ctx = RepairContext(
                "join", q, "db", self.schema, dialect="mysql", execution_error="1353"
            )
            loop = RepairOrchestrator(
                db, "mysql", llm_client=client, k_max=budget, max_candidates_per_state=1
            )
            with redirect_stdout(io.StringIO()):
                loop.repair(ctx)
            self.assertEqual(loop.audit["accepted"], budget)
            self.assertEqual(len(loop.monitor.resolved), budget)
            self.assertEqual(ctx.current_sql, q.replace(",extra", "", budget))
            self.assertEqual(
                verified_output(q, "1353", ctx.current_sql, loop, db)[0],
                q if budget == 1 else q.replace(",extra", ""),
            )
            client.fix_sql.assert_not_called()

    def test_header_trimming_is_configurable(self):
        q = "WITH c(x,y) AS (SELECT a FROM t) SELECT c.x FROM c"
        cfg = deepcopy(self.v.dialect_config)
        cfg.structural_rules["trim_cte_column_list"] = False
        v = HierarchicalValidator(self.schema, "mysql", dialect_config=cfg)
        issues = v.validate_sql(q).errors
        self.assertEqual(len(issues), 1)
        self.assertIsNone(issues[0].context["header_cut"])

    def test_only_missing_sources_and_bound_qualifiers_can_move(self):
        old = "SELECT bad.a FROM bad WHERE EXISTS (SELECT 1 FROM u s WHERE s.c=bad.a)"
        good = old.replace("bad", "t")
        self.assertFalse(self.frame(old, good))
        self.assertFalse(self.frame(old, old.replace("FROM bad", "FROM t AS bad")))
        self.assertTrue(self.frame(old, good.replace("s.c=t.a", "s.c=bad.a")))
        self.assertTrue(self.frame(old, good.replace("SELECT t.a", "SELECT 7")))
        self.assertTrue(self.frame(old, good.replace("s.c=t.a", "s.c=t.b")))
        # Changing bad to t would capture the free t in another clause.
        self.assertTrue(self.frame(old.replace("SELECT bad.a", "SELECT t.a"), good))
        self.assertTrue(
            self.frame(
                old.replace("u s", "u t").replace("s.c", "t.c"),
                good.replace("u s", "u t").replace("s.c", "t.c"),
            )
        )
        declared = "WITH t AS (SELECT a FROM u) SELECT a FROM bad"
        self.assertTrue(self.frame(declared, declared.replace("bad", "t")))
        self.assertTrue(self.frame(old, old.replace("bad", "unknown")))
        self.assertFalse(self.frame(old, old.replace("bad", "T")))

    def test_missing_join_repaired_only_after_out_of_scope_candidate_rejected(self):
        q = "WITH s AS (SELECT x.b FROM t x LEFT JOIN bad y ON x.a=y.a) SELECT b FROM s"
        fixed = q.replace("bad", "u")
        db, client = Mock(), Mock()
        db.execute.return_value = ([(1,)], None)
        client.fix_sql.side_effect = [fixed.replace("SELECT b FROM s", "SELECT 7 FROM s"), fixed]
        loop = RepairOrchestrator(db, "mysql", llm_client=client, k_max=2)
        ctx = RepairContext("Q", q, "db", self.schema, execution_error="1146")
        with redirect_stdout(io.StringIO()):
            loop.repair(ctx)
        self.assertEqual([e["accepted"] for e in loop.audit["events"]], [False, True])
        self.assertEqual([s.sql for s in loop.monitor.steps], [q, fixed])
        self.assertEqual(len(loop.monitor.resolved), 1)
        self.assertEqual(verified_output(q, "1146", fixed, loop, db), (fixed, None))
        self.assertEqual(verified_output(q + " ", "1146", fixed, loop, db), (q + " ", "1146"))
        self.assertEqual(verified_output(q, "1146", fixed, loop, Mock()), (q, "1146"))
        self.assertEqual(verified_output(q, "timeout", fixed, loop, db), (q, "timeout"))
        db.execute.assert_called_once_with(fixed)

    def test_lateral_uses_only_preceding_sources(self):
        q = "SELECT z.* FROM t x JOIN LATERAL (SELECT (SELECT y.c) AS v) z ON 1 JOIN u y ON x.b=y.c"
        errors = self.errors(q)
        self.assertEqual([e.error_type for e in errors], ["TABLE_NOT_IN_FROM"])
        self.assertEqual(errors[0].candidates, ["x"])
        self.assertFalse(self.errors(q.replace("SELECT y.c", "SELECT x.b")))
        self.assertFalse(self.errors(q.replace("SELECT y.c", "SELECT y.c FROM u y LIMIT 1")))
        self.assertIn("TABLE_NOT_IN_FROM", self.kinds(q.replace("(SELECT y.c) AS v", "x.*")))
        self.assertIn(
            "DERIVED_COLUMN_ALIAS_MISMATCH",
            self.kinds("SELECT z.* FROM t x JOIN LATERAL (SELECT x.a,x.b) z(v) ON 1"),
        )
        self.assertIn(
            "DUPLICATE_EXPORT",
            self.kinds("SELECT z.* FROM t x JOIN LATERAL (SELECT x.a,x.b AS a) z ON 1"),
        )

    def test_partial_catalog_keeps_known_source_identity_through_self_join(self):
        q = "WITH s AS (SELECT x.zz AS v FROM bad y JOIN t x ON x.a=y.a) SELECT v FROM s"
        partial = q.replace("bad", "t")
        fixed = partial.replace("x.zz", "x.b")
        first = self.errors(q)
        self.assertEqual([e.error_type for e in first], ["TABLE_NOT_FOUND", "COLUMN_NOT_FOUND"])
        self.assertEqual(violation_key(first[1]), violation_key(self.errors(partial)[0]))
        self.assertTrue(first[1].context["diagnostic_only"])
        self.assertTrue(self.frame(q, fixed))
        db, client = Mock(), Mock()
        db.execute.side_effect = [(None, "1054"), ([(2,)], None)]
        client.fix_sql.side_effect = [partial, fixed]
        loop = RepairOrchestrator(db, "mysql", llm_client=client, k_max=2)
        ctx = RepairContext("Q", q, "db", self.schema, execution_error="1146")
        with redirect_stdout(io.StringIO()):
            loop.repair(ctx)
        self.assertEqual([len(step.error_objects) for step in loop.monitor.steps], [2, 1, 0])
        self.assertEqual(set(loop.monitor.resolved), set(map(violation_key, first)))
        self.assertEqual(verified_output(q, "1146", fixed, loop, db), (fixed, None))
        self.assertEqual(db.execute.call_count, 2)
        for ref in ("zz", "y.zz"):
            self.assertEqual(self.kinds(q.replace("x.zz", ref)), {"TABLE_NOT_FOUND"})

    def test_recursive_members_share_the_anchor_interface(self):
        q = (
            "WITH RECURSIVE q AS (SELECT 1 AS a,2 AS b UNION ALL SELECT q.* FROM q WHERE FALSE "
            "UNION ALL SELECT q.a+2,q.b FROM q WHERE FALSE) SELECT * FROM q"
        )
        self.assertFalse(self.errors(q))
        self.assertEqual(self.kinds(q.replace("q.*", "q.*,NULL")), {"SET_ARITY_MISMATCH"})
        self.assertEqual(
            self.kinds(q.replace("q.a+2,q.b FROM q", "2,2")), {"MYSQL_RECURSIVE_ANCHOR"}
        )
        self.assertEqual(
            self.kinds(q.replace("q.a+2,q.b FROM q", "q.a,q.b FROM q JOIN q r ON q.b=r.b")),
            {"MYSQL_RECURSIVE_REFERENCE"},
        )
        self.assertEqual(
            self.kinds(q.replace("UNION ALL", "UNION DISTINCT", 1)), {"MYSQL_RECURSIVE_MODE"}
        )
        self.assertEqual(self.kinds(q.replace("q.a+2", "MAX(q.a)")), {"MYSQL_RECURSIVE_AGGREGATE"})
        self.assertEqual(
            self.kinds("WITH RECURSIVE q(a) AS (SELECT a FROM q) SELECT * FROM q"),
            {"MYSQL_RECURSIVE_UNION"},
        )
        self.assertFalse(self.kinds("WITH q AS (SELECT a FROM t) SELECT * FROM q"))

    def test_correlated_grouping_has_one_owner_and_no_edit_right(self):
        self.schema.grouping_keys = {"t": [], "u": []}
        cfg = load_dialect_config("mysql", profile="beaver")
        self.v = HierarchicalValidator(self.schema, "mysql", dialect_config=cfg)
        witness = "EXISTS (SELECT 1 FROM u y WHERE EXISTS (SELECT 1 FROM u z WHERE z.c=x.b))"
        q = f"SELECT x.a,{witness} FROM t x GROUP BY x.a"
        self.assertEqual(self.kinds(q), {"MYSQL_GROUP_INPUT"})
        self.assertTrue(self.frame(q, q + ",x.b"))
        self.assertFalse(self.errors(q.replace("x.b", "x.a")))
        self.assertFalse(self.errors(q.replace("u y", "t x")))
        self.assertFalse(
            self.errors(q.replace(witness, f"SUM(CASE WHEN {witness} THEN 1 ELSE 0 END)"))
        )
        self.assertFalse(self.errors(f"SELECT x.a FROM t x WHERE {witness} GROUP BY x.a"))
        self.assertFalse(
            self.errors(
                "SELECT x.a FROM t x GROUP BY x.a ORDER BY (SELECT MAX(y.c) FROM u y WHERE y.c=x.a)"
            )
        )
        self.assertFalse(self.errors("WITH dead AS (SELECT x.b,COUNT(*) FROM t x) SELECT 1"))
        self.assertFalse(self.errors("SELECT MAX(b) FROM t ORDER BY a LIMIT 1 OFFSET 1"))
        self.assertIn("MYSQL_GROUP_INPUT", self.kinds("SELECT MAX(b) FROM t GROUP BY b ORDER BY a"))
        self.assertIn("MYSQL_GROUP_INPUT", self.kinds("SELECT MAX(b),a FROM t ORDER BY a"))

    def test_left_join_dependency_is_directional(self):
        self.schema.primary_keys = {"t": {"a"}, "u": {"a"}}
        q = "SELECT x.b,y.c,COUNT(*) FROM t x LEFT JOIN u y ON y.a=x.a GROUP BY x.a"
        self.assertFalse(self.errors(q))
        self.assertEqual(self.kinds(q.replace("BY x.a", "BY y.a")), {"GROUP_BY_INCONSISTENCY"})
        self.assertFalse(self.errors(q.replace("y.a=x.a", "x.a=y.a AND x.b=1")))
        self.assertFalse(self.errors("SELECT y.a FROM t x LEFT JOIN u y ON y.a=y.c GROUP BY y.c"))
        self.schema.primary_keys.pop("u")
        self.schema.grouping_keys = {"u": [{"a", "c"}]}
        self.assertFalse(self.errors(q.replace("y.a=x.a", "x.a=y.a AND x.b=y.c")))
        self.schema.primary_keys.clear()
        self.assertFalse(self.errors(q.replace("x.b,y.c", "y.a")))
        self.assertTrue(
            self.errors(q.replace("x.b,y.c", "y.a").replace("y.a=x.a", "y.a=x.a AND x.b=1"))
        )
        self.assertTrue(self.errors("SELECT x.b AS a, COUNT(*) FROM t x GROUP BY a"))
        self.assertFalse(self.errors("SELECT x.b AS v, COUNT(*) FROM t x GROUP BY v"))
