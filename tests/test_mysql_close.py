"""Regression tests for opt-in, atomic MySQL repairs on failed final states."""

import unittest
from dataclasses import replace
from unittest.mock import Mock

from postsqlfix.analysis.mysql_lookup import LookupEdge, render_plan
from postsqlfix.core.cqs import FormalSchema
from postsqlfix.core.sql_parser import SQLParser, parse_mysql_query
from postsqlfix.diagnostics.dialect.loader import load_dialect_config
from postsqlfix.repair.feedback import EMPTY
from postsqlfix.repair.frame import check_frame
from postsqlfix.repair.mysql_close import choice_prompt, final_plans
from postsqlfix.repair.mysql_window import _outputs_match
from postsqlfix.repair.repair_context import RepairContext
from postsqlfix.repair.repair_orchestrator import RepairOrchestrator
from postsqlfix.validation.validator import HierarchicalValidator


class Picker:
    structured_choices = True

    def __init__(self, choice=1):
        self.calls = []
        self.choice = choice

    def choose_lookup(self, prompt, temperature, *, option_count):
        self.calls.append(("choice", option_count, prompt))
        return self.choice

    def fix_sql(self, *args, **kwargs):
        self.calls.append(("sql",))
        return "give up"


GROUP = "SELECT t.a, SUM(t.c) AS x FROM t"
LOOKUP = "SELECT z.amount FROM t"
BOTH = "SELECT t.amount, SUM(t.c) AS x FROM t"
NESTED = "SELECT t.a, AVG(SUM(t.b) OVER (PARTITION BY t.a)) OVER () AS x FROM t"
FILTER = (
    "SELECT t.a, t.a, ROW_NUMBER() OVER (ORDER BY t.a) AS rn FROM t "
    "WHERE t.b>0 AND ROW_NUMBER() OVER (ORDER BY t.a)<=3 ORDER BY rn LIMIT 3"
)


class MySQLClosingTest(unittest.TestCase):
    def setUp(self):
        cols = {
            "t": {"a", "b", "c", "u_key", "v_key"},
            "u": {"amount", "u_key"},
            "v": {"amount", "v_key"},
        }
        self.schema = FormalSchema(
            set(cols),
            cols,
            {},
            [],
            {(t, c): "int" for t in cols for c in cols[t]},
            grouping_keys={k: () for k in cols},
            lookup_edges=(
                LookupEdge("t", "u_key", "u", "u_key", 8, 10, 9),
                LookupEdge("t", "v_key", "v", "v_key", 9, 10, 10),
            ),
        )
        self.cfg = load_dialect_config("mysql", profile="beaver")
        self.validator = HierarchicalValidator(self.schema, "mysql", dialect_config=self.cfg)
        self.parser = SQLParser("mysql")
        self.analyzer = RepairOrchestrator(
            None, "mysql", dialect_config=self.cfg, llm_client=object()
        )

    def errors(self, q):
        return self.analyzer._validate_sql(q, self.parser, self.validator)["errors"]

    def plans(self, q):
        return final_plans(q, self.errors(q), self.schema, self.cfg)

    def run_query(self, q, code, output=([(1,)], None), choice=1, **kwargs):
        db = Mock()
        db.execute.side_effect = lambda s: (None, code) if s == q else output
        ctx = RepairContext("summary", q, "test", self.schema, execution_error=code)
        llm = Picker(choice)
        loop = RepairOrchestrator(db, "mysql", dialect_config=self.cfg, llm_client=llm, **kwargs)
        loop.repair(ctx)
        return loop, ctx, llm, db

    def test_config_and_committed_sites_only(self):
        q = GROUP + " GROUP BY t.a ORDER BY t.b"
        errors = self.errors(q)
        self.assertFalse(final_plans(q, errors, self.schema, load_dialect_config("mysql")))
        self.assertEqual(self.plans(q)[0].sql, q.replace("GROUP BY t.a", "GROUP BY t.a, `t`.`b`"))
        errors[0].context["group_site"] = ("t", "c")
        self.assertFalse(final_plans(q, errors, self.schema, self.cfg))
        for bad in [q + " /* hint */", GROUP + " WHERE t.b > ?", GROUP + " WHERE t.b > @threshold"]:
            self.assertFalse(self.plans(bad))

    def test_only_matching_failure_authorizes_terminal_attempt(self):
        for code in ("1054", "3024 timeout", "unexpected", EMPTY):
            with self.subTest(code=code):
                loop, ctx, llm, _ = self.run_query(GROUP, code)
                self.assertEqual(ctx.current_sql, GROUP)
                self.assertEqual(loop.audit["attempts"], 0)
                self.assertFalse(llm.calls)
        db = Mock()
        db.execute.return_value = ([(1,)], None)
        loop = RepairOrchestrator(db, "mysql", dialect_config=self.cfg, llm_client=Picker())
        ctx = RepairContext("summary", GROUP, "test", self.schema, execution_error="1140")
        loop.repair(ctx)
        self.assertEqual(ctx.current_sql, GROUP)
        self.assertEqual(loop.audit["attempts"], 0)

    def test_group_and_having(self):
        cases = [
            (GROUP, "1140", "GROUP BY `t`.`a`"),
            ("SELECT t.a FROM t GROUP BY t.a HAVING t.b>0", "1054", "t.a, `t`.`b` HAVING"),
            (
                GROUP + " WHERE t.c=(SELECT MAX(t.c) FROM t) GROUP BY t.a ORDER BY t.b",
                "1055",
                "t.a, `t`.`b` ORDER",
            ),
        ]
        for q, code, fragment in cases:
            loop, ctx, llm, _ = self.run_query(q, code)
            self.assertIn(fragment, ctx.current_sql)
            self.assertEqual(loop.audit["accepted"], 1)
            self.assertEqual(loop.monitor.steps[-1].sql, ctx.current_sql)
            self.assertEqual(loop.audit["stop"], "success")
            self.assertFalse(llm.calls)

    def test_conjunct_only(self):
        src = "SELECT t.b FROM t WHERE t.a>2 AND SUM(t.c)>4 GROUP BY t.b HAVING COUNT(*)>0"
        (fixed,) = self.plans(src)
        self.assertEqual(
            fixed.sql,
            "SELECT t.b FROM t WHERE t.a > 2 GROUP BY t.b HAVING COUNT(*) > 0 AND SUM(t.c) > 4",
        )
        self.assertFalse(self.plans(src.replace(" AND ", " OR ")))
        self.assertFalse(self.plans(src.replace("SUM(t.c)>4", "SUM(t.c)>t.b")))

    def test_window_target_only(self):
        for sql, output in [
            (
                "SELECT t.a, STDDEV(SUM(t.c)) AS x FROM t GROUP BY t.a",
                "STDDEV(SUM(t.c)) OVER () AS x",
            ),
            ("SELECT EXP(AVG(t.a)) OVER () AS x FROM t", "EXP(AVG(t.a) OVER ()) AS x"),
            # AVG belongs to the window. The other columns need no GROUP BY.
            (
                "SELECT t.b, EXP(AVG(t.a)) OVER (PARTITION BY t.b) AS x FROM t",
                "EXP(AVG(t.a) OVER (PARTITION BY t.b)) AS x",
            ),
        ]:
            (plan,) = self.plans(sql)
            self.assertIn(output, plan.sql)
            self.assertFalse(self.errors(plan.sql))
        self.assertFalse(self.plans("SELECT SUM(AVG(t.c)) AS x FROM t GROUP BY t.a"))

    def test_window_projection_slots(self):
        (fixed,) = self.plans(FILTER)
        self.assertIn("WHERE t.b > 0", fixed.sql)
        self.assertEqual(fixed.sql.count("ROW_NUMBER()"), 1)
        self.assertTrue(fixed.sql.endswith("ORDER BY `_psf`.`_v1` LIMIT 3"))
        q, out = parse_mysql_query(FILTER), parse_mysql_query(fixed.sql)
        self.assertTrue(_outputs_match(q, out))
        self.assertEqual([s.alias for s in out.expressions], ["a", "a", "rn"])
        for attack in [
            fixed.sql.replace("_v0", "_v1", 1),
            fixed.sql.replace("AS `a`", "AS `b`", 1),
            fixed.sql.replace("_v0", "_v100", 1),
        ]:
            self.assertFalse(_outputs_match(q, parse_mysql_query(attack)))

    def test_window_placement_and_cte(self):
        for q, code in [
            (NESTED, "3593"),
            (NESTED, "3595"),
            ("WITH c AS (" + NESTED + ") SELECT c.a, c.x FROM c", "3593"),
            ("SELECT t.a, ROW_NUMBER() OVER (ORDER BY t.b) AS rn FROM t HAVING rn<4", "3594"),
        ]:
            loop, ctx, llm, _ = self.run_query(q, code)
            self.assertIn("_psf", ctx.current_sql)
            self.assertEqual(loop.audit["attempts"], 1)
            self.assertFalse(llm.calls)
        for bad in [
            FILTER.replace(" AND ", " OR "),
            FILTER.replace("t.a, t.a", "t.*"),
            FILTER.replace("t.a, t.a", "DISTINCT t.a"),
            FILTER.replace("LIMIT 3", "LIMIT ?"),
            NESTED.replace("SUM(t.b)", "SUM(AVG(t.b) OVER ())"),
        ]:
            self.assertFalse(self.plans(bad), bad)

    def test_reconstructed_frame(self):
        for sql in [FILTER, LOOKUP, GROUP, BOTH]:
            p = self.plans(sql)[0]

            def rejected(q, terminal=True):
                return check_frame(
                    sql,
                    q,
                    "mysql",
                    self.errors(sql),
                    allow_restructure=True,
                    certified_lift=False,
                    terminal=terminal,
                    schema=self.schema,
                    closing=(p.rule, self.cfg),
                )

            self.assertFalse(rejected(p.sql))
            self.assertTrue(rejected(p.sql, terminal=False))
            self.assertTrue(rejected(p.sql + " LIMIT 0"))
            self.assertTrue(rejected(p.sql.replace("SELECT", "SELECT DISTINCT", 1)))

    def test_invisible_or_unprofiled_role(self):
        plans = self.plans(LOOKUP)
        self.assertEqual(len(plans), 2)
        self.assertTrue(all(p.lookup.preserves_names() for p in plans))
        for bad in [
            "SELECT z.amount FROM t a JOIN t b ON a.a=b.a",
            "SELECT t.a FROM t JOIN t b ON z.amount=b.a",
            "SELECT *, z.amount FROM t",
            "SELECT z.amount FROM t WHERE EXISTS (SELECT 1 FROM t s WHERE u.amount=v.amount)",
            "SELECT z.amount FROM t WHERE EXISTS (SELECT 1 FROM t s WHERE amount=s.a)",
        ]:
            self.assertFalse(self.plans(bad), bad)
        self.schema.lookup_edges = tuple(
            replace(e, nonnull_rows=0) for e in self.schema.lookup_edges
        )
        self.assertFalse(self.plans(LOOKUP))

    def test_nested_qualifier_independent_of_outer_lookup(self):
        self.schema.lookup_edges = self.schema.lookup_edges[:1]
        q = "SELECT t.amount FROM t WHERE EXISTS(SELECT 1 FROM u WHERE u.u_key=t.u_key)"
        (plan,) = self.plans(q)
        self.assertIn("LEFT JOIN `u`", plan.sql)
        self.assertTrue(plan.sql.endswith(q[q.index(" WHERE") :]))
        self.assertFalse(self.plans(q.replace("FROM u WHERE", "FROM t other WHERE")))

    def test_lookup_and_group_commit_together(self):
        errors = self.errors(BOTH)
        plans = self.plans(BOTH)
        self.assertEqual(len(plans), 2)
        self.assertIn("split groups", choice_prompt(plans, BOTH, "total"))
        for plan in plans:
            half = render_plan(BOTH, plan.lookup)
            self.assertTrue(self.errors(half))
            self.assertFalse(self.errors(plan.sql))
            self.assertTrue(
                check_frame(
                    BOTH,
                    half,
                    "mysql",
                    errors,
                    allow_restructure=True,
                    certified_lift=False,
                    terminal=True,
                    schema=self.schema,
                    closing=(plan.rule, self.cfg),
                )
            )
        self.schema.lookup_edges = ()
        self.assertFalse(final_plans(BOTH, errors, self.schema, self.cfg))

    def test_prior_abstention_is_charged(self):
        loop, ctx, llm, _ = self.run_query(LOOKUP, "1054", k_max=2)
        self.assertEqual([c[0] for c in llm.calls], ["sql", "choice"])
        self.assertEqual(ctx.current_sql, self.plans(LOOKUP)[0].sql)
        self.assertEqual([e["attempt"] for e in loop.audit["events"]], [1, 2])
        self.assertEqual(len(loop.monitor.steps), 2)
        for kw in [dict(k_max=1), dict(max_candidates_per_state=1)]:
            loop, ctx, llm, _ = self.run_query(LOOKUP, "1054", **kw)
            self.assertEqual(len(llm.calls), 1)
            self.assertEqual(ctx.current_sql, LOOKUP)
            self.assertEqual(loop.audit["attempts"], 1)

    def test_invalid_or_declined_choice(self):
        for answer in [None, 0, True, 3, -1, "1"]:
            loop, ctx, llm, _ = self.run_query(LOOKUP, "1054", choice=answer)
            self.assertEqual(ctx.current_sql, LOOKUP)
            self.assertEqual(loop.audit["rejected"], 2)
            self.assertEqual(len(loop.monitor.steps), 1)
            self.assertIsNone(loop.last_verified_execution)

    def test_rollback_and_empty_receipts(self):
        for response in [(None, "1055"), (None, "3024 timeout"), ([], None)]:
            loop, ctx, _, _ = self.run_query(GROUP, "1140", output=response)
            self.assertEqual(ctx.current_sql, GROUP)
            self.assertIsNone(loop.last_verified_execution)
            self.assertEqual(loop.audit["rejected"], 1)
            self.assertFalse(loop.monitor.resolved)
        loop, ctx, _, _ = self.run_query(GROUP, "1140", output=(None, EMPTY))
        self.assertEqual(loop.last_verified_execution, (ctx.current_sql, EMPTY))
        self.assertEqual(loop.audit["accepted"], 1)

    def test_ungranted_group_reports_do_not_hide_a_live_lookup(self):
        from postsqlfix.repair.mysql_close import engine_confirms

        self.schema.tables.add("z")
        self.schema.columns["z"] = {"st"}
        self.schema.grouping_keys["z"] = ()
        sql = "SELECT t.a,SUM(t.c) AS x FROM t JOIN z ON t.b=z.st WHERE t.amount=12"
        errors = self.errors(sql)
        (report,) = [e for e in errors if e.error_type == "MYSQL_GROUP_INPUT"]
        self.assertNotIn("group_site", report.context)
        plans = self.plans(sql)
        self.assertEqual(len(plans), 2)
        self.assertTrue(engine_confirms("1054 (42S22): Unknown column", errors))
        for code in ("1055", "1140"):
            self.assertFalse(engine_confirms(code, errors))
        for plan in plans:
            self.assertEqual(plan.rule, "lookup_group")
            self.assertEqual(plan.group_sites, (("t", "a"),))
            self.assertEqual(
                [p.sql for p in final_plans(sql, list(reversed(errors)), self.schema, self.cfg)],
                [p.sql for p in plans],
            )
            self.assertTrue(
                check_frame(
                    sql,
                    plan.sql + " LIMIT 1",
                    "mysql",
                    errors,
                    allow_restructure=True,
                    certified_lift=False,
                    terminal=True,
                    schema=self.schema,
                    closing=(plan.rule, self.cfg),
                )
            )
        self.assertFalse(final_plans(sql, [report], self.schema, self.cfg))
        self.assertFalse(final_plans(sql, errors + [report], self.schema, self.cfg))
        report.context["group_site"] = ("t", "c")
        self.assertFalse(final_plans(sql, errors, self.schema, self.cfg))

    def test_first_group_keeps_mysql_aggregate_spelling(self):
        for suffix in ("", " ORDER BY t.a LIMIT 7", ";"):
            sql = "SELECT t.a,  VAR_POP(t.c) AS v FROM t WHERE t.c > 0" + suffix
            (plan,) = self.plans(sql)
            self.assertEqual(plan.rule, "group_inputs")
            self.assertNotIn("VARIANCE_POP", plan.sql)
            self.assertIn("VAR_POP(t.c)", plan.sql)
            self.assertEqual(plan.sql.replace(" GROUP BY `t`.`a` ", ""), sql)
            self.assertFalse(self.errors(plan.sql))

    def test_grouped_window_preserves_sibling_function_spelling(self):
        sql = (
            "WITH g AS (SELECT t.a, MAX(COUNT(t.c)) AS hi FROM t GROUP BY t.a), "
            "s AS (SELECT VAR_POP(t.c) AS v FROM t) SELECT g.hi,s.v FROM g JOIN s"
        )
        (plan,) = self.plans(sql)
        self.assertEqual(plan.sql, sql.replace("MAX(COUNT(t.c))", "MAX(COUNT(t.c)) OVER ()"))
        self.assertFalse(self.errors(plan.sql))

    def test_grouped_aggregate_window_keeps_its_operands(self):
        q = (
            "SELECT t.b, MIN(COUNT(DISTINCT t.a)) AS lo, STDDEV(COUNT(t.a)) AS sd, "
            "EXP(AVG(LN(SUM(t.c)))) AS g FROM t WHERE t.c>0 GROUP BY t.b"
        )
        (plan,) = self.plans(q)
        self.assertEqual(plan.rule, "grouped_window")
        self.assertEqual(plan.sql.count("OVER ()"), 3)
        self.assertIn("MIN(COUNT(DISTINCT t.a)) OVER ()", plan.sql)
        self.assertIn("EXP(AVG(LN(SUM(t.c))) OVER ())", plan.sql)
        self.assertFalse(self.errors(plan.sql))
        for bad in [
            q.replace("LN(SUM(t.c))", "t.a - SUM(t.c)"),
            q.replace("LN(SUM(t.c))", "SUM(AVG(t.c))"),
            q.replace(" GROUP BY t.b", ""),
            q.replace(" GROUP BY t.b", " GROUP BY 1"),
        ]:
            self.assertFalse(self.plans(bad), bad)

    def test_windowed_range_copies_exactly_the_partition(self):
        q = "SELECT t.a, RANGE(t.b) OVER (PARTITION BY t.a) AS n FROM t"
        (plan,) = self.plans(q)
        self.assertEqual(plan.rule, "window_range")
        self.assertIn(
            "MAX(t.b) OVER (PARTITION BY t.a) - MIN(t.b) OVER (PARTITION BY t.a)", plan.sql
        )
        self.assertFalse(self.plans(q.replace("BY t.a", "BY t.a ORDER BY t.c")))
        self.assertFalse(self.plans(q.replace("RANGE(t.b)", "RANGE(RAND())")))

    def test_distinct_partition(self):
        q = (
            "SELECT t.a, COUNT(DISTINCT t.b) OVER (PARTITION BY t.a) AS n "
            "FROM t WHERE t.c>0 ORDER BY t.a LIMIT 3"
        )
        (plan,) = self.plans(q)
        self.assertEqual(plan.rule, "window_distinct")
        self.assertEqual(plan.sql.count("COUNT(DISTINCT t.b)"), 1)
        self.assertEqual(plan.sql.count("WHERE t.c > 0"), 2)
        self.assertEqual(plan.sql.count("ORDER BY"), 1)
        self.assertIn("ON t.a <=>", plan.sql)
        self.assertTrue(plan.sql.endswith("LIMIT 3"))
        self.assertFalse(self.errors(plan.sql))
        for bad in [
            q.replace("BY t.a)", "BY t.a ORDER BY t.c)"),
            q.replace("DISTINCT t.b", "DISTINCT t.b,t.c"),
            q.replace("BY t.a)", "BY t.a,t.b)"),
            q.replace("t.c>0", "RAND()>0"),
            q.replace("SELECT t.a", "SELECT t.*"),
            q.replace("BY t.a)", "BY t.a ROWS CURRENT ROW)"),
        ]:
            self.assertFalse(self.plans(bad), bad)
        self.schema.types["t", "a"] = "text"
        self.assertFalse(self.plans(q))

    def test_only_closed_aggregate_subquery_can_move(self):
        q = (
            "SELECT t.a, SUM(t.b) OVER (PARTITION BY t.c) AS running FROM t "
            "HAVING running > (SELECT AVG(amount) FROM u WHERE u_key<3)"
        )
        (plan,) = self.plans(q)
        self.assertIn("SELECT AVG(amount) FROM u WHERE u_key < 3", plan.sql)
        self.assertFalse(self.errors(plan.sql))
        for bad in [
            q.replace("AVG(amount)", "AVG(t.a)"),
            q.replace("u_key<3", "u_key<t.b"),
            q.replace("AVG(amount)", "amount"),
        ]:
            self.assertFalse(self.plans(bad), bad)

    def test_rebind_retains_cte_interface_only_with_a_witness(self):
        q = "WITH p AS (SELECT t.long_amount FROM t) SELECT p.long_amount FROM p"
        self.schema.columns["t"].add("amount")
        draft = q.replace("t.long_amount", "t.amount")
        (p,) = self.plans(q)
        from postsqlfix.repair.mysql_export import selected_export

        self.assertEqual(p, selected_export(q, draft, (p,)))
        self.assertIsNone(selected_export(q, draft + " LIMIT 1", (p,)))
        self.assertIn("`t`.`amount` AS `long_amount`", p.sql)
        self.assertTrue(p.sql.endswith("SELECT p.long_amount FROM p"))
        self.assertFalse(self.errors(p.sql))
        for bad in [
            q.replace("p.long_amount", "1"),
            q.replace("p AS (", "p(long_amount) AS ("),
            q.replace("t.long_amount", "t.long_amount AS long_amount"),
            q.replace("t.long_amount", "t.long_amount,t.long_amount"),
            q + " JOIN u ON u.amount=p.long_amount",
            q.replace("t.long_amount", "t.long_amount+1"),
            q.replace("long_amount", "unrelated_name"),
        ]:
            self.assertFalse(self.plans(bad), bad)
        loop, ctx, llm, _ = self.run_query(q, "1054", choice=0)
        self.assertEqual(ctx.current_sql, q)
        self.assertIsNone(loop.last_verified_execution)
        loop, ctx, llm, _ = self.run_query(q, "1054", choice=1)
        self.assertEqual(ctx.current_sql, p.sql)
        self.assertEqual(llm.calls[-1][0], "choice")
        self.assertEqual(loop.audit["events"][-1]["proposal"], "binding_export")

    def test_composite_scalar_key_is_a_separate_attempt(self):
        from postsqlfix.repair.mysql_close import scalar_followup
        from postsqlfix.repair.mysql_scalar_key import complete_key

        self.schema.columns["t"].add("amount")
        self.schema.types["t", "amount"] = "int"
        q = (
            "WITH summary AS (SELECT a, AVG(c) AS mu FROM t GROUP BY a,b), "
            "r AS (SELECT f.long_amount, f.b FROM t f WHERE f.c > "
            "(SELECT mu FROM summary WHERE a=f.a)) SELECT r.long_amount FROM r"
        )
        draft = q.replace("f.long_amount", "f.amount")
        (plan,) = self.plans(q)
        grouped = scalar_followup(plan, self.schema, self.cfg)
        self.assertIn("AND `summary`.`_psf_group_key` = `f`.`b`", grouped.sql)
        self.assertFalse(self.errors(grouped.sql))
        for bad in [
            q.replace("a=f.a", "a=f.c"),
            q.replace("a=f.a", "a=f.a OR a=3"),
            q.replace("GROUP BY a,b", "GROUP BY a,b,c"),
            q.replace("FROM t f", "FROM v f"),
            q.replace("FROM r", "FROM r JOIN summary s ON 1=1"),
        ]:
            self.assertIsNone(complete_key(parse_mysql_query(bad), self.schema), bad)
        for cap, failure, success in [
            (2, "1242", False),
            (3, "1242", True),
            (3, "1054", False),
            (3, "3024 timeout", False),
        ]:
            db = Mock()
            db.execute.side_effect = lambda s: (
                (None, "1054") if s == q else (None, failure) if s == plan.sql else ([(1,)], None)
            )
            ctx = RepairContext("amount", q, "test", self.schema, execution_error="1054")
            llm = Mock()
            llm.fix_sql.return_value = draft
            loop = RepairOrchestrator(
                db, "mysql", llm_client=llm, dialect_config=self.cfg, k_max=cap
            )
            loop.repair(ctx)
            self.assertEqual(ctx.current_sql, grouped.sql if success else q)
            self.assertEqual(len(loop.monitor.steps), 2 if success else 1)
            self.assertEqual(loop.audit["accepted"], int(success))
            self.assertLessEqual(loop.audit["attempts"], cap)
            if success:
                self.assertEqual([e["attempt"] for e in loop.audit["events"]], [1, 2, 3])
                self.assertEqual(llm.fix_sql.call_count, 1)
                self.assertEqual(ctx.repair_attempts, [grouped.sql])

    def test_global_order_keeps_the_original_slots(self):
        from postsqlfix.repair.mysql_set_order import seal

        query = "SELECT t.old_a,t.old_b FROM t UNION ALL SELECT t.a,t.b FROM t ORDER BY old_a DESC, old_b"
        errors = self.errors(query)
        raw = query.replace("t.old_a,t.old_b", "t.a,t.b")
        safe = seal(query, raw, errors)
        self.assertIn("t.a AS `old_a`,t.b AS `old_b`", safe)
        self.assertFalse(self.errors(safe))

        def reject(x):
            return check_frame(
                query,
                x,
                "mysql",
                errors,
                allow_restructure=False,
                certified_lift=False,
                schema=self.schema,
                mysql_config=self.cfg,
            )

        self.assertFalse(reject(safe))
        self.assertTrue(reject(raw))
        self.assertTrue(reject(safe.replace("`old_a`", "`old_b`", 1)))
        self.assertTrue(reject(safe.replace(" DESC", " ASC")))
        self.assertTrue(reject(safe.replace("ALL SELECT t.a", "ALL SELECT t.b")))
        self.assertTrue(reject(safe.replace("t.a AS", "(t.a + 1) AS")))
        self.assertTrue(reject(safe.replace("UNION ALL", "UNION")))
        self.assertEqual(seal(query, safe, errors), safe)

    def test_ambiguous_order_head_does_not_grant_aliases(self):
        from postsqlfix.repair.mysql_set_order import seal

        for sql in [
            "SELECT t.missing,t.missing FROM t UNION ALL SELECT t.a,t.b FROM t ORDER BY missing",
            "SELECT t.missing FROM t UNION ALL SELECT t.a FROM t ORDER BY 1",
            "SELECT t.missing FROM t UNION ALL SELECT t.a FROM t ORDER BY a",
        ]:
            plain = sql.replace("t.missing", "t.a")
            self.assertEqual(seal(sql, plain, self.errors(sql)), plain)

    def test_peer_partitions_agree(self):
        from postsqlfix.repair.mysql_grouped_window import peer_count

        q = (
            "SELECT t.a, t.b, SUM(t.b) OVER (PARTITION BY t.a) - COUNT(t.a) * "
            "AVG(t.b) OVER (PARTITION BY t.a) AS v FROM t WHERE t.c>0 ORDER BY t.b"
        )
        loop, ctx, llm, _ = self.run_query(q, "1140")
        self.assertEqual(
            ctx.current_sql, q.replace("COUNT(t.a)", "COUNT(t.a) OVER (PARTITION BY t.a)")
        )
        self.assertFalse(llm.calls)
        self.assertEqual(len(loop.monitor.steps), 2)
        self.assertEqual(loop.audit["events"][0]["kind"], "dialect")
        for bad in [
            q.replace("BY t.a)", "BY t.b)", 1),
            q.replace("AVG(t.b)", "AVG(t.c)"),
            q.replace("BY t.a)", "BY t.a ORDER BY t.c)"),
            q.replace("COUNT(t.a)", "COUNT(*)"),
            q.replace("COUNT(t.a)", "COUNT(t.c)"),
            q.replace("COUNT(t.a)", "COUNT(DISTINCT t.a)"),
            q.replace("FROM t", ", SUM(t.c) AS other FROM t"),
            q.replace(" ORDER BY t.b", " GROUP BY t.c"),
        ]:
            self.assertIsNone(peer_count(bad, self.errors(bad), self.cfg), bad)

    def test_runtime_diagnostic_is_a_selector_only(self):
        from postsqlfix.repair.mysql_group_feedback import GroupRetry, rebuild

        msg = (
            "1140 (42000): In aggregated query without GROUP BY, expression #1 of SELECT list "
            "contains nonaggregated column 'db.t.a'; this is incompatible with sql_mode=only_full_group_by"
        )
        q = "SELECT t.a, t.b, SUM(t.c) AS s FROM t UNION ALL SELECT x.a, x.b, 0 AS s FROM t x ORDER BY a"
        repair = rebuild(GroupRetry(q, (msg,)), self.schema, self.cfg)
        self.assertIn("GROUP BY t.a, t.b", repair)
        self.assertTrue(repair.endswith(q[q.index("UNION ALL") :]))
        for wrong in [
            msg.replace("#1", "#2"),
            msg.replace("db.t.a", "db.t.b"),
            msg.replace("db.t.a", "db.other.a"),
            msg.replace("1140", "1064"),
            msg.replace("db.t.a", "t.a; SELECT 1"),
            msg + " trailing text",
            "timeout",
        ]:
            self.assertIsNone(rebuild(GroupRetry(q, (wrong,)), self.schema, self.cfg), wrong)
        self.assertIsNone(rebuild(GroupRetry(q, (msg, msg)), self.schema, self.cfg))
        self.assertIsNone(
            rebuild(GroupRetry(q.replace("UNION ALL", "UNION"), (msg,)), self.schema, self.cfg)
        )
        self.assertIsNone(
            rebuild(
                GroupRetry(q.replace("x.a, x.b", "t.a, t.b").replace("t x", "t"), (msg,)),
                self.schema,
                self.cfg,
            )
        )

    def test_group_outer_read_is_resolved_not_guessed(self):
        from postsqlfix.repair.mysql_group_feedback import GroupRetry, rebuild

        q = (
            "SELECT t.a, COUNT(*) AS n, EXISTS(SELECT 1 FROM u WHERE u.u_key=t.u_key) AS x "
            "FROM t GROUP BY t.a"
        )
        msg = (
            "1055 (42000): Expression #3 of SELECT list is not in GROUP BY clause and contains "
            "nonaggregated column 'db.t.u_key' which is not functionally dependent on columns in "
            "GROUP BY clause; this is incompatible with sql_mode=only_full_group_by"
        )
        w = GroupRetry(q, (msg,))
        self.assertEqual(rebuild(w, self.schema, self.cfg).strip(), q + ", t.u_key")
        shadow = q.replace("FROM u WHERE u.u_key=t.u_key", "FROM t WHERE t.a=t.u_key")
        self.assertIsNone(rebuild(GroupRetry(shadow, (msg,)), self.schema, self.cfg))
        bad = "SELECT t.no_such FROM t"
        ok, detail = self.analyzer._verify_repair_candidate(
            bad, q, self.errors(bad), self.parser, self.validator, closing=w
        )
        self.assertFalse(ok)
        self.assertIn("receipt", detail["reason"])

    def test_binding_feedback_targets_only_local_suffixes(self):
        from postsqlfix.repair.mysql_hints import binding_hints

        self.schema.columns["t"].add("term_description")
        q = "WITH s AS (SELECT t.academic_term_description FROM t) SELECT s.academic_term_description FROM s"
        prompt = binding_hints(q, self.errors(q), self.schema, config=self.cfg)
        self.assertIn("t.term_description shares the complete trailing field name", prompt)
        self.assertIn("Keep consumer references unchanged", prompt)
        q = "SELECT t.a FROM t JOIN u ON t.academic_term_description=u.u_key"
        prompt = binding_hints(q, self.errors(q), self.schema, config=self.cfg)
        self.assertNotIn("shares the complete trailing", prompt)

    def test_overlap_in_join_and_where_intersects_grants(self):
        from types import SimpleNamespace

        from postsqlfix.repair.frame import _binding_match, _binding_targets
        from postsqlfix.repair.mysql_hints import binding_hints

        sql = (
            "WITH c AS (SELECT t.a FROM t JOIN u ON t.u_key=u.u_key "
            "JOIN v ON t.amount=v.amount WHERE t.amount>0) SELECT c.a FROM c"
        )

        def issue(**values):
            return SimpleNamespace(
                error_type="COLUMN_NOT_FOUND",
                target="t.amount",
                context={
                    "scope_index": 0,
                    "binding_key": (("cte",), ("cte",), ("table", "t", 0), "amount"),
                    "reference": "t.amount",
                    **values,
                },
            )

        pin = issue(keep_role=True)
        qualify = issue(qualifier_owners=("u",))
        q = parse_mysql_query(sql)
        for grants in [[pin, qualify], [qualify, pin], [qualify, pin, qualify]]:
            targets = _binding_targets(q, grants)
            self.assertTrue(_binding_match(q, q.copy(), targets))
            for dest in ["u.amount", "t.c", "v.amount"]:
                self.assertFalse(
                    _binding_match(q, parse_mysql_query(sql.replace("t.amount", dest)), targets)
                )
            prompt = binding_hints(sql, grants, self.schema, config=self.cfg)
            self.assertIn("No listed edit fits all", prompt)
            self.assertNotIn("u.amount (u", prompt)
        # A broad permission is neutral; two reports do not by themselves forbid a patch.
        for grants in [[pin, issue()], [issue(), pin]]:
            ts = _binding_targets(q, grants)
            self.assertTrue(
                _binding_match(q, parse_mysql_query(sql.replace("t.amount", "t.c")), ts)
            )
            self.assertFalse(
                _binding_match(q, parse_mysql_query(sql.replace("t.amount", "t.c", 1)), ts)
            )

    def test_join_guard_runs_inside_ctes_and_union_branches(self):
        from postsqlfix.repair.binding_contract import nested_join_violation

        q = "SELECT t.a FROM t JOIN u ON t.u_key=u.u_key JOIN v ON t.bad=v.amount"
        for sql in [
            "WITH x AS (" + q + ") SELECT x.a FROM x",
            q + " UNION ALL " + q,
            "SELECT t.a FROM t WHERE EXISTS (" + q + ")",
        ]:

            def check(dest):
                return nested_join_violation(
                    parse_mysql_query(sql),
                    parse_mysql_query(sql.replace("t.bad", dest, 1)),
                    [],
                    self.schema,
                )

            self.assertIsNone(check("t.c"))
            self.assertIn("visible JOIN role", check("u.amount"))
            self.assertIn("distinct roles", check("v.v_key"))
            self.assertIn("not visible", check("z.key"))

    def test_later_owner_is_not_available_to_all_readers(self):
        self.schema.columns["v"].add("value")
        q = "SELECT t.value FROM t JOIN u ON t.value=u.u_key JOIN v ON v.v_key=t.v_key"
        es = self.errors(q)
        self.assertEqual(len(es), 2)
        self.assertTrue(
            all(e.context.get("keep_role") and not e.context.get("qualifier_owners") for e in es)
        )
        for order in [es, es[::-1]]:

            def check(new):
                return check_frame(
                    q,
                    new,
                    "mysql",
                    order,
                    allow_restructure=False,
                    certified_lift=False,
                    schema=self.schema,
                    mysql_config=self.cfg,
                )

            self.assertFalse(check(q.replace("t.value", "t.u_key")))
            self.assertTrue(check(q.replace("t.value", "v.value")))
            self.assertTrue(check(q.replace("t.value", "t.a", 1)))
        q = "SELECT t.value FROM t JOIN v ON v.v_key=t.v_key JOIN u ON t.value=u.u_key"
        self.assertIn(("v",), [e.context.get("qualifier_owners") for e in self.errors(q)])
        self.assertTrue(
            check_frame(
                q,
                q.replace("t.value", "v.value"),
                "mysql",
                self.errors(q),
                allow_restructure=False,
                certified_lift=False,
                schema=self.schema,
                mysql_config=self.cfg,
            )
        )

    def test_cte_keeps_join_role_by_exposing_unique_hidden_source(self):
        q = "WITH p AS (SELECT t.a FROM t) SELECT p.a FROM p JOIN u ON p.u_key=u.u_key"
        loop, ctx, llm, _ = self.run_query(q, "1054")
        self.assertFalse(llm.calls)
        self.assertEqual(len(loop.audit["events"]), 1)
        self.assertEqual(loop.audit["events"][0]["proposal"], "expose_source")
        self.assertEqual(
            ctx.current_sql, q.replace("SELECT t.a", "SELECT t.a, `t`.`u_key` AS `u_key`")
        )
        self.assertEqual(len(loop.monitor.resolved), 1)
        self.assertFalse(self.errors(ctx.current_sql))
        self.assertFalse(final_plans(q, self.errors(q), self.schema, load_dialect_config("mysql")))
        self.assertTrue(
            check_frame(
                q,
                ctx.current_sql.replace("p.u_key=u.u_key", "p.a=u.u_key"),
                "mysql",
                self.errors(q),
                allow_restructure=True,
                certified_lift=False,
                terminal=True,
                schema=self.schema,
                closing=("expose_source", self.cfg),
            )
        )

    def test_private_export_cannot_change_a_consumer_interface(self):
        q = "WITH p AS (SELECT t.a FROM t) SELECT p.a FROM p JOIN u ON p.u_key=u.u_key"
        for bad in [
            q.replace("SELECT t.a", "SELECT DISTINCT t.a"),
            q.replace("SELECT t.a FROM t", "SELECT t.a FROM t GROUP BY t.a"),
            q.replace("SELECT t.a", "SELECT AVG(t.a) AS a"),
            q.replace("p AS (", "p(a) AS ("),
            q.replace("WITH p", "WITH RECURSIVE p"),
            q.replace("SELECT p.a", "SELECT p.*"),
            q.replace("FROM t)", "FROM t JOIN u ON t.u_key=u.u_key)"),
            q.replace("SELECT p.a", "SELECT p.a,u_key"),
            q.replace("SELECT p.a", "SELECT p.a,(SELECT u_key)"),
            q.replace("SELECT p.a", "SELECT p.a,(SELECT x.* FROM p x)"),
            q.replace("JOIN u ON p.u_key=u.u_key", "NATURAL JOIN u WHERE p.u_key>0"),
        ]:
            self.assertFalse(self.plans(bad), bad)
        # Two explicit readers are fine when none of their old reads change.
        extra = q.replace(") SELECT p.a", "), q AS (SELECT a FROM p) SELECT p.a")
        self.assertEqual(self.plans(extra)[0].rule, "expose_source")
