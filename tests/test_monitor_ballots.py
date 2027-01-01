"""A menu is a view of the authorized candidate set for one state."""

import unittest
from copy import deepcopy
from dataclasses import replace
from unittest.mock import Mock

from postsqlfix import FormalSchema
from postsqlfix.analysis.mysql_lookup import LookupEdge, RebindPlan, lookup_plans, render_plan
from postsqlfix.api.validator_api import verified_output
from postsqlfix.core.sql_parser import SQLParser
from postsqlfix.diagnostics.dialect.loader import load_dialect_config
from postsqlfix.repair.frame import check_frame, lookup_guard
from postsqlfix.repair.mysql_hints import guided_bindings, new_option_filter
from postsqlfix.repair.repair_context import RepairContext
from postsqlfix.repair.repair_orchestrator import RepairOrchestrator
from postsqlfix.validation.validator import HierarchicalValidator


class BallotClient:
    structured_choices = True

    def __init__(self, *letters):
        self.choices = iter(letters)
        self.menus = []

    def choose_lookup(self, prompt, temperature, *, option_count):
        self.menus.append((prompt, option_count))
        return next(self.choices)

    def fix_sql(self, **kwargs):
        return "give up"


class BallotTests(unittest.TestCase):
    query = "SELECT t.val FROM t JOIN u ON t.unknown = u.id WHERE t.val>0"

    def setUp(self):
        cols = {"t": {"val", *(f"link_{i}" for i in range(27))}, "u": {"id"}}
        self.sc = FormalSchema(set(cols), cols, {"u": {"id"}}, [], {})
        self.sc.lookup_edges = tuple(
            LookupEdge("t", f"link_{i}", "u", "id", 2, 2, 2) for i in range(27)
        )

    def run_case(self, *letters):
        db = Mock()
        db.execute.side_effect = [(None, "Error executing SQL: Out of range value"), ([(1,)], None)]
        client = BallotClient(*letters)
        loop = RepairOrchestrator(db, "mysql", llm_client=client, k_max=len(letters))
        ctx = RepairContext("owner", self.query, "db", self.sc, execution_error="1054")
        loop.repair(ctx)
        return loop, client.menus, db, ctx

    def test_failed_z_refills_from_tail(self):
        loop, menus, db, ctx = self.run_case(26, 26)
        self.assertEqual([n for _, n in menus], [26, 26])
        self.assertIn(
            "Z. Block 1: in ON replace only the column of t.unknown with `link_25`", menus[0][0]
        )
        self.assertNotIn("`link_26`", menus[0][0])
        self.assertIn(
            "Z. Block 1: in ON replace only the column of t.unknown with `link_26`", menus[1][0]
        )
        self.assertEqual([e["accepted"] for e in loop.audit["events"]], [False, True])
        fixed = self.query.replace("t.unknown", "t.`link_26`")
        self.assertEqual(
            verified_output(self.query, "1054", ctx.current_sql, loop, db), (fixed, None)
        )
        self.assertEqual(db.execute.call_count, 2)

    def test_unlisted_letter_never_selects_from_reserve(self):
        loop, menus, db, ctx = self.run_case(27)
        self.assertEqual(menus[0][1], 26)
        self.assertEqual(ctx.current_sql, self.query)
        self.assertEqual(loop.audit["attempts"], 1)
        db.execute.assert_not_called()

    def test_bad_address_does_not_veto_a_valid_sibling_or_confer_rights(self):
        errors = HierarchicalValidator(self.sc, "mysql").validate_sql(self.query).errors
        ctx = errors[0].context
        valid = ctx["lookup_plans"][0]
        sql = render_plan(self.query, valid)

        def denied(*plans):
            ctx["lookup_plans"] = plans
            return bool(check_frame(self.query,sql,"mysql",errors,allow_restructure=True,
                certified_lift=False,schema=self.sc,terminal=True))

        for bad in (replace(valid,block=False),replace(valid,block=-1),
                    replace(valid,block=77),replace(valid,reference="t.val")):
            with self.subTest(bad=bad):
                self.assertTrue(denied(bad))
                self.assertFalse(denied(bad,valid))
                self.assertFalse(denied(valid,bad))
                self.assertEqual(lookup_plans(errors), [valid])
        stale = deepcopy(errors[0])
        stale.context.update(scope_index=77,lookup_plans=(replace(valid,block=77),))
        errors.insert(0,stale)
        self.assertFalse(denied(valid))

    def test_relation_screen_precedes_the_per_site_cut(self):
        cols = {"fact": {"id", *(f"k{i}" for i in range(6))},
                "building": {"id", "title"}}
        schema = FormalSchema(set(cols),cols,{"building":{"id"}},[],{})
        schema.lookup_edges = (LookupEdge("fact","k0","building","id",1,1,1),)
        sql = (
            "SELECT f.id FROM fact f "
            + " ".join(f"JOIN building b{i} ON f.k{i}=b{i}.id" for i in range(6))
            + " WHERE " + " AND ".join(f"f.title<>b{i}.title" for i in range(5))
        )
        errors = HierarchicalValidator(schema, "mysql").validate_sql(sql).errors
        full = lookup_plans(errors)
        self.assertEqual([p.alias for p in full], [f"b{i}" for i in range(6)])
        for p in full[:5]:
            self.assertTrue(check_frame(sql,render_plan(sql,p),"mysql",errors,
                allow_restructure=True,certified_lift=False,schema=schema,terminal=True))
        model = BallotClient(1)
        db = Mock()
        db.execute.return_value = ([(1,)],None)
        loop = RepairOrchestrator(db, "mysql", llm_client=model,k_max=1)
        ctx = RepairContext("different title",sql,"db",schema,execution_error="1054")
        loop.repair(ctx)
        self.assertEqual([n for _,n in model.menus],[1])
        self.assertIn("building as b5",model.menus[0][0])
        expected = render_plan(sql,full[-1])
        self.assertEqual(verified_output(sql,"1054",ctx.current_sql,loop,db),(expected,None))
        db.execute.assert_called_once_with(expected)

    def test_raw_secondary_edit_needs_its_own_diagnostic(self):
        errors = HierarchicalValidator(self.sc, "mysql").validate_sql(self.query).errors
        bad = RebindPlan(0, "t.unknown", "t", "t", "link_0", extra=(("t.val","link_1"),))
        errors[0].context["lookup_plans"]=(bad,)
        self.assertFalse(lookup_plans(errors))
        self.assertTrue(check_frame(self.query,render_plan(self.query,bad),"mysql",errors,
            allow_restructure=True,certified_lift=False,schema=self.sc,terminal=True))

    def test_the_tail_has_the_same_edit_contract(self):
        v = HierarchicalValidator(self.sc, "mysql")
        es = v.validate_sql(self.query).errors
        self.assertEqual(len(lookup_plans(es)), 26)
        registered = es[0].context["lookup_plans"]
        self.assertEqual(len(registered), 27)
        tail = render_plan(self.query, registered[-1])
        db = Mock()
        db.execute.return_value = ([(1,)], None)
        loop = RepairOrchestrator(db, "mysql", llm_client=Mock())
        p = SQLParser("mysql")
        for bad in (
            tail.replace(">0", ">1"),
            tail.replace("u.id", "t.val"),
            tail.replace("link_26", "val"),
            tail.split(" WHERE")[0],
        ):
            self.assertFalse(loop._verify_repair_candidate(self.query, bad, es, p, v, True)[0])
            db.execute.assert_not_called()
        self.assertTrue(loop._verify_repair_candidate(self.query, tail, es, p, v, True)[0])
        db.execute.assert_called_once_with(tail)

    def test_empty_groups_do_not_spend_the_spelling_window(self):
        schema = FormalSchema({"t"}, {"t": {f"item_name{i}" for i in range(11)}}, {}, [], {})
        q = "SELECT " + ",".join(f"x.itemName{i}" for i in range(11)) + " FROM t x"
        es = HierarchicalValidator(schema, "mysql").validate_sql(q).errors
        first = guided_bindings(q, es, schema, spelling_only=True)
        self.assertEqual(len(first), 10)
        rejected = [render_plan(q, first[0])]
        keep = new_option_filter(rejected, RepairOrchestrator._sql_state_key)
        second = guided_bindings(q, es, schema, keep, spelling_only=True)
        self.assertEqual(second[:9], first[1:])
        self.assertEqual(second[9].reference, "x.itemName10")
        self.assertEqual(first, guided_bindings(q, es, schema, spelling_only=True))


class IndependentBindings(unittest.TestCase):
    query = "SELECT f.startDate, f.title FROM fact f WHERE f.id>0 AND f.startDate>1"

    def setUp(self):
        cols = {"fact": {"id", "building_key", "start_date"}, "building": {"building_key", "title"}}
        self.sc = FormalSchema(set(cols), cols, {"building": {"building_key"}}, [], {})
        self.sc.lookup_edges = (
            LookupEdge("fact", "building_key", "building", "building_key", 3, 3, 3),
        )
        self.cfg = deepcopy(load_dialect_config("mysql"))
        self.v = HierarchicalValidator(self.sc, "mysql", dialect_config=self.cfg)
        self.parser = SQLParser("mysql")

    def errors(self, q):
        return self.v.validate_sql(q).errors

    def test_both_orders_reach_same_terminal_and_history(self):
        lookup, local = lookup_plans(self.errors(self.query))
        self.assertEqual(local.column, "start_date")
        histories = []
        for first, second in ((lookup, local), (local, lookup)):
            db = Mock()
            db.execute.return_value = ([(1, "a")], None)
            loop = RepairOrchestrator(db, "mysql", llm_client=Mock(), dialect_config=self.cfg)
            mid = render_plan(self.query, first)
            fixed = render_plan(mid, second)
            self.assertTrue(
                loop._verify_repair_candidate(
                    self.query, mid, self.errors(self.query), self.parser, self.v, True
                )[0]
            )
            db.execute.assert_not_called()
            self.assertTrue(
                loop._verify_repair_candidate(
                    mid, fixed, self.errors(mid), self.parser, self.v, True
                )[0]
            )
            db.execute.assert_called_once_with(fixed)
            self.assertEqual(verified_output(self.query, "1054", fixed, loop, db), (fixed, None))
            histories.append((fixed, set(loop.monitor.resolved)))
        self.assertEqual(histories[0], histories[1])
        self.assertEqual(len(histories[0][1]), 2)

    def test_no_partial_site_or_combined_permission(self):
        es = self.errors(self.query)
        lookup, local = lookup_plans(es)
        good = render_plan(self.query, local)
        db = Mock()
        loop = RepairOrchestrator(db, "mysql", llm_client=Mock(), dialect_config=self.cfg)
        for bad in (
            self.query.replace("startDate", "start_date", 1),
            good.replace("f.title", "f.id"),
            good.replace(">1", ">3"),
            good.replace("start_date", "id"),
            render_plan(good, lookup),
        ):
            self.assertFalse(
                loop._verify_repair_candidate(self.query, bad, es, self.parser, self.v, True)[0]
            )
            self.assertFalse(loop.monitor.resolved)
            db.execute.assert_not_called()

    def test_ambiguous_or_disabled_spelling_is_not_a_grant(self):
        self.sc.columns["fact"].add("start__date")
        self.assertEqual(len(lookup_plans(self.errors(self.query))), 1)
        self.sc.columns["fact"].remove("start__date")
        self.cfg.structural_rules["independent_lookup_spelling"] = False
        v = HierarchicalValidator(self.sc, "mysql", dialect_config=self.cfg)
        self.assertEqual(len(lookup_plans(v.validate_sql(self.query).errors)), 1)

    def test_no_implicit_renaming_of_a_derived_export(self):
        query = "SELECT d.startDate FROM (" + self.query + ") d"
        self.assertFalse(any(e.context.get("independent_spelling") for e in self.errors(query)))

    def test_self_comparison_cannot_spend_a_letter_or_remove_the_other_rule(self):
        query="SELECT f.title FROM fact f WHERE f.startDate=f.start_date"
        errors=self.errors(query)
        full=lookup_plans(errors)
        self.assertEqual(len(full),2)
        live=lookup_plans(errors,guard=lookup_guard(query,errors,self.sc))
        self.assertEqual([p.reference for p in live],["f.title"])
        self.assertEqual(lookup_plans(errors),full)
