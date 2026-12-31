"""Exercise the finite property projection through production SQL builders."""

from contextlib import redirect_stdout
from copy import deepcopy
from io import StringIO
from unittest import TestCase

from test_fk_prompt_catalog import catalog
from test_mysql_fk_alternatives import graph

from postsqlfix.core.sql_parser import SQLParser, parse_mysql_query
from postsqlfix.diagnostics.dialect.loader import load_dialect_config
from postsqlfix.repair.fk_choices import fk_choices
from postsqlfix.repair.frame import check_frame
from postsqlfix.repair.mysql_close import final_plans
from postsqlfix.repair.property_derivation import domains
from postsqlfix.repair.repair_context import RepairContext
from postsqlfix.repair.repair_orchestrator import RepairOrchestrator
from postsqlfix.temporal.repair_monitor import TemporalRepairMonitor
from postsqlfix.validation.validator import HierarchicalValidator


class PropertyDerivation(TestCase):
    def setUp(self):
        log = redirect_stdout(StringIO())
        log.__enter__()
        self.addCleanup(log.__exit__, None, None, None)
        self.cfg = load_dialect_config("mysql", profile="beaver")

    def test_satisfied_blocked_and_open_are_distinct(self):
        facts = [
            ("fixed", (1, 2)),
            ("missing", (3, 2, 3)),
            ("blocked", (1, 2)),
            ("missing", (2, 3, 4)),
            ("blocked", (3, 4)),
        ]
        old = {"fixed": 1}
        self.assertEqual(
            domains(old.get, facts, lambda *_: True), {"missing": (3, 2), "blocked": ()}
        )
        self.assertEqual(
            domains(old.get, facts, lambda k, v: v != 3), {"missing": (2,), "blocked": ()}
        )
        self.assertEqual(domains(old.get, [], lambda *_: True), {})

    def test_same_binding_requires_a_common_route(self):
        db = graph()
        sql = "SELECT x.label, x.label FROM t x"
        validator = HierarchicalValidator(db, "mysql", dialect_config=self.cfg)
        errors = validator.validate_sql(sql).errors
        first, second = errors
        self.assertEqual(first.context["binding_key"], second.context["binding_key"])
        routes = first.context["fk_paths"]
        self.assertEqual(len(routes), 4)
        for restricted in (({0, 1}, {1, 2}), ({0}, {2}), ({1, 3}, {3, 1}), ({0}, {0})):
            issues = deepcopy(errors)
            for issue, allowed in zip(issues, restricted):
                issue.context.update(
                    fk_paths=tuple(routes[i] for i in sorted(allowed)), fk_extra=(), fk_direct=()
                )
            menu = fk_choices(sql, issues, db)
            self.assertEqual(len(menu), len(restricted[0] & restricted[1]))
            for p in menu:
                self.assertEqual(p.sql.count("`v`.label"), 2)
                self.assertFalse(validator.validate_sql(p.sql).errors)
            if restricted[0].isdisjoint(restricted[1]):
                self.assertFalse(self.recover(db, sql, issues))

    def recover(self, db, sql, errors):
        loop = RepairOrchestrator(None, "mysql", dialect_config=self.cfg, llm_client=object())
        loop.monitor = TemporalRepairMonitor(sql, errors, "mysql")
        loop.monitor.record_step(0, sql, errors)
        ctx = RepairContext("labels", sql, "db", db, validation_errors=errors)
        stamp = loop.monitor.ledger_stamp()
        plans = loop._recover_fk(ctx, [], [])
        self.assertEqual(stamp, loop.monitor.ledger_stamp())
        return plans

    def test_unrelated_spelling_does_not_erase_or_authorize_an_edit(self):
        db = catalog()
        validator = HierarchicalValidator(db, "mysql", dialect_config=self.cfg)
        for ref in ("i.label,i.labell", "i.labell,i.label"):
            sql = f"SELECT {ref} FROM item i WHERE i.extra>0"
            errors = validator.validate_sql(sql).errors
            self.assertEqual([e.context["fk_target"][1] for e in errors], ["label", "label"])
            before = deepcopy(errors)
            (p,) = fk_choices(sql, errors, db)
            self.assertIn("i.labell", p.sql)
            self.assertIn("`category`.label", p.sql)
            self.assertEqual(errors, before)
            self.assertIn(p.sql, [d.sql for d in self.recover(db, sql, errors)])
            loop = RepairOrchestrator(None, "mysql", dialect_config=self.cfg, llm_client=object())
            ok, info = loop._verify_repair_candidate(
                sql, p.sql, errors, SQLParser("mysql"), validator, True
            )
            self.assertTrue(ok)
            self.assertEqual(info["remaining_errors"], 1)
            self.assertEqual(info["new_errors_list"][0].context["reference"], "i.labell")
            self.assertIsNone(loop.last_verified_execution)
            self.assertTrue(
                check_frame(
                    sql,
                    p.sql.replace("extra>0", "extra>1"),
                    "mysql",
                    errors,
                    allow_restructure=True,
                    certified_lift=False,
                    terminal=False,
                    schema=db,
                )
            )

    def test_repeated_group_sites_and_forged_witness(self):
        db = graph()
        db.grouping_keys = {t: () for t in db.tables}
        validator = HierarchicalValidator(db, "mysql", dialect_config=self.cfg)
        blocked = "SELECT t.src, t.src, SUM(t.id) FROM t HAVING t.dst>0"
        issues = validator.validate_sql(blocked).errors
        # The unprojected HAVING read without an existing GROUP BY only
        # carries a diagnostic. Another site's grant must not authorize it.
        self.assertTrue(
            any(
                e.error_type == "MYSQL_HAVING_INPUT" and "group_site" not in e.context
                for e in issues
            )
        )
        self.assertFalse(final_plans(blocked, issues, db, self.cfg))
        existing = blocked.replace(" HAVING", " GROUP BY t.src HAVING")
        (explicit,) = final_plans(existing, validator.validate_sql(existing).errors, db, self.cfg)
        self.assertIn("GROUP BY t.src, `t`.`dst`", explicit.sql)
        sql = "SELECT t.src, t.dst, t.src, SUM(t.id) FROM t HAVING t.dst>0"
        errors = validator.validate_sql(sql).errors
        (p,) = final_plans(sql, errors, db, self.cfg)
        keys = parse_mysql_query(p.sql).args["group"].expressions
        self.assertEqual([(c.table, c.name) for c in keys], [("t", "src"), ("t", "dst")])
        self.assertFalse(validator.validate_sql(p.sql).errors)
        altered = deepcopy(errors)
        altered[0].context["group_site"] = ("t", "id")
        self.assertFalse(final_plans(sql, altered, db, self.cfg))
