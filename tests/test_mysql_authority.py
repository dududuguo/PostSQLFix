"""Offline regression cases for mysql authority."""

import io
import unittest
from contextlib import redirect_stdout
from pathlib import Path
from unittest.mock import Mock

from postsqlfix.core.cqs import FormalSchema
from postsqlfix.core.sql_parser import SQLParser
from postsqlfix.diagnostics.dialect.loader import DialectConfigLoader
from postsqlfix.repair.repair_context import RepairContext
from postsqlfix.repair.repair_orchestrator import RepairOrchestrator
from postsqlfix.validation.mysql_functions import confirmed_issue, route
from postsqlfix.validation.mysql_rules import apply_mysql_edits
from postsqlfix.validation.validator import HierarchicalValidator


def missing(name):
    return f"Error executing SQL: 1305 (42000): FUNCTION example.{name} does not exist"


def edit(sql, config, error):
    issue = confirmed_issue(sql, config, error, error)
    return apply_mysql_edits(sql, [issue]) if issue else None


class Authority(unittest.TestCase):
    def setUp(self):
        self.schema = FormalSchema({"t"}, {"t": {"a", "b"}}, {}, [], {})
        self.loader = DialectConfigLoader()
        with redirect_stdout(io.StringIO()):
            self.cfg = self.loader.load("mysql", profile="beaver")
            self.validator = HierarchicalValidator(self.schema, "mysql", dialect_config=self.cfg)

    def test_reference_decisions(self):
        lines = (
            Path(__file__)
            .with_name("fixtures")
            .joinpath("mysql-authority.tsv")
            .read_text()
            .splitlines()
        )
        self.assertEqual(len(set(lines)), 64)
        for row in lines:
            *bits, want = row.split()
            self.assertEqual(route(*(bit == "1" for bit in bits)), want)

    def test_effective_config(self):
        for profile in [None, "beaver", None]:
            with redirect_stdout(io.StringIO()):
                cfg = self.loader.reload("mysql", profile=profile)
            self.assertFalse(set(cfg.compatible_functions) & set(cfg.incompatible_functions))
            self.assertTrue({"EXTRACT", "IFNULL"} <= cfg.compatible_functions.keys())
            self.assertFalse({"EXTRACT", "IFNULL", "TOP", "||"} & cfg.incompatible_functions.keys())
            self.assertNotIn("KEYWORD_NAME", cfg.reserved_keywords)
            self.assertTrue(all(type(v) is bool for v in cfg.structural_rules.values()))
            self.assertEqual(len(cfg.function_rewrites), 4 if profile else 0)
        self.assertFalse(self.validator.validate_sql("SELECT a AS KEYWORD_NAME FROM t").errors)
        self.assertFalse(self.validator.validate_sql("SELECT IFNULL(a,0) FROM t").warnings)

    def test_advertised_dialects_are_live_configs(self):
        # The loader enumerates the directory. A dated backup used to
        # appear as an additional engine in the public list.
        names = set(self.loader.list_available_dialects())
        self.assertNotIn("postgresql-old", names)
        self.assertTrue({"mysql", "sqlite", "postgres", "postgresql"} <= names)
        with redirect_stdout(io.StringIO()):
            for key in names:
                config = self.loader.load(key)
                self.assertEqual(config.sqlglot_dialect, {"postgresql": "postgres"}.get(key, key))

    def test_reviewed_metadata_cannot_override_or_grant(self):
        self.loader.rule_dir = Path(__file__).parent / "fixtures" / "rules"
        base = {
            "compatible_functions": {"IFNULL": {}},
            "incompatible_functions": {"STRING_AGG": {"repair": "group_concat"}},
            "approved_learned_files": ["shadow.yaml", "override.yaml"],
        }
        merged = self.loader._merge_learned_rules("mysql", base)
        self.assertEqual(
            merged["incompatible_functions"], {"STRING_AGG": {"repair": "group_concat"}}
        )
        self.assertNotIn("reserved_keywords", merged)
        for bad in ["../foo.yaml", "not-real.yaml", "invalid.yaml/../x"]:
            with self.assertRaises(ValueError):
                self.loader._merge_learned_rules("mysql", {"approved_learned_files": [bad]})

    def test_catalog_hint_is_not_a_blocking_error_or_an_edit(self):
        q = "SELECT DATE_PART('year', a) FROM t"
        (hint,) = self.validator.dialect_checker.check(q)
        self.assertEqual((hint.issue_type, hint.severity.value), ("MYSQL_FUNCTION_HINT", "warning"))
        result = self.validator.validate_sql(q)
        self.assertEqual(result.errors, [])
        self.assertEqual([x.error_type for x in result.warnings], ["MYSQL_FUNCTION_HINT"])
        self.assertIsNone(apply_mysql_edits(q, result.warnings))
        self.assertFalse(
            self.validator.dialect_checker.check("SELECT db.DATE_PART('year',a) FROM t")
        )

    def test_function_gap_and_comment_are_not_interchangeable(self):
        failure = "1630 (42000): FUNCTION example.COUNT does not exist"
        self.assertIsNone(edit("SELECT COUNT/*keep*/(a) FROM t", self.cfg, failure))
        self.assertIsNone(edit("SELECT db.COUNT (a) FROM t", self.cfg, failure))
        self.assertIsNone(edit("SELECT COUNT(a) FROM t", self.cfg, failure))
        self.assertIsNone(edit("SELECT COUNT(a), COUNT (b) FROM t", self.cfg, failure))
        for expr in ("@VAR(a)", "RANGE(t.*)", "VAR(t.*)", "VAR(DISTINCTROW a)"):
            sql = f"SELECT {expr} FROM t"
            self.assertIsNone(apply_mysql_edits(sql, self.validator.validate_sql(sql).errors))

    def test_only_bare_and_confirmed(self):
        e = missing("DATE_PART")
        for expr in [
            "db.DATE_PART('year',a)",
            "`DATE_PART`('year',a)",
            "'DATE_PART(a)'",
            "a /* DATE_PART('year',a) */",
            "a AS `DATE_PART`",
        ]:
            self.assertIsNone(edit("SELECT " + expr + " FROM t", self.cfg, e), expr)
        for expr in [
            "DATE_PART('year',a),DATE_PART('month',b)",
            "db.DATE_PART('year',a), DATE_PART('year',b)",
            "DATE_PART('year',a), `DATE_PART`('year',b)",
            "DATE_PART('year',a), AGE(b)",
            "DATE_PART('unsupported',a)",
            "DATE_PART('year',a+b)",
            "DATE_PART('year',/*keep*/a)",
            "DATE_PART('year',a,b)",
            "DATE_PART('year',NOW())",
        ]:
            self.assertIsNone(edit("SELECT " + expr + " FROM t", self.cfg, e), expr)
        for err in [
            None,
            "1305",
            missing("AGE"),
            "TimeoutError: " + e,
            e + " junk",
            e.replace("42000", "HY000"),
        ]:
            self.assertIsNone(edit("SELECT DATE_PART('year',a) FROM t", self.cfg, err))
        for name, args in [
            ("STRING_AGG", "DISTINCT a,','"),
            ("TO_DATE", "a,'MM/DD/YYYY'"),
            ("TO_TIMESTAMP", "a"),
            ("TO_CHAR", "a,'TZ'"),
            ("TO_TIMESTAMP", "4000000000"),
            ("AGE", "a,b"),
            ("GENERATE_SERIES", "1,5"),
        ]:
            q = f"SELECT {name}({args}) FROM t"
            self.assertIsNone(edit(q, self.cfg, missing(name)))

    def test_exact_source(self):
        for name, args, result in [
            ("DATE_PART", "'year',t.a", "EXTRACT(YEAR FROM t.a)"),
            ("STRING_AGG", "t.a,', '", "GROUP_CONCAT(t.a SEPARATOR ', ')"),
            ("TO_CHAR", "a,'YYYY'", "DATE_FORMAT(a, '%Y')"),
            ("TO_DATE", "a,'YYYY-MM-DD'", "STR_TO_DATE(a, '%Y-%m-%d')"),
            ("TO_TIMESTAMP", "1609459200", "FROM_UNIXTIME(1609459200)"),
            ("DATE_TRUNC", "'month',a", "CAST(DATE_FORMAT(a, '%Y-%m-01') AS DATETIME)"),
        ]:
            pattern = "SELECT /*保留*/ {} AS result FROM t WHERE b > 1 LIMIT 5"
            src = pattern.format(f"{name}({args})")
            self.assertEqual(edit(src, self.cfg, missing(name)), pattern.format(result))

    def run_case(self, sql, supplied, answers, **kwargs):
        db, llm = Mock(), Mock()
        db.execute.side_effect = answers
        ctx = RepairContext("q", sql, "example", self.schema, execution_error=supplied)
        with redirect_stdout(io.StringIO()):
            loop = RepairOrchestrator(
                db, "mysql", llm_client=llm, dialect_config=self.cfg, **kwargs
            )
            loop.repair(ctx)
        self.assertFalse(llm.method_calls)
        return loop, ctx, db

    def test_live_confirmation_and_fail_closed(self):
        q = "SELECT DATE_PART('year', a) FROM t"
        e = missing("DATE_PART")
        for actual in [
            ([(1,)], None),
            (None, "No result returned"),
            (None, "timeout"),
            (None, missing("AGE")),
            (None, "2006 (HY000): server has gone away"),
        ]:
            loop, ctx, db = self.run_case(q, e, [actual])
            self.assertEqual(
                (ctx.current_sql, loop.audit["attempts"], db.execute.call_count), (q, 0, 1)
            )
        loop, ctx, db = self.run_case(q, e, [(None, e), (None, "1064 (42000): syntax")])
        self.assertEqual(ctx.current_sql, q)
        self.assertEqual((loop.audit["attempts"], loop.audit["rejected"]), (1, 1))
        self.assertFalse(loop.monitor.resolved)
        self.assertIsNone(loop.last_verified_execution)
        loop, ctx, db = self.run_case(q, e, [(None, e), (None, "timeout")], k_max=1)
        self.assertEqual((ctx.current_sql, loop.audit["attempts"]), (q, 1))
        self.assertTrue(loop.audit["budget_hits"]["total"])

    def test_grant_cannot_be_reused_or_widened(self):
        q = "SELECT DATE_PART('year', a) FROM t WHERE b>0"
        e = missing("DATE_PART")
        loop, ctx, db = self.run_case(q, e, [(None, e), (None, "timeout")], k_max=1)
        self.assertEqual(len(ctx.validation_errors), 1)
        expected = "SELECT EXTRACT(YEAR FROM a) FROM t WHERE b>0"
        for candidate in [
            expected.split(" WHERE")[0],
            expected.replace("YEAR", "DAY"),
            expected + " LIMIT 1",
        ]:
            ok, _ = loop._verify_repair_candidate(
                q, candidate, ctx.validation_errors, SQLParser("mysql"), self.validator
            )
            self.assertFalse(ok)
        loop.sql_executor = Mock()
        ok, _ = loop._verify_repair_candidate(
            q, expected, ctx.validation_errors, SQLParser("mysql"), self.validator
        )
        self.assertFalse(ok)
        self.assertEqual(db.execute.call_count, 2)
        self.assertFalse(loop.monitor.resolved)

    def test_receipt_wrapper_is_optional_but_database_name_is_not(self):
        q = "SELECT DATE_PART('year', a) FROM t"
        raw = "1305 (42000): FUNCTION example.DATE_PART does not exist"
        wrapped = missing("DATE_PART")
        for supplied, observed in [(raw, wrapped), (wrapped, raw)]:
            with self.subTest(supplied=supplied):
                loop, ctx, db = self.run_case(q, supplied, [(None, observed), ([(1,)], None)])
                self.assertEqual(ctx.current_sql, "SELECT EXTRACT(YEAR FROM a) FROM t")
                self.assertEqual((loop.audit["accepted"], db.execute.call_count), (1, 2))
        for stale in [
            raw.replace("example.", "other."),
            raw.replace("42000", "HY000"),
            raw.replace("1305", "1630"),
            raw + " extra",
        ]:
            self.assertIsNone(confirmed_issue(q, self.cfg, wrapped, stale))
            loop, ctx, db = self.run_case(q, wrapped, [(None, stale)])
            self.assertEqual(
                (ctx.current_sql, loop.audit["attempts"], db.execute.call_count), (q, 0, 1)
            )

    def test_initial_callback_cannot_transfer_the_receipt(self):
        from postsqlfix.api.validator_api import verified_output

        for q, error in [
            ("SELECT DATE_PART('year', a) FROM t", missing("DATE_PART")),
            ("SELECT a AS rank FROM t", "1064 (42000): syntax error"),
        ]:
            for field in ("executor", "current_sql", "original_sql", "db_id", "schema"):
                with self.subTest(sql=q, field=field):
                    db, other, llm = Mock(), Mock(), Mock()
                    other.execute.return_value = ([(1,)], None)
                    ctx = RepairContext("q", q, "example", self.schema)
                    loop = RepairOrchestrator(db, "mysql", dialect_config=self.cfg, llm_client=llm)

                    def observe_original(sql):
                        if field == "executor":
                            loop.sql_executor = other
                        else:
                            setattr(
                                ctx, field, {"db_id": "other", "schema": Mock()}.get(field, q + " ")
                            )
                        return None, error

                    db.execute.side_effect = observe_original
                    with redirect_stdout(io.StringIO()):
                        loop.repair(ctx)
                    self.assertEqual(loop.audit["stop"], "unavailable")
                    self.assertEqual(
                        (ctx.current_sql, ctx.original_sql, loop.audit["attempts"]), (q, q, 0)
                    )
                    self.assertEqual(ctx.db_id, "example")
                    self.assertIs(ctx.schema, self.schema)
                    self.assertIsNone(loop.last_verified_execution)
                    self.assertIsNone(loop._mysql_function_grant)
                    self.assertEqual(
                        verified_output(q, error, ctx.current_sql, loop, loop.sql_executor),
                        (q, error),
                    )
                    db.execute.assert_called_once_with(q)
                    other.execute.assert_not_called()
                    self.assertFalse(llm.method_calls)

    def test_real_violation_retired_once(self):
        q = "SELECT COUNT (a) FROM t"
        e = "1630 (42000): FUNCTION example.COUNT does not exist"
        loop, ctx, db = self.run_case(q, None, [(None, e), ([(2,)], None)])
        self.assertEqual(ctx.current_sql, "SELECT COUNT(a) FROM t")
        self.assertEqual([c.args[0] for c in db.execute.call_args_list], [q, ctx.current_sql])
        self.assertEqual(
            (loop.audit["attempts"], loop.audit["accepted"], len(loop.monitor.resolved)), (1, 1, 1)
        )
        self.assertEqual(loop.last_verified_execution, (ctx.current_sql, None))
        self.assertEqual(len(loop.monitor.steps), 2)

    def test_diagnostic_only(self):
        for name, args in [("AGE", "a,b"), ("GENERATE_SERIES", "1,3")]:
            q = f"SELECT {name}({args}) FROM t"
            e = missing(name)
            loop, ctx, db = self.run_case(q, e, [(None, e)])
            self.assertEqual(loop.audit["stop"], "function_diagnostic_only")
            self.assertEqual(ctx.current_sql, q)
            self.assertEqual(len(ctx.validation_errors), 1)
            self.assertNotIn("mysql_edit", ctx.validation_errors[0].context)
            self.assertFalse(loop.monitor.resolved)
            self.assertEqual(db.execute.call_count, 1)
