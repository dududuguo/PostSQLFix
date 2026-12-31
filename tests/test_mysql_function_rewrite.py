"""Offline regression cases for mysql function rewrite."""

import io
import re
import unittest
from contextlib import redirect_stdout
from pathlib import Path
from unittest.mock import Mock

from postsqlfix.api.validator_api import verified_output
from postsqlfix.core.cqs import FormalSchema
from postsqlfix.core.sql_parser import parse_mysql_query
from postsqlfix.diagnostics.dialect.loader import DialectConfig, load_dialect_config
from postsqlfix.repair.mysql_grouped_window import window_range
from postsqlfix.repair.repair_context import RepairContext
from postsqlfix.repair.repair_orchestrator import RepairOrchestrator
from postsqlfix.validation.mysql_rules import apply_mysql_edits
from postsqlfix.validation.validator import HierarchicalValidator

TABLE = Path(__file__).parent / "fixtures/function-rewrite.tsv"
NAMING = {"bare": "{}", "quoted": "`{}`", "qualified": "db.{}"}
GAPS = {"none": [""], "space": [" ", "\n\t"], "comment": ["/*c*/", " -- c\n"]}
ARGS = {
    "plain": ["a", " t.a + b ", "NULL", "(SELECT b)", "CONCAT(a, ')')", "a /* DISTINCT */"],
    "distinct": ["DISTINCT a", " distinct (a)", "DISTINCTROW a"],
    "star": ["*"],
    "other": ["SELECT 1", "a ORDER BY b", "t.*", "DISTINCT *"],
    "empty": [""],
    "many": ["a, b", "DISTINCT a, b"],
}


class FunctionRewrite(unittest.TestCase):
    def setUp(self):
        self.schema = FormalSchema({"t"}, {"t": {"a", "b"}}, {}, [], {})
        with redirect_stdout(io.StringIO()):
            self.beaver = load_dialect_config("mysql", profile="beaver")

    def issues(self, sql, config=None):
        with redirect_stdout(io.StringIO()):
            v = HierarchicalValidator(self.schema, "mysql", dialect_config=config or self.beaver)
            return [e for e in v.validate_sql(sql).errors if e.error_type == "MYSQL_STATISTIC"]

    def test_reference_decisions(self):
        rows = [r.split("\t") for r in TABLE.read_text(encoding="utf8").splitlines()]
        self.assertEqual(len(rows), 270)
        renames = {r[0]: {"rename": r[1]} for r in rows}
        config = DialectConfig(
            {"dialect_name": "MySQL", "sqlglot_dialect": "mysql", "function_rewrites": renames}
        )
        for source, target, naming, gap, args, decision, name, _ in rows:
            for space in GAPS[gap]:
                for arg in ARGS[args]:
                    sql = f"SELECT 'x', {NAMING[naming].format(source)}{space}({arg}) AS v FROM t"
                    with self.subTest(sql=sql):
                        found = self.issues(sql, config)
                        self.assertEqual(len(found), decision != "ignore")
                        expected = (
                            f"SELECT 'x', {name}({arg}) AS v FROM t" if decision == "edit" else None
                        )
                        self.assertEqual(apply_mysql_edits(sql, found), expected)

    def test_quoted_range_is_a_stored_function(self):
        for sql, count in [
            ("SELECT RANGE(a) AS v FROM t", 1),
            ("SELECT `RANGE`(a) AS v FROM t", 0),
            ("SELECT db.RANGE(a) AS v FROM t", 0),
        ]:
            self.assertEqual(len(self.issues(sql)), count, sql)
        sql = "SELECT {}(t.a) OVER (PARTITION BY t.b) AS v FROM t"
        self.assertIsNotNone(window_range(parse_mysql_query(sql.format("RANGE")), self.beaver))
        self.assertIsNone(window_range(parse_mysql_query(sql.format("`RANGE`")), self.beaver))

    def repair(self, sql, drafts=()):
        def execute(q):
            if re.search(r"\bVAR(IANCE)?(\s+\(|/\*.*?\*/\s*\(|\(\s*(DISTINCT\b|\*))", q, re.I):
                return None, "1064 (42000): syntax"
            if re.search(r"\bVAR\(", q, re.I):
                return None, "1305 (42000): FUNCTION VAR does not exist"
            return [(1,)], None

        db, llm = Mock(), Mock()
        db.execute.side_effect = execute
        llm.fix_sql.side_effect = [*drafts, *[sql] * 5]
        ctx = RepairContext("variance", sql, "db", self.schema, execution_error="1305")
        with redirect_stdout(io.StringIO()):
            loop = RepairOrchestrator(db, "mysql", dialect_config=self.beaver, llm_client=llm)
            loop.repair(ctx)
            out = verified_output(sql, "1305", ctx.current_sql, loop, db)
        return out, loop, [c.args[0] for c in db.execute.call_args_list]

    def test_spacing_is_repaired_without_a_model(self):
        for sql in ("SELECT VAR(a) AS v FROM t", "SELECT VAR (a) AS v FROM t"):
            out, loop, executed = self.repair(sql)
            self.assertEqual(out, ("SELECT VARIANCE(a) AS v FROM t", None))
            self.assertEqual(executed, ["SELECT VARIANCE(a) AS v FROM t"])
            self.assertEqual((loop.audit["accepted"], len(loop.monitor.resolved)), (1, 1))
            loop.llm_client.fix_sql.assert_not_called()

    def test_distinct_is_never_proposed_or_dropped_automatically(self):
        sql = "SELECT VAR(DISTINCT a) AS v FROM t"
        out, loop, executed = self.repair(sql)
        self.assertEqual(out, (sql, "1305"))
        self.assertEqual(executed, [])
        self.assertEqual((loop.audit["accepted"], len(loop.monitor.resolved)), (0, 0))
        (issue,) = self.issues(sql)
        self.assertIn("does not accept DISTINCT", issue.suggestion)


if __name__ == "__main__":
    unittest.main()
