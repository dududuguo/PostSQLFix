import unittest
from contextlib import redirect_stdout
from io import StringIO
from unittest.mock import Mock

from postsqlfix.core.cqs import FormalSchema
from postsqlfix.diagnostics.dialect.loader import DialectConfig, load_dialect_config
from postsqlfix.diagnostics.dialect.mysql import MySQLChecker
from postsqlfix.repair.dialect_aware_fixer import DialectAwareFixer
from postsqlfix.repair.repair_context import RepairContext
from postsqlfix.repair.repair_orchestrator import RepairOrchestrator
from postsqlfix.validation.validator import HierarchicalValidator


class ConfigTests(unittest.TestCase):
    def setUp(self):
        self.schema = FormalSchema({"t"}, {"t": {"a"}}, {}, [], {})
        self.default = load_dialect_config("mysql")
        self.beaver = load_dialect_config("mysql", profile="beaver")

    def test_profile_cannot_mutate_mysql_defaults(self):
        sql = "SELECT VAR(a) AS v FROM t"
        for config, count in [(self.default, 0), (self.beaver, 1), (self.default, 0)]:
            checker = MySQLChecker(config=config)
            self.assertEqual(len(checker.check(sql)), count)
            v = HierarchicalValidator(self.schema, "mysql", dialect_config=config)
            self.assertEqual(len(v.validate_sql(sql).errors), count)
        with self.assertRaises(ValueError):
            load_dialect_config("sqlite", profile="beaver")

    def test_one_mapping_drives_diagnostics_proposal_and_monitor(self):
        config = DialectConfig(
            {
                "dialect_name": "MySQL",
                "sqlglot_dialect": "mysql",
                "function_rewrites": {"OLDAVG": {"rename": "AVG"}},
            }
        )
        sql = "SELECT OLDAVG(a) AS v FROM t"
        fixed = "SELECT AVG(a) AS v FROM t"
        self.assertEqual(
            DialectAwareFixer("mysql", dialect_config=config).check_and_fix(sql)[0], fixed
        )
        db, llm = Mock(), Mock()
        db.execute.return_value = ([(10,)], None)
        loop = RepairOrchestrator(db, "mysql", dialect_config=config, llm_client=llm)
        ctx = RepairContext(
            "average", sql, "fixture", self.schema, execution_error="unknown function"
        )
        with redirect_stdout(StringIO()):
            loop.repair(ctx)
        self.assertEqual(ctx.current_sql, fixed)
        self.assertEqual(len(loop.monitor.resolved), 1)
        db.execute.assert_called_once_with(fixed)
        llm.fix_sql.assert_not_called()

    def test_do_not_rewrite_unrelated_tokens(self):
        fixer = DialectAwareFixer("mysql", dialect_config=self.beaver)
        for sql in (
            "SELECT 'VAR(a)', util.VAR(a) FROM t /* VAR(a) */",
            "SELECT VAR(a,b) FROM t",
            "WITH var(a) AS (SELECT a FROM t) SELECT a FROM var",
        ):
            self.assertEqual(fixer.check_and_fix(sql)[0], sql)

    def test_non_template_sql_is_rejected_at_config_load(self):
        with self.assertRaises(ValueError):
            DialectConfig(
                {
                    "dialect_name": "MySQL",
                    "sqlglot_dialect": "mysql",
                    "function_rewrites": {"F": {"rename": "AVG(a) FROM t"}},
                }
            )
