import io
import unittest
from contextlib import redirect_stdout
from unittest.mock import Mock

from postsqlfix.core.cqs import FormalSchema
from postsqlfix.core.sql_parser import SQLParser
from postsqlfix.diagnostics.dialect.loader import load_dialect_config
from postsqlfix.repair.mysql_canonical import canonical
from postsqlfix.repair.mysql_close import engine_confirms, exact_plan
from postsqlfix.repair.repair_context import RepairContext
from postsqlfix.repair.repair_orchestrator import RepairOrchestrator
from postsqlfix.validation.validator import HierarchicalValidator


class LimitedMembershipTests(unittest.TestCase):
    target = "MYSQL_LIMIT_MEMBERSHIP"
    code = "Error executing SQL: 1235 (42000): This version of MySQL doesn't yet support 'LIMIT & IN/ALL/ANY/SOME subquery'"
    other = "1235 (42000): This version of MySQL doesn't yet support 'DISTINCT window functions'"
    inner = "SELECT y FROM u WHERE u.k=t.k ORDER BY y DESC LIMIT 2 OFFSET 1"
    q = "SELECT x FROM t WHERE t.x NOT IN (" + inner + ")"
    fixed = "SELECT x FROM t WHERE t.x NOT IN (SELECT * FROM (" + inner + ") AS _pf_limit)"

    def setUp(self):
        self.cfg = load_dialect_config("mysql", profile="beaver")
        columns = {"t": {"k", "x"}, "u": {"k", "y"}}
        self.schema = FormalSchema(
            set(columns), columns, {}, [], {(t, c): "int" for t in columns for c in columns[t]}
        )
        self.validator = HierarchicalValidator(self.schema, "mysql", dialect_config=self.cfg)

    def test_only_delimiters(self):
        for q, fixed in [
            (self.q, self.fixed),
            (self.q + ";", self.fixed + ";"),
            (self.q.replace("NOT IN", "IN"), self.fixed.replace("NOT IN", "IN")),
            (self.q + " AND x IN (1,2)", self.fixed + " AND x IN (1,2)"),
            (
                self.q + " OR t.x IN (" + self.inner + ")",
                self.fixed + " OR t.x IN (SELECT * FROM (" + self.inner + ") AS _pf_limit)",
            ),
        ]:
            self.assertEqual(canonical(q, self.target, self.cfg), ("limited_in", fixed))
            self.assertIsNone(canonical(fixed, self.target, self.cfg))

    def test_exclusions(self):
        self.assertIsNone(canonical(self.q, self.target, load_dialect_config("mysql")))
        for q in (
            self.q.replace("SELECT y", "SELECT *"),
            self.q.replace("SELECT y", "SELECT y,k"),
            self.q.replace("ORDER BY y DESC", ""),
            self.q.replace("y DESC", "RAND()"),
            self.q.replace("IN (", "IN (/* keep */ "),
            self.q.replace("FROM t", "FROM t AS _PF_LIMIT"),
            self.q.replace("NOT IN", "= ANY"),
            self.q.replace("LIMIT 2", "LIMIT ?"),
            self.q.replace("SELECT x FROM t WHERE", "SELECT"),
            self.q + "; SELECT 1",
        ):
            self.assertIsNone(canonical(q, self.target, self.cfg), q)

    def test_exact_plan(self):
        errors = self.validator.validate_sql(self.q).errors
        self.assertEqual({e.error_type for e in errors}, {self.target})
        self.assertTrue(engine_confirms(self.code, errors))
        for err in ("1235", self.other, "1054", None, self.code.replace("1235", "1054")):
            self.assertFalse(engine_confirms(err, errors))
        for candidate in (
            self.fixed,
            self.fixed.replace("2 OFFSET", "1 OFFSET"),
            self.fixed.replace("DESC", "ASC"),
            self.fixed.replace("NOT ", ""),
            self.fixed.replace("u.k=t.k", "u.k=u.k"),
            self.fixed + " OR 1=1",
        ):
            self.assertEqual(
                exact_plan(self.q, candidate, errors, self.schema, "limited_in", self.cfg),
                candidate == self.fixed,
            )

    def test_authority_and_receipt(self):
        for initial, after, ok in [
            (self.code, None, True),
            (self.code, "1054", False),
            (self.other, None, False),
            (None, None, False),
        ]:
            engine = Mock()

            def execute(q):
                error = initial if q == self.q else after
                return (None, error) if error else ([(0,)], None)

            engine.execute.side_effect = execute
            client = Mock()
            client.fix_sql.return_value = "give up"
            runner = RepairOrchestrator(
                engine, "mysql", llm_client=client, dialect_config=self.cfg, k_max=1
            )
            ctx = RepairContext("test", self.q, "db", self.schema, execution_error=self.code)
            with redirect_stdout(io.StringIO()):
                runner.repair(ctx)
            self.assertEqual(ctx.current_sql, self.fixed if ok else self.q, runner.audit)
            self.assertIsNone(getattr(runner, "_role_grant", None))
            self.assertLessEqual(runner.audit["attempts"], 1)
            if ok:
                client.fix_sql.assert_not_called()
                self.assertEqual(runner.audit["events"][0]["proposal"], "limited_in")
            else:
                valid, _ = runner._verify_repair_candidate(
                    self.q,
                    self.fixed,
                    ctx.validation_errors,
                    SQLParser("mysql"),
                    self.validator,
                    True,
                    closing="limited_in",
                )
                self.assertFalse(valid)
