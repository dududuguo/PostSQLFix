"""MySQL dialect adapter. Configuration supplies the rules and substitutions."""

from postsqlfix.diagnostics.dialect.base import DialectChecker
from postsqlfix.validation.mysql_rules import mysql_issues


class MySQLChecker(DialectChecker):
    def __init__(self, dialect: str = "mysql", *, config=None):
        super().__init__(dialect, config=config)

    def _get_sqlglot_dialect(self):
        return self.config.sqlglot_dialect

    def structural_issues(self, tree, sql, *, schema=None):
        return mysql_issues(tree, sql, self.config, schema=schema)

    def function_hints(self, tree, sql):
        from postsqlfix.validation.mysql_functions import hints

        return hints(sql, self.config, tree)
