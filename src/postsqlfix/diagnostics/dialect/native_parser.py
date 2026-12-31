"""Preserve source argument counts before SQLGlot canonicalizes aliases."""

from sqlglot import exp
from sqlglot.dialects.mysql import MySQL
from sqlglot.dialects.postgres import Postgres
from sqlglot.tokens import TokenType


class _SourceCalls:
    def validate_expression(self, expression, args=None):
        if args is not None and isinstance(expression, exp.Func):
            expression.meta["source_argc"] = len(args)
        return super().validate_expression(expression, args)


class MySQLParser(_SourceCalls, MySQL.Parser):
    def _parse_assignment(self, *args, **kwargs):
        # SQLGlot 27 resumes the grouping list after WITH ROLLUP, treating
        # the next clause keyword as one more grouping expression.
        if (
            self._index >= 2
            and self._curr
            and self._curr.token_type in self.QUERY_MODIFIER_TOKENS
            and self._prev.token_type == TokenType.ROLLUP
            and self._tokens[self._index - 2].token_type == TokenType.WITH
        ):
            return None
        return super()._parse_assignment(*args, **kwargs)


class PostgresParser(_SourceCalls, Postgres.Parser):
    pass


def native_reader(name):
    dialect, parser = {"mysql": (MySQL, MySQLParser), "postgres": (Postgres, PostgresParser)}[name]
    instance = dialect()
    instance.PRESERVE_ORIGINAL_NAMES = True
    instance.parser_class = parser
    return instance
