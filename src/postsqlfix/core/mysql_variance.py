"""Keep MySQL variance spellings distinct in the edit frame and generator.

SQLGlot 27.14.0 maps VAR_SAMP and VARIANCE to the same node, and emits
VARIANCE_POP for VAR_POP. Keep these overrides local to this parser.
"""

from sqlglot import exp
from sqlglot.dialects.mysql import MySQL
from sqlglot.tokens import TokenType

from postsqlfix.diagnostics.dialect.native_parser import MySQLParser


class MySQLSampleVariance(exp.Variance):
    _sql_names = ["VAR_SAMP"]


class MySQLPopulationVariance(exp.VariancePop):
    _sql_names = ["VAR_POP"]


class MySQLSampleAlias(exp.Variance):
    _sql_names = ["VARIANCE_SAMP"]


class MySQLQueryParser(MySQLParser):
    # Preserve the distinction when the default parser collapses the names.
    FUNCTIONS = {
        **MySQL.Parser.FUNCTIONS,
        "VAR_SAMP": MySQLSampleVariance.from_arg_list,
        "VAR_POP": MySQLPopulationVariance.from_arg_list,
        "VARIANCE_SAMP": MySQLSampleAlias.from_arg_list,
    }

    def _parse_function_call(
        self, functions=None, anonymous=False, optional_parens=True, any_token=False
    ):
        if (
            self._curr
            and self._curr.token_type == TokenType.IDENTIFIER
            and self._curr.text.upper()
            in {"VARIANCE", "VAR_POP", "VAR_SAMP", "VARIANCE_POP", "VARIANCE_SAMP"}
        ):
            anonymous = True
        return super()._parse_function_call(functions, anonymous, optional_parens, any_token)


def parse_variance_sql(sql):
    dialect = MySQL()
    return MySQLQueryParser(dialect=dialect).parse(dialect.tokenize(sql), sql)
