"""PostgreSQL方言检测器"""

from typing import Dict, Set

import sqlglot
from sqlglot import exp
from sqlglot.tokens import TokenType

from postsqlfix.diagnostics.base import DiagnosticResult, DiagnosticSeverity

from .base import DialectChecker


class PostgreSQLChecker(DialectChecker):
    """PostgreSQL方言检测器"""

    def __init__(self, dialect: str = "postgresql", *, config=None):
        super().__init__(dialect, config=config)

    def configured_calls(self, tree, sql):
        # SQLGlot rewrites some function names (e.g. IFNULL -> COALESCE).
        # Require a call in the AST and the original unquoted spelling.
        tokens = sqlglot.tokenize(sql, read="postgres")
        names = {
            t.text.upper()
            for i, t in enumerate(tokens[:-1])
            if tokens[i + 1].token_type == TokenType.L_PAREN
            and t.token_type not in (TokenType.IDENTIFIER, TokenType.STRING)
            and (i == 0 or tokens[i - 1].token_type != TokenType.DOT)
        }
        for node in tree.find_all(exp.Func):
            if isinstance(node.parent, exp.Dot):
                continue
            name = node.name.upper() if isinstance(node, exp.Anonymous) else node.sql_name()
            if isinstance(node, exp.Coalesce) and "IFNULL" in names:
                name = "IFNULL"
            if name not in names:
                continue
            spec = self.config.get_incompatible_function_info(name)
            if not spec:
                continue
            names.remove(name)
            yield DiagnosticResult(
                severity=DiagnosticSeverity(spec.get("severity", "error")),
                category="dialect",
                issue_type="FUNCTION_INCOMPATIBLE",
                message=f"{name} is not a built-in PostgreSQL function",
                suggestion=spec.get("alternative"),
            )

    @property
    def dialect_name(self) -> str:
        return "PostgreSQL"

    def _get_sqlglot_dialect(self) -> str:
        return "postgres"

    def _build_function_registry(self) -> Dict[str, Dict]:
        return {
            "CONCAT": {"supported": True, "note": "Use || operator preferred"},
            "SUBSTRING": {"supported": True},
            "LENGTH": {"supported": True},
            "COALESCE": {"supported": True},
            "CURRENT_DATE": {"supported": True},
            "CURRENT_TIMESTAMP": {"supported": True},
            "STRING_AGG": {"supported": True},
            "ARRAY_AGG": {"supported": True},
            "GENERATE_SERIES": {"supported": True},
            "IFNULL": {"supported": False, "alternative": "COALESCE"},
            "GROUP_CONCAT": {"supported": False, "alternative": "STRING_AGG"},
        }

    def _build_type_cast_registry(self) -> Dict[str, str]:
        return {
            "INTEGER": "Integer type",
            "INT": "Integer type",
            "BIGINT": "Big integer",
            "NUMERIC": "Arbitrary precision",
            "DECIMAL": "Decimal type",
            "REAL": "Single precision floating point",
            "FLOAT4": "Single precision floating point",
            "DOUBLE_PRECISION": "Double precision floating point",
            "DOUBLE PRECISION": "Double precision floating point",
            "FLOAT8": "Double precision floating point",
            "FLOAT": "Floating point number",
            "VARCHAR": "Variable length string",
            "TEXT": "Unlimited length string",
            "DATE": "Date type",
            "TIMESTAMP": "Timestamp type",
            "BOOLEAN": "Boolean type",
            "JSON": "JSON type",
            "JSONB": "Binary JSON",
        }

    def _build_reserved_keywords(self) -> Set[str]:
        return {
            "ALL",
            "AND",
            "ANY",
            "AS",
            "ASC",
            "BETWEEN",
            "BY",
            "CASE",
            "CAST",
            "CHECK",
            "COLUMN",
            "CONSTRAINT",
            "CREATE",
            "CROSS",
            "CURRENT_DATE",
            "CURRENT_TIME",
            "CURRENT_TIMESTAMP",
            "DEFAULT",
            "DELETE",
            "DESC",
            "DISTINCT",
            "DROP",
            "ELSE",
            "END",
            "EXCEPT",
            "EXISTS",
            "FALSE",
            "FETCH",
            "FOR",
            "FOREIGN",
            "FROM",
            "FULL",
            "GROUP",
            "HAVING",
            "IN",
            "INNER",
            "INSERT",
            "INTERSECT",
            "INTO",
            "IS",
            "JOIN",
            "KEY",
            "LEFT",
            "LIKE",
            "LIMIT",
            "NATURAL",
            "NOT",
            "NULL",
            "ON",
            "OR",
            "ORDER",
            "OUTER",
            "PRIMARY",
            "REFERENCES",
            "RIGHT",
            "SELECT",
            "TABLE",
            "THEN",
            "TO",
            "TRUE",
            "UNION",
            "UNIQUE",
            "UPDATE",
            "USING",
            "VALUES",
            "WHEN",
            "WHERE",
            "WITH",
            "USER",
            "ORDER",
        }

    def _get_incompatible_functions(self) -> Dict[str, Dict]:
        """PostgreSQL不支持的函数"""
        return {
            "IFNULL": {
                "alternative": "COALESCE(expr, default_value)",
                "example": "COALESCE(column, 0)",
            },
            "GROUP_CONCAT": {
                "alternative": "STRING_AGG(column, ',' ORDER BY column)",
                "example": "STRING_AGG(name, ', ' ORDER BY name)",
            },
        }

    def _quote_identifier(self, identifier: str) -> str:
        """PostgreSQL使用双引号"""
        return f'"{identifier}"'
