"""SQLite方言检测器"""

import re
from copy import copy
from typing import Dict, Set

from sqlglot import exp

from postsqlfix.diagnostics.error_model import ValidationError

from .base import DialectChecker


def postfix_casts(tree, sql, types):
    """Only exact identifier spans belonging to a parsed cast, never a string."""
    if "::" not in sql or not types:
        return
    for cast in tree.find_all(exp.Cast):
        col = cast.this
        if not isinstance(col, exp.Column) or col.is_star or len(col.parts) not in (1, 2):
            continue
        start, last = col.parts[0].meta.get("start"), col.this.meta.get("end")
        if start is None or last is None or not 0 <= start <= last < len(sql):
            continue
        if not re.fullmatch(r"\w+(?:\s*\.\s*\w+)?", sql[start : last + 1]):
            continue
        marker = re.match(r"\s*::\s*([a-zA-Z]+)\b(?!\s*\()", sql[last + 1 :])
        if marker and marker[1].upper() in types:
            yield start, last + 1, last + 1 + marker.end(), marker[1].upper()


def elapsed_intervals(tree, fields):
    for dot in tree.find_all(exp.Dot):
        if (
            isinstance(dot.expression, exp.Identifier)
            and not dot.expression.quoted
            and dot.expression.name.lower() in fields
            and isinstance(dot.this, exp.Paren)
            and isinstance(dot.this.this, exp.Sub)
        ):
            yield dot


class SQLiteChecker(DialectChecker):
    """SQLite方言检测器"""

    def __init__(self, dialect: str = "sqlite", *, config=None, signatures=None):
        super().__init__(dialect, config=config)
        if signatures:
            self.config = copy(self.config)
            self.config.function_validation_rules = [
                rule
                for rule in self.config.function_validation_rules
                if not (
                    rule.get("issue_type") == "FUNCTION_INCOMPATIBLE"
                    and rule.get("condition", {}).get("type") == "function_name_match"
                    and rule.get("function_name", "").lower() in signatures
                )
            ]

    @property
    def dialect_name(self) -> str:
        return "SQLite"

    def structural_issues(self, tree, sql):
        if tree is None:
            return ()
        rules = self.config.native_rules
        reserved = rules.get("reserved_table_names", ())
        issues = []
        if any(
            isinstance(t.this, exp.Identifier) and not t.this.quoted and t.name.lower() in reserved
            for t in tree.find_all(exp.Table)
        ):
            issues.append(
                ValidationError(
                    "dialect",
                    "SQLITE_RESERVED_SOURCE",
                    "FROM",
                    "Quote the reserved table name.",
                    context={"sqlite_token": "source"},
                )
            )
        if next(postfix_casts(tree, sql, rules.get("cast_types")), None):
            issues.append(
                ValidationError(
                    "dialect",
                    "SQLITE_CAST_SYNTAX",
                    "CAST",
                    "Use CAST(expression AS type).",
                    context={"sqlite_token": "cast"},
                )
            )
        if next(elapsed_intervals(tree, rules.get("timedelta_fields", ())), None):
            issues.append(
                ValidationError(
                    "dialect",
                    "SQLITE_INTERVAL_FIELD",
                    "DIALECT",
                    "Use a date calculation for elapsed days.",
                    context={"sqlite_token": "interval"},
                )
            )
        return issues

    def _get_sqlglot_dialect(self) -> str:
        return "sqlite"

    def _build_function_registry(self) -> Dict[str, Dict]:
        return {
            "LENGTH": {"supported": True},
            "SUBSTR": {"supported": True, "note": "SQLite uses SUBSTR, not SUBSTRING"},
            "UPPER": {"supported": True},
            "LOWER": {"supported": True},
            "ROUND": {"supported": True},
            "ABS": {"supported": True},
            "COALESCE": {"supported": True},
            "IFNULL": {"supported": True},
            "DATE": {"supported": True},
            "DATETIME": {"supported": True},
            "JULIANDAY": {"supported": True},
            "STRFTIME": {"supported": True},
            "GROUP_CONCAT": {"supported": True},
            "STRING_AGG": {"supported": False, "alternative": "GROUP_CONCAT"},
            "ARRAY_AGG": {"supported": False, "alternative": "Use JSON functions"},
            "GENERATE_SERIES": {"supported": False, "alternative": "Use recursive CTE"},
            "CONCAT": {"supported": False, "alternative": "Use || operator"},
            "YEAR": {"supported": False, "alternative": "strftime('%Y', date_column)"},
            "MONTH": {"supported": False, "alternative": "strftime('%m', date_column)"},
            "DAY": {"supported": False, "alternative": "strftime('%d', date_column)"},
        }

    def _build_type_cast_registry(self) -> Dict[str, str]:
        return {
            "INTEGER": "Integer type",
            "INT": "Integer type",
            "REAL": "Floating point",
            "TEXT": "Text type",
            "BLOB": "Binary data",
            "NUMERIC": "Numeric type",
        }

    def _build_reserved_keywords(self) -> Set[str]:
        return {
            "ABORT",
            "ACTION",
            "ADD",
            "AFTER",
            "ALL",
            "ALTER",
            "AND",
            "AS",
            "ASC",
            "ATTACH",
            "AUTOINCREMENT",
            "BEFORE",
            "BEGIN",
            "BETWEEN",
            "BY",
            "CASCADE",
            "CASE",
            "CAST",
            "CHECK",
            "COLLATE",
            "COLUMN",
            "COMMIT",
            "CONFLICT",
            "CONSTRAINT",
            "CREATE",
            "CROSS",
            "CURRENT",
            "DATABASE",
            "DEFAULT",
            "DEFERRABLE",
            "DEFERRED",
            "DELETE",
            "DESC",
            "DETACH",
            "DISTINCT",
            "DROP",
            "EACH",
            "ELSE",
            "END",
            "ESCAPE",
            "EXCEPT",
            "EXCLUSIVE",
            "EXISTS",
            "EXPLAIN",
            "FAIL",
            "FOR",
            "FOREIGN",
            "FROM",
            "FULL",
            "GLOB",
            "GROUP",
            "HAVING",
            "IF",
            "IGNORE",
            "IMMEDIATE",
            "IN",
            "INDEX",
            "INDEXED",
            "INITIALLY",
            "INNER",
            "INSERT",
            "INSTEAD",
            "INTERSECT",
            "INTO",
            "IS",
            "ISNULL",
            "JOIN",
            "KEY",
            "LEFT",
            "LIKE",
            "LIMIT",
            "NATURAL",
            "NO",
            "NOT",
            "NOTNULL",
            "NULL",
            "OF",
            "OFFSET",
            "ON",
            "OR",
            "ORDER",
            "OUTER",
            "PLAN",
            "PRAGMA",
            "PRIMARY",
            "QUERY",
            "RAISE",
            "REFERENCES",
            "REGEXP",
            "REINDEX",
            "RELEASE",
            "RENAME",
            "REPLACE",
            "RESTRICT",
            "RIGHT",
            "ROLLBACK",
            "ROW",
            "SELECT",
            "SET",
            "TABLE",
            "TEMP",
            "TEMPORARY",
            "THEN",
            "TO",
            "TRANSACTION",
            "TRIGGER",
            "UNION",
            "UNIQUE",
            "UPDATE",
            "USING",
            "VACUUM",
            "VALUES",
            "VIEW",
            "VIRTUAL",
            "WHEN",
            "WHERE",
            "WITH",
        }

    def _get_incompatible_functions(self) -> Dict[str, Dict]:
        """SQLite不支持的函数"""
        return {
            "CONCAT": {"alternative": "Use || operator", "example": "column1 || ' ' || column2"},
            "STRING_AGG": {
                "alternative": "GROUP_CONCAT(column, separator)",
                "example": "GROUP_CONCAT(name, ', ')",
            },
            "SUBSTRING": {
                "alternative": "SUBSTR(string, start, length)",
                "example": "SUBSTR(text, 1, 10)",
            },
            "YEAR": {
                "alternative": "strftime('%Y', date_column)",
                "example": "strftime('%Y', ClosedDate)",
            },
            "MONTH": {
                "alternative": "strftime('%m', date_column)",
                "example": "strftime('%m', ClosedDate)",
            },
            "DAY": {
                "alternative": "strftime('%d', date_column)",
                "example": "strftime('%d', ClosedDate)",
            },
        }

    def _quote_identifier(self, identifier: str) -> str:
        """SQLite使用双引号或方括号"""
        return f'"{identifier}"'
