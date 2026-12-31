import re
from typing import List

import sqlglot
import sqlglot.errors
from sqlglot import exp

from postsqlfix.diagnostics.dialect.loader import reader
from postsqlfix.diagnostics.error_model import ErrorLevel, ValidationError


class SyntaxValidator:
    """Layer α: 语法验证
    检测: 拼写错误、括号匹配、分号位置等
    """

    def __init__(self, dialect: str, *, schema=None):
        self.dialect = dialect
        self.schema = schema

    def normalize(self, sql: str) -> str:
        """Deterministic SQL normalization (α layer preprocessing).

        Fixes dialect-specific syntax issues that are always wrong and always
        have a single correct replacement. No LLM needed.

        Returns:
            Normalized SQL string
        """
        if "\\'" in sql:
            sql = sql.replace("\\'", "''")
        if self.dialect in ("sqlite", "postgres"):
            sql = re.sub(r"\s+FROM\s+dual\b", "", sql, flags=re.IGNORECASE)

        return sql

    KEYWORD_TYPOS = {
        "SLECT": "SELECT",
        "FORM": "FROM",
        "WEHRE": "WHERE",
        "GROPU": "GROUP",
        "OREDER": "ORDER",
        "HAIVNG": "HAVING",
    }

    def validate(self, sql: str) -> List[ValidationError]:
        """执行语法验证"""
        sql = self.normalize(sql)

        errors = []
        sql_parsed_successfully = False

        try:
            tree = sqlglot.parse_one(sql, read=reader(self.dialect, self.schema))
            if self.dialect == "sqlite":
                issue = self._sqlite_syntax(tree, sql)
                if issue:
                    errors.append(ValidationError("alpha", "SYNTAX_ERROR", "SELECT", issue))
            sql_parsed_successfully = True
        except RecursionError:
            raise
        except (sqlglot.errors.ParseError, sqlglot.errors.TokenError) as e:
            errors.append(
                ValidationError(
                    layer="alpha",
                    error_type="SYNTAX_ERROR",
                    component="SYNTAX",
                    message=f"SQL syntax error: {str(e)}",
                    suggestion="Fix syntax error in SQL statement",
                    level=ErrorLevel.ERROR,
                )
            )
        except Exception as e:
            errors.append(
                ValidationError(
                    layer="alpha",
                    error_type="SYNTAX_ERROR",
                    component="SYNTAX",
                    message=f"SQL parsing error: {str(e)}",
                    suggestion="Fix syntax error in SQL statement",
                    level=ErrorLevel.ERROR,
                )
            )
        if not sql_parsed_successfully:
            errors.extend(self._check_parentheses(sql))
            errors.extend(self._check_semicolons(sql))
            errors.extend(self._check_typos(sql))
            errors.extend(self._check_cast_syntax(sql))
            errors.extend(self._check_unterminated_strings(sql))
            errors.extend(self._check_comma_issues(sql))
            errors.extend(self._check_clause_order(sql))
            errors.extend(self._check_case_statements(sql))
            errors.extend(self._check_join_syntax(sql))
        errors.extend(self._check_in_clause_syntax(sql))

        return errors

    @staticmethod
    def _sqlite_syntax(tree, sql):
        if any(not block.expressions for block in tree.find_all(exp.Select)):
            return "Empty SELECT list"
        for op in tree.find_all(exp.SetOperation):
            if isinstance(op.expression, exp.Subquery):
                return "Use SELECT * FROM (...) for a parenthesized compound operand"
        # SQLGlot can split 12_name into a number and an implicit alias.
        # SQLite also accepts separators between digits, as in 1_000.
        if re.search(r"[0-9]_", sql):
            from sqlglot.tokens import TokenType

            tokens = sqlglot.tokenize(sql, read="sqlite")
            for left, right in zip(tokens, tokens[1:]):
                if (
                    left.token_type == TokenType.NUMBER
                    and right.token_type == TokenType.VAR
                    and left.end + 1 == right.start
                    and right.text.startswith("_")
                    and not re.fullmatch(r"(?:_[0-9]+)+(?:[eE][0-9]+)?", right.text)
                ):
                    return f"Quote the identifier {left.text}{right.text} starting with a digit"
        return None

    def _check_parentheses(self, sql: str) -> List[ValidationError]:
        """检查括号匹配"""
        open_count = sql.count("(")
        close_count = sql.count(")")

        if open_count != close_count:
            return [
                ValidationError(
                    layer="alpha",
                    error_type="PARENTHESES_MISMATCH",
                    component="SYNTAX",
                    message=f"Parentheses mismatch: {open_count} open, {close_count} close",
                    suggestion="Check parentheses matching",
                    level=ErrorLevel.ERROR,
                )
            ]
        return []

    def _check_semicolons(self, sql: str) -> List[ValidationError]:
        """检查分号位置"""
        semicolon_positions = [i for i, char in enumerate(sql) if char == ";"]

        if semicolon_positions:
            last_semicolon = semicolon_positions[-1]
            remaining_text = sql[last_semicolon + 1 :].strip()

            if remaining_text and not remaining_text.isspace():
                return [
                    ValidationError(
                        layer="alpha",
                        error_type="SEMICOLON_POSITION",
                        component="SYNTAX",
                        message=f"Text after semicolon: '{remaining_text}'",
                        suggestion="Semicolon should be at the end",
                        level=ErrorLevel.WARNING,
                    )
                ]
        return []

    def _check_typos(self, sql: str) -> List[ValidationError]:
        """检查常见拼写错误"""
        errors = []
        sql_upper = sql.upper()

        for wrong, correct in self.KEYWORD_TYPOS.items():
            if f" {wrong} " in f" {sql_upper} ":
                errors.append(
                    ValidationError(
                        layer="alpha",
                        error_type="KEYWORD_TYPO",
                        component="SPELLING",
                        message=f"Keyword misspelled: '{wrong}'",
                        suggestion=f"Replace with '{correct}'",
                        level=ErrorLevel.ERROR,
                    )
                )
        return errors

    def _check_cast_syntax(self, sql: str) -> List[ValidationError]:
        """检查CAST语法"""
        cast_pattern = r"CAST\s*\([^)]+\)"
        cast_matches = re.finditer(cast_pattern, sql, re.IGNORECASE)

        errors = []
        for match in cast_matches:
            cast_expr = match.group(0)
            as_count = len(re.findall(r"\bAS\b", cast_expr, re.IGNORECASE))

            if as_count > 1:
                errors.append(
                    ValidationError(
                        layer="alpha",
                        error_type="CAST_SYNTAX",
                        component="CAST",
                        message=f"Invalid CAST syntax: {cast_expr}",
                        suggestion="CAST should be: CAST(expression AS type)",
                        level=ErrorLevel.ERROR,
                    )
                )
        return errors

    def _check_unterminated_strings(self, sql: str) -> List[ValidationError]:
        """检查未闭合的字符串字面量"""
        errors = []
        in_string = False
        i = 0
        while i < len(sql):
            if sql[i] == "'":
                if not in_string:
                    in_string = True
                else:
                    in_string = False
            elif sql[i] == "\\" and in_string and i + 1 < len(sql):
                i += 1
            i += 1

        if in_string:
            errors.append(
                ValidationError(
                    layer="alpha",
                    error_type="UNTERMINATED_STRING",
                    component="SYNTAX",
                    message="Unterminated string literal",
                    suggestion="Add closing quote",
                    level=ErrorLevel.ERROR,
                )
            )

        return errors

    def _check_comma_issues(self, sql: str) -> List[ValidationError]:
        """检查逗号相关的语法问题 - 使用SQLGlot AST"""
        errors = []

        try:
            ast = sqlglot.parse_one(sql)
            if ast is None:
                return errors
            sql_stripped = sql.strip()
            if re.search(r",\s+FROM\b", sql_stripped, re.IGNORECASE):
                errors.append(
                    ValidationError(
                        layer="alpha",
                        error_type="TRAILING_COMMA",
                        component="SYNTAX",
                        message="Trailing comma before FROM clause",
                        suggestion="Remove the comma before FROM",
                        level=ErrorLevel.ERROR,
                    )
                )

        except sqlglot.errors.ParseError:
            pass
        except Exception:
            pass

        return errors

    def _check_clause_order(self, sql: str) -> List[ValidationError]:
        """检查SQL子句顺序 - 检查原始SQL中子句的位置顺序"""
        errors = []

        try:
            ast = sqlglot.parse_one(sql)
            if ast is None or not isinstance(ast, exp.Select):
                return errors
            sql_upper = sql.upper()
            clause_patterns = [
                (r"\bSELECT\b", "SELECT", 0),
                (r"\bFROM\b", "FROM", 1),
                (r"\bWHERE\b", "WHERE", 2),
                (r"\bGROUP\s+BY\b", "GROUP BY", 3),
                (r"\bHAVING\b", "HAVING", 4),
                (r"\bORDER\s+BY\b", "ORDER BY", 5),
                (r"\bLIMIT\b", "LIMIT", 6),
            ]

            clause_positions = []
            for pattern, name, order_index in clause_patterns:
                match = re.search(pattern, sql_upper)
                if match:
                    clause_positions.append((match.start(), name, order_index))
            clause_positions.sort()
            expected_order = -1
            for position, clause_name, order_index in clause_positions:
                if order_index < expected_order:
                    errors.append(
                        ValidationError(
                            layer="alpha",
                            error_type="CLAUSE_ORDER",
                            component="SYNTAX",
                            message=f"Clause '{clause_name}' appears in wrong position",
                            suggestion=f"Move '{clause_name}' to its correct position in SQL statement",
                            level=ErrorLevel.ERROR,
                        )
                    )
                expected_order = max(expected_order, order_index)

        except sqlglot.errors.ParseError:
            pass
        except Exception:
            pass

        return errors

    def _check_case_statements(self, sql: str) -> List[ValidationError]:
        """检查CASE语句的完整性 - 使用SQLGlot AST"""
        errors = []

        try:
            ast = sqlglot.parse_one(sql)
            if ast is None:
                return errors
            for case_node in ast.find_all(exp.Case):
                case_args = case_node.args
                if not case_args.get("ifs") or len(case_args.get("ifs", [])) == 0:
                    errors.append(
                        ValidationError(
                            layer="alpha",
                            error_type="INCOMPLETE_CASE_STATEMENT",
                            component="SYNTAX",
                            message="CASE statement missing WHEN clause",
                            suggestion="Add at least one WHEN condition to CASE statement",
                            level=ErrorLevel.ERROR,
                        )
                    )
                for if_clause in case_args.get("ifs", []):
                    if not if_clause.this:  # Missing WHEN condition
                        errors.append(
                            ValidationError(
                                layer="alpha",
                                error_type="INCOMPLETE_CASE_STATEMENT",
                                component="SYNTAX",
                                message="WHEN clause missing condition",
                                suggestion="Add condition after WHEN keyword",
                                level=ErrorLevel.ERROR,
                            )
                        )

                    if not if_clause.true:  # Missing THEN result
                        errors.append(
                            ValidationError(
                                layer="alpha",
                                error_type="INCOMPLETE_CASE_STATEMENT",
                                component="SYNTAX",
                                message="WHEN clause missing THEN result",
                                suggestion="Add result after THEN keyword",
                                level=ErrorLevel.ERROR,
                            )
                        )

        except sqlglot.errors.ParseError:
            sql_upper = sql.upper()
            case_pattern = r"\bCASE\b"
            end_pattern = r"\bEND\b"

            case_matches = list(re.finditer(case_pattern, sql_upper))
            end_matches = list(re.finditer(end_pattern, sql_upper))

            if len(case_matches) > len(end_matches):
                errors.append(
                    ValidationError(
                        layer="alpha",
                        error_type="INCOMPLETE_CASE_STATEMENT",
                        component="SYNTAX",
                        message="CASE statement missing corresponding END",
                        suggestion="Add END keyword to complete CASE statement",
                        level=ErrorLevel.ERROR,
                    )
                )
        except Exception:
            pass

        return errors

    def _check_join_syntax(self, sql: str) -> List[ValidationError]:
        """检查JOIN语法 - 使用SQLGlot AST"""
        errors = []

        try:
            ast = sqlglot.parse_one(sql)
            if ast is None:
                return errors
            for join_node in ast.find_all(exp.Join):
                if not join_node.on:
                    if join_node.kind and "CROSS" in str(join_node.kind).upper():
                        continue
                    table_name = str(join_node.this) if join_node.this else "table"
                    errors.append(
                        ValidationError(
                            layer="alpha",
                            error_type="MISSING_ON_CLAUSE",
                            component="SYNTAX",
                            message=f"JOIN with table '{table_name}' missing ON clause",
                            suggestion="Add ON clause to specify join condition",
                            level=ErrorLevel.ERROR,
                        )
                    )

        except sqlglot.errors.ParseError:
            pass
        except Exception:
            pass

        return errors

    def _check_in_clause_syntax(self, sql: str) -> List[ValidationError]:
        """检查IN子句的语法 - 特别是无效的逗号分隔子查询"""
        errors = []

        in_pattern = r"\bIN\s*\(\s*SELECT\b.*?\bLIMIT\s+\d+\s*\)\s*,\s*\("

        if re.search(in_pattern, sql, re.IGNORECASE | re.DOTALL):
            errors.append(
                ValidationError(
                    layer="alpha",
                    error_type="INVALID_IN_SYNTAX",
                    component="SYNTAX",
                    message="Invalid IN clause syntax: cannot have comma-separated subqueries",
                    suggestion="Use IN (subquery1 UNION subquery2) or separate conditions with OR",
                    level=ErrorLevel.ERROR,
                )
            )

        return errors
