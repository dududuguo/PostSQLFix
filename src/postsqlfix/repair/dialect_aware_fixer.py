"""方言感知的SQL修复器 - 集成诊断系统"""

import re
from typing import Dict, List, Optional, Tuple

import sqlglot
from sqlglot import exp

from postsqlfix.diagnostics.base import DiagnosticResult, DiagnosticSeverity
from postsqlfix.diagnostics.dialect.base import DialectChecker
from postsqlfix.diagnostics.dialect.mysql import MySQLChecker
from postsqlfix.diagnostics.dialect.postgresql import PostgreSQLChecker
from postsqlfix.diagnostics.dialect.sqlite import SQLiteChecker


class DialectAwareFixer:
    """方言感知的SQL修复器

    集成诊断系统, 提供自动修复建议
    """

    _checkers = {
        "mysql": MySQLChecker,
        "postgres": PostgreSQLChecker,
        "postgresql": PostgreSQLChecker,
        "sqlite": SQLiteChecker,
    }

    def __init__(self, dialect: str = "sqlite", *, dialect_config=None):
        """初始化修复器

        Args:
            dialect: 目标方言 ('mysql', 'postgres', 'sqlite')
        """
        self.dialect = dialect.lower()
        self._config_dialect = self.dialect
        self.checker = self._create_checker(dialect_config)

    def _create_checker(self, config=None) -> DialectChecker:
        """创建方言检测器"""
        checker_class = self._checkers.get(self.dialect)
        if not checker_class:
            raise ValueError(
                f"Unsupported dialect: {self.dialect}. "
                f"Available: {', '.join(self._checkers.keys())}"
            )
        return (
            checker_class(self._config_dialect, config=config)
            if config
            else checker_class(self._config_dialect)
        )

    def check_and_fix(self, sql: str) -> Tuple[str, List[DiagnosticResult]]:
        """检查并尝试自动修复SQL

        Args:
            sql: 原始SQL语句

        Returns:
            (修复后的SQL, 诊断结果列表)
        """
        diagnostics = self.checker.check(sql)
        if self.dialect == "mysql":
            from postsqlfix.core.sql_parser import parse_mysql_query
            from postsqlfix.validation.mysql_rules import apply_mysql_edits

            try:
                ast = parse_mysql_query(sql)
            except (ValueError, sqlglot.errors.SqlglotError):
                return sql, diagnostics
            issues = self.checker.structural_issues(ast, sql)
            return apply_mysql_edits(sql, issues) or sql, diagnostics
        fixed_sql = sql
        if self.dialect == "sqlite":
            fixed_sql = self._fix_curdate_to_current_date(fixed_sql)
        elif self.dialect in ["postgres", "postgresql"]:
            fixed_sql = self._fix_year_to_extract(fixed_sql)
            fixed_sql = self._fix_month_to_extract(fixed_sql)
            fixed_sql = self._fix_day_to_extract(fixed_sql)
            fixed_sql = self._fix_divide_function(fixed_sql)
            fixed_sql = self._fix_subtract_function(fixed_sql)
        for result in diagnostics:
            if result.severity in [DiagnosticSeverity.ERROR, DiagnosticSeverity.WARNING]:
                fixed_sql = self._apply_fix(fixed_sql, result)
        try:
            fixed_sql = self.fix_reserved_keywords(fixed_sql)
        except NotImplementedError:
            pass

        return fixed_sql, diagnostics

    def check_dialect_functions(self, sql: str) -> Optional[str]:
        """检查方言函数兼容性( 向后兼容接口 )

        Args:
            sql: SQL语句

        Returns:
            错误信息字符串, 无错误返回None
        """
        diagnostics = self.checker.check(sql)
        function_errors = [
            d
            for d in diagnostics
            if d.severity == DiagnosticSeverity.ERROR
            and d.issue_type in ["FUNCTION_INCOMPATIBLE", "ROUND_ON_INTEGER"]
        ]

        if not function_errors:
            return None

        error_msgs = [f"{d.issue_type}: {d.message}" for d in function_errors]
        return "Error: " + "; ".join(error_msgs)

    def get_all_issues(self, sql: str) -> List[Dict]:
        """获取所有诊断问题( 字典格式 )

        Args:
            sql: SQL语句

        Returns:
            问题列表, 格式: [{'severity': ..., 'type': ..., 'message': ...}, ...]
        """
        diagnostics = self.checker.check(sql)
        return [d.to_dict() for d in diagnostics]

    def _apply_fix(self, sql: str, diagnostic: DiagnosticResult) -> str:
        """应用自动修复

        Args:
            sql: 当前SQL
            diagnostic: 诊断结果

        Returns:
            修复后的SQL
        """
        if diagnostic.issue_type == "FUNCTION_INCOMPATIBLE":
            return self._fix_incompatible_function(sql, diagnostic)

        elif diagnostic.issue_type == "ROUND_ON_INTEGER":
            return self._fix_round_on_integer(sql, diagnostic)

        elif diagnostic.issue_type == "INVALID_CAST_TYPE":
            return self._fix_invalid_cast(sql, diagnostic)
        return sql

    def _fix_incompatible_function(self, sql: str, diagnostic: DiagnosticResult) -> str:
        """修复不兼容的函数"""
        match = re.search(r"Function '(\w+)'", diagnostic.message or "") or re.search(
            r"\b([A-Z_][A-Z0-9_]*)\(\)\s+function\s+is\s+not\s+supported",
            diagnostic.message or "",
            re.IGNORECASE,
        )
        if not match:
            return sql

        func_name = match.group(1).upper()
        if self.dialect == "sqlite":
            replacements = {
                "CONCAT": self._fix_concat_to_pipe,
                "SUBSTRING": self._fix_substring_to_substr,
                "STRING_AGG": self._fix_string_agg_to_group_concat,
                "TIME_TO_SEC": self._fix_time_to_sec_to_seconds,
                "YEAR": self._fix_year_to_strftime,
                "MONTH": self._fix_month_to_strftime,
                "DAY": self._fix_day_to_strftime,
                "CURDATE": self._fix_curdate_to_current_date,
                "TIMESTAMPDIFF": self._fix_timestampdiff_to_sqlite,
            }
        elif self.dialect in ["postgres", "postgresql"]:
            replacements = {
                "IFNULL": self._fix_ifnull_to_coalesce,
                "GROUP_CONCAT": self._fix_group_concat_to_string_agg,
                "YEAR": self._fix_year_to_extract,
                "MONTH": self._fix_month_to_extract,
                "DAY": self._fix_day_to_extract,
                "DIVIDE": self._fix_divide_function,
                "SUBTRACT": self._fix_subtract_function,
            }
        elif self.dialect == "mysql":
            replacements = {
                "STRING_AGG": self._fix_string_agg_to_group_concat,
            }
        else:
            return sql

        fixer = replacements.get(func_name)
        if fixer:
            return fixer(sql)

        return sql

    def _fix_round_on_integer(self, sql: str, diagnostic: DiagnosticResult) -> str:
        """修复ROUND作用于整数的问题

        将 ROUND(COUNT(*)) 转换为 ROUND(CAST(COUNT(*) AS DECIMAL))
        """
        match = re.search(r"expression '([^']+)'", diagnostic.message)
        if not match:
            return sql

        expr = match.group(1)
        pattern = rf"\bROUND\s*\(\s*{re.escape(expr)}\s*(?:,\s*\d+)?\s*\)"

        def replace_round(match_obj):
            full_match = match_obj.group(0)
            precision_match = re.search(r",\s*(\d+)", full_match)
            if precision_match:
                precision = precision_match.group(1)
                return f"ROUND(CAST({expr} AS DECIMAL), {precision})"
            else:
                return f"ROUND(CAST({expr} AS DECIMAL))"

        return re.sub(pattern, replace_round, sql, flags=re.IGNORECASE)

    def _fix_invalid_cast(self, sql: str, diagnostic: DiagnosticResult) -> str:
        """修复无效的类型转换"""
        return sql

    def _fix_concat_to_pipe(self, sql: str) -> str:
        """CONCAT(...) -> col1 || col2 || ..."""
        pattern = r"\bCONCAT\s*\(([^)]+)\)"

        def replace_concat(match):
            args = match.group(1)
            parts = [arg.strip() for arg in args.split(",")]
            return " || ".join(parts)

        return re.sub(pattern, replace_concat, sql, flags=re.IGNORECASE)

    def _fix_substring_to_substr(self, sql: str) -> str:
        """SUBSTRING(...) -> SUBSTR(...)"""
        return re.sub(r"\bSUBSTRING\s*\(", "SUBSTR(", sql, flags=re.IGNORECASE)

    def _fix_string_agg_to_group_concat(self, sql: str) -> str:
        """STRING_AGG(col, sep) -> GROUP_CONCAT(col, sep)"""
        pattern = r"\bSTRING_AGG\s*\(\s*([^,]+)\s*,\s*([^)]+)\)"

        def replace_string_agg(match):
            col = match.group(1).strip()
            sep = match.group(2).strip()
            return f"GROUP_CONCAT({col}, {sep})"

        return re.sub(pattern, replace_string_agg, sql, flags=re.IGNORECASE)

    def _fix_ifnull_to_coalesce(self, sql: str) -> str:
        """IFNULL(a, b) -> COALESCE(a, b)"""
        return re.sub(r"\bIFNULL\s*\(", "COALESCE(", sql, flags=re.IGNORECASE)

    def _fix_time_to_sec_to_seconds(self, sql: str) -> str:
        """
        Conservatively rewrite TIME_TO_SEC(expr) for SQLite.

        We only auto-rewrite when the argument is already a scalar seconds fragment,
        which is the common pattern in this codebase: TIME_TO_SEC(SUBSTR(time, 4)).
        General HH:MM:SS parsing is intentionally left to the LLM / manual repair to
        avoid broad semantic regressions.
        """
        pattern = re.compile(
            r"\bTIME_TO_SEC\s*\(\s*((?:SUBSTR|SUBSTRING)\s*\([^()]*\))\s*\)", flags=re.IGNORECASE
        )
        return pattern.sub(r"CAST(\1 AS REAL)", sql)

    def _fix_year_to_extract(self, sql: str) -> str:
        return re.sub(
            r"\bYEAR\s*\(\s*([^)]+?)\s*\)",
            r"EXTRACT(YEAR FROM \1)",
            sql,
            flags=re.IGNORECASE,
        )

    def _fix_month_to_extract(self, sql: str) -> str:
        return re.sub(
            r"\bMONTH\s*\(\s*([^)]+?)\s*\)",
            r"EXTRACT(MONTH FROM \1)",
            sql,
            flags=re.IGNORECASE,
        )

    def _fix_day_to_extract(self, sql: str) -> str:
        return re.sub(
            r"\bDAY\s*\(\s*([^)]+?)\s*\)",
            r"EXTRACT(DAY FROM \1)",
            sql,
            flags=re.IGNORECASE,
        )

    def _fix_divide_function(self, sql: str) -> str:
        pattern = re.compile(
            r"\bDIVIDE\s*\(\s*([^,()]+?)\s*,\s*([^()]+?)\s*\)", flags=re.IGNORECASE
        )
        return pattern.sub(r"(\1 / \2)", sql)

    def _fix_subtract_function(self, sql: str) -> str:
        pattern = re.compile(
            r"\bSUBTRACT\s*\(\s*([^,()]+?)\s*,\s*([^()]+?)\s*\)", flags=re.IGNORECASE
        )
        return pattern.sub(r"(\1 - \2)", sql)

    def _fix_year_to_strftime(self, sql: str) -> str:
        return re.sub(
            r"\bYEAR\s*\(\s*([^)]+?)\s*\)",
            r"CAST(strftime('%Y', \1) AS INTEGER)",
            sql,
            flags=re.IGNORECASE,
        )

    def _fix_month_to_strftime(self, sql: str) -> str:
        return re.sub(
            r"\bMONTH\s*\(\s*([^)]+?)\s*\)",
            r"CAST(strftime('%m', \1) AS INTEGER)",
            sql,
            flags=re.IGNORECASE,
        )

    def _fix_day_to_strftime(self, sql: str) -> str:
        return re.sub(
            r"\bDAY\s*\(\s*([^)]+?)\s*\)",
            r"CAST(strftime('%d', \1) AS INTEGER)",
            sql,
            flags=re.IGNORECASE,
        )

    def _fix_curdate_to_current_date(self, sql: str) -> str:
        return re.sub(r"\bCURDATE\s*\(\s*\)", "CURRENT_DATE", sql, flags=re.IGNORECASE)

    def _fix_timestampdiff_to_sqlite(self, sql: str) -> str:
        """
        Conservative TIMESTAMPDIFF rewrite for common SQLite targets.

        Supported units:
        - YEAR: year(end) - year(start)
        - MONTH: (year(end)-year(start))*12 + month(end)-month(start)
        - DAY: julianday(end) - julianday(start)

        Leave other units unchanged to avoid broad semantic regressions.
        """
        pattern = re.compile(
            r"\bTIMESTAMPDIFF\s*\(\s*([A-Z_]+)\s*,\s*([^,()]+(?:\([^)]*\))?)\s*,\s*([^,()]+(?:\([^)]*\))?)\s*\)",
            flags=re.IGNORECASE,
        )

        def repl(match):
            unit = match.group(1).upper()
            start = match.group(2).strip()
            end = match.group(3).strip()

            if unit == "YEAR":
                return (
                    f"(CAST(strftime('%Y', {end}) AS INTEGER) - "
                    f"CAST(strftime('%Y', {start}) AS INTEGER))"
                )
            if unit == "MONTH":
                return (
                    f"(((CAST(strftime('%Y', {end}) AS INTEGER) - CAST(strftime('%Y', {start}) AS INTEGER)) * 12) + "
                    f"(CAST(strftime('%m', {end}) AS INTEGER) - CAST(strftime('%m', {start}) AS INTEGER)))"
                )
            if unit == "DAY":
                return f"(CAST(julianday({end}) - julianday({start}) AS INTEGER))"
            return match.group(0)

        return pattern.sub(repl, sql)

    def _fix_group_concat_to_string_agg(self, sql: str) -> str:
        """GROUP_CONCAT(col, sep) -> STRING_AGG(col, sep)"""
        pattern = r"\bGROUP_CONCAT\s*\(\s*([^,]+)(?:\s*,\s*([^)]+))?\)"

        def replace_group_concat(match):
            col = match.group(1).strip()
            sep = match.group(2).strip() if match.group(2) else "','"
            return f"STRING_AGG({col}, {sep})"

        return re.sub(pattern, replace_group_concat, sql, flags=re.IGNORECASE)

    def fix_reserved_keywords(self, sql: str) -> str:
        """基于 AST 修复保留字冲突"""
        self.checker._sqlglot_dialect = self.checker._get_sqlglot_dialect()
        try:
            ast = sqlglot.parse_one(sql, read=self.checker._sqlglot_dialect)
        except Exception:
            raise NotImplementedError("SQL parsing failed, cannot fix reserved keywords.")
        identifiers_to_quote = set()
        for table_node in ast.find_all(exp.Table):
            if table_node.name and table_node.name.upper() in self.checker._reserved_keywords:
                identifiers_to_quote.add(table_node.name)
        for column_node in ast.find_all(exp.Column):
            if column_node.name and column_node.name.upper() in self.checker._reserved_keywords:
                identifiers_to_quote.add(column_node.name)
        for alias_node in ast.find_all(exp.Alias):
            if alias_node.alias and alias_node.alias.upper() in self.checker._reserved_keywords:
                identifiers_to_quote.add(alias_node.alias)

        if not identifiers_to_quote:
            return sql
        for table_node in ast.find_all(exp.Table):
            if table_node.name in identifiers_to_quote:
                table_node.set("this", exp.Identifier(this=table_node.name, quoted=True))

        for column_node in ast.find_all(exp.Column):
            if column_node.name in identifiers_to_quote:
                column_node.set("this", exp.Identifier(this=column_node.name, quoted=True))

        for alias_node in ast.find_all(exp.Alias):
            if alias_node.alias in identifiers_to_quote:
                alias_node.set("alias", exp.Identifier(this=alias_node.alias, quoted=True))
        fixed_sql = ast.sql(dialect=self.checker._sqlglot_dialect, pretty=False)

        return fixed_sql

    def _is_already_quoted(self, sql: str, start: int, end: int) -> bool:
        """检查标识符是否已被引用"""
        quote_chars = ["`", '"', "["]

        has_quote_before = start > 0 and sql[start - 1] in quote_chars
        has_quote_after = end < len(sql) and sql[end] in [q for q in ["`", '"', "]"]]

        return has_quote_before and has_quote_after

    def _quote_identifier(self, identifier: str) -> str:
        """根据方言引用标识符"""
        if self.dialect == "mysql":
            return f"`{identifier}`"
        elif self.dialect in ["postgres", "postgresql"]:
            return f'"{identifier}"'
        elif self.dialect == "sqlite":
            return f'"{identifier}"'
        else:
            return f"`{identifier}`"  # 默认使用反引号

    def get_diagnostic_summary(self, sql: str) -> str:
        """获取诊断摘要( 人类可读 )

        Args:
            sql: SQL语句

        Returns:
            格式化的诊断报告
        """
        diagnostics = self.checker.check(sql)

        if not diagnostics:
            return f" SQL is compatible with {self.dialect.upper()}"

        lines = [f"Diagnostic Report for {self.dialect.upper()}:", ""]
        errors = [d for d in diagnostics if d.severity == DiagnosticSeverity.ERROR]
        warnings = [d for d in diagnostics if d.severity == DiagnosticSeverity.WARNING]
        infos = [d for d in diagnostics if d.severity == DiagnosticSeverity.INFO]

        if errors:
            lines.append(" ERRORS:")
            for err in errors:
                lines.append(f"  • {err.message}")
                if err.suggestion:
                    lines.append(f"    💡 {err.suggestion}")
            lines.append("")

        if warnings:
            lines.append("   WARNINGS:")
            for warn in warnings:
                lines.append(f"  • {warn.message}")
                if warn.suggestion:
                    lines.append(f"    💡 {warn.suggestion}")
            lines.append("")

        if infos:
            lines.append("ℹ️  INFO:")
            for info in infos:
                lines.append(f"  • {info.message}")
            lines.append("")

        return "\n".join(lines)


def create_dialect_fixer(dialect: str = "sqlite") -> DialectAwareFixer:
    """创建方言修复器( 工厂函数 )

    Args:
        dialect: 方言名称

    Returns:
        DialectAwareFixer实例
    """
    return DialectAwareFixer(dialect)


class DialectFixer:
    """原DialectFixer类的向后兼容包装"""

    def __init__(self, dialect: str = "sqlite"):
        self._fixer = DialectAwareFixer(dialect)

    @staticmethod
    def check_dialect_functions(sql: str, dialect: str = "postgres") -> Optional[str]:
        """检查方言特定函数( 静态方法, 向后兼容 )"""
        fixer = DialectAwareFixer(dialect)
        return fixer.check_dialect_functions(sql)

    @staticmethod
    def check_round_type_issues(sql: str, source_dialect: str = "postgres") -> List[Dict]:
        """检查ROUND类型问题( 已集成到函数检查中 )"""
        fixer = DialectAwareFixer(source_dialect)
        diagnostics = fixer.checker.check(sql)
        round_issues = [d.to_dict() for d in diagnostics if d.issue_type == "ROUND_ON_INTEGER"]

        return round_issues

    @staticmethod
    def fix_reserved_keywords(sql: str, dialect: str = "sqlite") -> str:
        """修复保留字冲突( 静态方法, 向后兼容 )"""
        fixer = DialectAwareFixer(dialect)
        return fixer.fix_reserved_keywords(sql)
