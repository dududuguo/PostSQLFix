"""类型匹配检查器 - 检测列类型与值类型的不匹配"""

from typing import List, Optional

import sqlglot
from sqlglot import exp

from postsqlfix.core.cqs import FormalSchema
from postsqlfix.diagnostics.error_model import ErrorLevel, ValidationError


class TypeMismatchChecker:
    """检查SQL中的类型不匹配问题"""

    NUMERIC_TYPES = {
        "integer",
        "int",
        "smallint",
        "bigint",
        "numeric",
        "decimal",
        "real",
        "double precision",
        "serial",
        "bigserial",
        "float",
        "double",
        "tinyint",
        "mediumint",
        "int2",
        "int4",
        "int8",
    }

    STRING_TYPES = {
        "character varying",
        "varchar",
        "character",
        "char",
        "text",
        "string",
        "clob",
        "nvarchar",
        "nchar",
    }

    BOOLEAN_TYPES = {"boolean", "bool"}

    DATE_TIME_TYPES = {
        "date",
        "time",
        "timestamp",
        "datetime",
        "timestamp with time zone",
        "timestamp without time zone",
    }

    def __init__(self, schema: FormalSchema, dialect: str = "postgres"):
        """
        Args:
            schema: FormalSchema实例，包含列类型信息
            dialect: SQL方言
        """
        self.schema = schema
        self.dialect = dialect

    def check(self, sql: str) -> List[ValidationError]:
        """
        检查SQL中的类型不匹配

        Args:
            sql: SQL查询语句

        Returns:
            ValidationError列表
        """

        errors = []

        try:
            parsed = sqlglot.parse_one(sql, read=self.dialect)
            comparison_count = 0
            for node in parsed.walk():
                if isinstance(node, (exp.EQ, exp.NEQ, exp.GT, exp.LT, exp.GTE, exp.LTE)):
                    comparison_count += 1
                    error = self._check_comparison(node)
                    if error:
                        errors.append(error)

        except Exception:
            pass

        return errors

    def _check_comparison(self, node: exp.Expression) -> Optional[ValidationError]:
        """
        检查比较表达式的类型匹配

        Args:
            node: sqlglot比较表达式节点

        Returns:
            如果有类型不匹配，返回ValidationError
        """
        left = node.left
        right = node.right
        column_ref = None
        value_node = None

        if isinstance(left, exp.Column):
            column_ref = left
            value_node = right
        elif isinstance(right, exp.Column):
            column_ref = right
            value_node = left

        if not column_ref or not value_node:
            return None
        table_name = column_ref.table
        column_name = column_ref.name
        if not table_name and column_name:
            possible_tables = [
                t for t in self.schema.tables if self.schema.has_column(t, column_name)
            ]
            if len(possible_tables) == 1:
                table_name = possible_tables[0]

        if not table_name or not column_name:
            return None
        db_type = self.schema.get_column_type(table_name, column_name)
        if not db_type:
            return None
        db_type_lower = db_type.lower()
        value_type = self._get_value_type(value_node)
        if not value_type:
            return None

        mismatch = self._is_type_mismatch(db_type_lower, value_type, value_node)

        if mismatch:
            correct_value = self._suggest_correct_value(value_node, db_type_lower)

            return ValidationError(
                layer="beta",
                error_type="TYPE_MISMATCH",
                component="EXPRESSION",
                message=f"Type mismatch: column '{table_name}.{column_name}' is {db_type} but compared with {value_type} value",
                suggestion=f"Change {node.sql(dialect=self.dialect)} to use {correct_value}",
                level=ErrorLevel.ERROR,  # ERROR级别，需要修复
                fix_action="REPLACE",
                target=value_node.sql(dialect=self.dialect),
                replacement=correct_value,
            )

        return None

    def _get_value_type(self, node: exp.Expression) -> Optional[str]:
        """
        判断值节点的类型

        Returns:
            'integer', 'string', 'boolean', 'null', None
        """
        if isinstance(node, exp.Literal):
            if node.is_int:
                return "integer"
            elif node.is_string:
                return "string"
            elif isinstance(node, exp.Boolean):
                return "boolean"
            elif isinstance(node, exp.Null):
                return "null"
        return None

    def _is_type_mismatch(self, db_type: str, value_type: str, value_node: exp.Expression) -> bool:
        """
        判断是否存在类型不匹配

        Args:
            db_type: 数据库列类型（小写）
            value_type: 值的类型
            value_node: 值节点

        Returns:
            True表示类型不匹配
        """
        if value_type == "null":
            return False
        if db_type in self.NUMERIC_TYPES and value_type == "string":
            if isinstance(value_node, exp.Literal):
                string_val = value_node.this
                if string_val and (string_val.isdigit() or self._is_numeric_string(string_val)):
                    return True
        if db_type in self.STRING_TYPES and value_type == "integer":
            return True
        if db_type in self.BOOLEAN_TYPES and value_type not in ["boolean", "integer"]:
            return True
        if db_type in self.DATE_TIME_TYPES and value_type == "string":
            if isinstance(value_node, exp.Literal):
                string_val = value_node.this
                if string_val and not self._is_standard_date_format(string_val):
                    return True

        return False

    def _is_numeric_string(self, s: str) -> bool:
        """检查字符串是否表示数字（包括小数和负数）"""
        try:
            float(s)
            return True
        except ValueError:
            return False

    def _is_standard_date_format(self, s: str) -> bool:
        """
        检查日期字符串是否为标准格式
        标准格式：YYYY-MM-DD, YYYY-MM-DD HH:MM:SS
        非标准：MM/DD/YYYY, DD/MM/YYYY, YYYY/MM/DD等
        """
        import re

        standard_patterns = [
            r"^\d{4}-\d{2}-\d{2}$",  # 2023-01-01
            r"^\d{4}-\d{2}-\d{2} \d{2}:\d{2}:\d{2}$",  # 2023-01-01 12:00:00
            r"^\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}",  # 2023-01-01T12:00:00 (ISO format)
        ]

        for pattern in standard_patterns:
            if re.match(pattern, s):
                return True
        non_standard_patterns = [
            r"^\d{2}/\d{2}/\d{4}",  # MM/DD/YYYY or DD/MM/YYYY
            r"^\d{4}/\d{2}/\d{2}",  # YYYY/MM/DD
            r"^\d{2}-\d{2}-\d{4}",  # MM-DD-YYYY or DD-MM-YYYY
        ]

        for pattern in non_standard_patterns:
            if re.match(pattern, s):
                return False  # 是日期格式但不是标准格式

        return True  # 不是日期格式，不需要检查

    def _suggest_correct_value(self, value_node: exp.Expression, db_type: str) -> str:
        """
        建议正确的值格式

        Args:
            value_node: 值节点
            db_type: 数据库列类型（小写）

        Returns:
            修正后的值字符串
        """
        if isinstance(value_node, exp.Literal) and value_node.is_string:
            string_val = value_node.this
            if db_type in self.NUMERIC_TYPES:
                if string_val and (string_val.isdigit() or self._is_numeric_string(string_val)):
                    return string_val
            if db_type in self.DATE_TIME_TYPES:
                standard_date = self._convert_to_standard_date(string_val)
                if standard_date:
                    return f"'{standard_date}'"

        elif isinstance(value_node, exp.Literal) and value_node.is_int:
            if db_type in self.STRING_TYPES:
                return f"'{value_node.this}'"
        return value_node.sql(dialect=self.dialect)

    def _convert_to_standard_date(self, date_str: str) -> Optional[str]:
        """
        将非标准日期格式转换为标准格式 YYYY-MM-DD

        Args:
            date_str: 日期字符串

        Returns:
            标准格式的日期字符串，如果无法转换则返回None
        """
        import re
        from datetime import datetime

        if not date_str:
            return None
        formats_to_try = [
            ("%m/%d/%Y", r"^\d{2}/\d{2}/\d{4}$"),  # 01/15/2023
            ("%d/%m/%Y", r"^\d{2}/\d{2}/\d{4}$"),  # 15/01/2023
            ("%Y/%m/%d", r"^\d{4}/\d{2}/\d{2}$"),  # 2023/01/15
            ("%m-%d-%Y", r"^\d{2}-\d{2}-\d{4}$"),  # 01-15-2023
            ("%d-%m-%Y", r"^\d{2}-\d{2}-\d{4}$"),  # 15-01-2023
        ]

        for date_format, pattern in formats_to_try:
            if re.match(pattern, date_str):
                try:
                    dt = datetime.strptime(date_str, date_format)
                    return dt.strftime("%Y-%m-%d")
                except ValueError:
                    continue

        return None


def create_type_checker(schema: FormalSchema, dialect: str = "postgres") -> TypeMismatchChecker:
    """工厂函数，创建类型检查器实例"""
    return TypeMismatchChecker(schema, dialect)
