"""基于 sqlglot 的 SQL 解析器"""

from typing import Any, Dict, List, Optional, Set, Tuple

import sqlglot
from sqlglot import exp, parse_one

from postsqlfix.diagnostics.dialect.loader import reader

from .cqs import CQS

DEPTH_LIMIT = "SQL analysis exceeded the supported nesting depth"


def sqlglot_dialect(dialect):
    return "postgres" if dialect and dialect.lower() in {"postgres", "postgresql"} else dialect


_PG_LOWER = str.maketrans("ABCDEFGHIJKLMNOPQRSTUVWXYZ", "abcdefghijklmnopqrstuvwxyz")


def fold_postgres_names(tree):
    """Fold unquoted ASCII identifiers on a fresh AST without changing the input SQL."""
    for ident in tree.find_all(exp.Identifier):
        if not ident.quoted and isinstance(ident.this, str):
            ident.set("this", ident.this.translate(_PG_LOWER))
    return tree


def parse_mysql_query(sql):
    """Validate statement boundaries before building a CQS for MySQL."""
    upper = sql.upper()
    if "VARIANCE" in upper or "VAR_POP" in upper or "VAR_SAMP" in upper:
        from postsqlfix.core.mysql_variance import parse_variance_sql

        parsed = parse_variance_sql(sql)
    else:
        parsed = sqlglot.parse(sql, read=reader("mysql", None))
    statements = [s for s in parsed if s is not None and not isinstance(s, exp.Semicolon)]
    if len(statements) != 1 or not isinstance(statements[0], exp.Query):
        raise ValueError("Expected a single MySQL query")
    query = statements[0]
    if query.find(exp.Into, exp.DML, exp.DDL):
        raise ValueError("Expected a read-only MySQL query")
    return query


def _scope_nodes(root, kind):
    for node in root.walk(
        prune=lambda n: (
            isinstance(n, (exp.CTE, exp.Subquery)) or (n is not root and isinstance(n, exp.Query))
        )
    ):
        if isinstance(node, kind):
            yield node


class SQLParser:
    """SQL解析器"""

    def __init__(self, dialect: str = "mysql", *, schema=None):
        self.dialect = sqlglot_dialect(dialect)
        self.schema = schema

    def parse(self, sql: str) -> Tuple[Optional[CQS], Optional[str]]:
        """Parse the statement once, then derive each child CQS from its AST."""
        try:
            sql = self._strip_ansi_codes(sql)
            tree = (
                parse_mysql_query(sql)
                if self.dialect == "mysql"
                else parse_one(sql, dialect=reader(self.dialect, self.schema))
            )
            if self.dialect == "postgres":
                fold_postgres_names(tree)
            return self._from_ast(tree, sql), None
        except RecursionError:
            return None, DEPTH_LIMIT
        except Exception as e:
            return None, f"SQL parse error: {e}"

    def _from_ast(self, ast, sql=None):
        ctes = self._extract_ctes(ast)
        query = ast
        if not isinstance(ast, exp.Select) and ctes:
            selects = list(ast.find_all(exp.Select))
            if selects:
                query = next(
                    (s for s in selects if any(t.name in ctes for t in s.find_all(exp.Table))),
                    selects[-1],
                )
        select_columns, select_aliases = self._extract_select_columns(query)
        return CQS(
            tables=self._extract_tables(query),
            columns=self._extract_columns(query),
            select_columns=select_columns,
            joins=self._extract_joins(query),
            filters=self._extract_where(query),
            group_by=self._extract_group_by(query),
            having=self._extract_having(query),
            order_by=self._extract_order_by(query),
            limit=self._extract_limit(query),
            aliases=self._extract_aliases(query),
            select_aliases=select_aliases,
            subqueries=self._extract_subqueries(query),
            ctes=ctes,
            sql_string=sql if sql is not None else ast.sql(dialect=self.dialect),
        )

    @staticmethod
    def _strip_ansi_codes(s: str) -> str:
        """移除ANSI转义码"""
        import re

        return re.sub(r"\x1b\[[0-9;]*[a-zA-Z]", "", s)

    def _extract_tables(self, ast: exp.Select) -> Set[str]:
        """提取所有表名( FROM + JOIN )"""
        tables = set()
        from_expr = ast.args.get("from") or ast.args.get("from_")
        sources = [join.this for join in ast.args.get("joins", ())]
        if from_expr is not None:
            sources.extend([from_expr.this, *from_expr.expressions])
        for source in sources:
            if isinstance(source, exp.Table) and source.name:
                tables.add(source.name)
            elif isinstance(source, (exp.Subquery, exp.Lateral)) and source.alias:
                tables.add(source.alias)

        return tables

    def _extract_columns(self, ast: exp.Select) -> Set[Tuple[Optional[str], str]]:
        """提取所有列引用( 带表名/别名 )

        包括: SELECT, WHERE, JOIN ON, GROUP BY, ORDER BY, HAVING
        """
        columns = set()
        if ast.expressions:
            for expr in ast.expressions:
                if isinstance(expr, exp.Column):
                    table = expr.table if expr.table else None
                    column = expr.name
                    columns.add((table, column))
                elif isinstance(expr, exp.Alias):
                    alias_name = expr.alias
                    columns.add((None, alias_name))
                    if not self._is_aggregate_expression(expr.this):
                        for col in _scope_nodes(expr, exp.Column):
                            table = col.table if col.table else None
                            column = col.name
                            columns.add((table, column))
                else:
                    for col in _scope_nodes(expr, exp.Column):
                        table = col.table if col.table else None
                        column = col.name
                        columns.add((table, column))
        for col in _scope_nodes(ast, exp.Column):
            if col.parent and isinstance(col.parent, (exp.Alias, exp.Select)):
                continue
            if self._is_column_in_aggregate(col):
                continue

            table = col.table if col.table else None
            column = col.name
            columns.add((table, column))

        return columns

    def _extract_select_columns(
        self, ast: exp.Select
    ) -> Tuple[Set[Tuple[Optional[str], str]], Dict[str, bool]]:
        """提取SELECT子句中的列引用（仅SELECT，不包括JOIN/WHERE等）

        用于GROUP BY一致性验证 - 只有SELECT中的非聚合列才需要出现在GROUP BY中

        Returns:
            (columns, select_aliases) - columns为(table, column)集合，select_aliases为{alias: is_aggregate}
        """
        columns = set()
        select_aliases = {}
        if ast.expressions:
            for expr in ast.expressions:
                if isinstance(expr, exp.Column):
                    table = expr.table if expr.table else None
                    column = expr.name
                    columns.add((table, column))
                elif isinstance(expr, exp.Alias):
                    alias_name = expr.alias
                    columns.add((None, alias_name))
                    original_expr = expr.this
                    is_aggregate = self._is_aggregate_expression(original_expr)
                    select_aliases[alias_name] = is_aggregate
                else:
                    for col in _scope_nodes(expr, exp.Column):
                        table = col.table if col.table else None
                        column = col.name
                        columns.add((table, column))

        return columns, select_aliases

    def _is_aggregate_expression(self, expr) -> bool:
        """检查表达式是否为聚合函数"""
        if not expr:
            return False
        if isinstance(expr, (exp.Sum, exp.Count, exp.Avg, exp.Max, exp.Min)):
            return True
        for node in expr.walk():
            if isinstance(node, (exp.Sum, exp.Count, exp.Avg, exp.Max, exp.Min)):
                return True

        return False

    def _extract_joins(self, ast: exp.Select) -> Set[Tuple]:
        """提取JOIN条件

        返回格式: (join_type, (left_table, left_col), operator, (right_table, right_col))
        对于复合条件, 也可以是: (join_type, condition_string, None, None)
        """
        joins = set()

        for join in ast.args.get("joins", ()):
            join_type = join.side.upper() if join.side else "INNER"
            right_table = join.this.name if isinstance(join.this, exp.Table) else None
            if join.args.get("on"):
                on_condition = join.args["on"]
                eq_conditions = self._extract_eq_conditions(on_condition)

                if len(eq_conditions) > 0:
                    for eq_expr in eq_conditions:
                        left = eq_expr.left
                        right = eq_expr.right

                        left_table, left_col = self._parse_column_ref(left)
                        right_table, right_col = self._parse_column_ref(right)

                        if left_table and left_col and right_table and right_col:
                            joins.add(
                                (join_type, (left_table, left_col), "=", (right_table, right_col))
                            )
                    if len(eq_conditions) > 1:
                        condition_str = str(on_condition)
                        joins.add((join_type, condition_str, None, None))
            elif join.args.get("using"):
                joins.add((join_type, "USING", None, None))
            else:
                joins.add((join_type, None, None, None))

        return joins

    def _extract_eq_conditions(self, expr: exp.Expression) -> List[exp.EQ]:
        """递归提取所有EQ条件( 处理AND/OR连接的条件 )"""
        pending, equalities = [expr], []
        while pending:
            node = pending.pop()
            if isinstance(node, exp.EQ):
                equalities.append(node)
            elif isinstance(node, (exp.And, exp.Or)):
                pending.extend((node.right, node.left))
            elif isinstance(node, exp.Paren):
                pending.append(node.this)
        return equalities

    def _parse_column_ref(self, expr: exp.Expression) -> Tuple[Optional[str], Optional[str]]:
        """解析列引用, 返回 (table, column)"""
        if isinstance(expr, exp.Column):
            return (expr.table, expr.name)
        return (None, None)

    def _extract_where(self, ast: exp.Select) -> Dict[str, Any]:
        """提取WHERE条件

        返回结构化的条件字典
        """
        where_dict = {}

        if not ast.args.get("where"):
            return where_dict

        where_expr = ast.args["where"].this
        conditions = self._parse_condition_tree(where_expr)

        if conditions:
            where_dict = conditions

        return where_dict

    def _parse_condition_tree(self, expr: exp.Expression) -> Dict[str, Any]:
        """Preserve boolean grouping and left-to-right order without Python recursion."""
        tree = {}
        pending = [(expr, tree)]
        while pending:
            node, out = pending.pop()
            if isinstance(node, exp.Paren):
                pending.append((node.this, out))
            elif isinstance(node, (exp.And, exp.Or)):
                left, right = {}, {}
                out["AND" if isinstance(node, exp.And) else "OR"] = [left, right]
                pending.extend(((node.right, right), (node.left, left)))
            else:
                out.update(self._condition_leaf(node))
        return tree

    def _condition_leaf(self, expr):
        if isinstance(expr, (exp.EQ, exp.GT, exp.LT, exp.GTE, exp.LTE, exp.NEQ)):
            left_table, left_col = self._parse_column_ref(expr.left)
            operator = self._get_operator_symbol(expr)
            value = self._extract_value(expr.right)

            return {
                "conditions": [
                    {"table": left_table, "column": left_col, "operator": operator, "value": value}
                ]
            }

        elif isinstance(expr, exp.In):
            left_table, left_col = self._parse_column_ref(expr.this)
            values = [self._extract_value(v) for v in expr.expressions]

            return {
                "conditions": [
                    {"table": left_table, "column": left_col, "operator": "IN", "value": values}
                ]
            }

        elif isinstance(expr, exp.Between):
            left_table, left_col = self._parse_column_ref(expr.this)
            low = self._extract_value(expr.args.get("low"))
            high = self._extract_value(expr.args.get("high"))

            return {
                "conditions": [
                    {
                        "table": left_table,
                        "column": left_col,
                        "operator": "BETWEEN",
                        "value": (low, high),
                    }
                ]
            }

        elif isinstance(expr, exp.Like):
            left_table, left_col = self._parse_column_ref(expr.this)
            pattern = self._extract_value(expr.expression)

            return {
                "conditions": [
                    {"table": left_table, "column": left_col, "operator": "LIKE", "value": pattern}
                ]
            }
        return {}

    @staticmethod
    def _get_operator_symbol(expr: exp.Expression) -> str:
        """获取运算符符号"""
        op_map = {
            exp.EQ: "=",
            exp.GT: ">",
            exp.LT: "<",
            exp.GTE: ">=",
            exp.LTE: "<=",
            exp.NEQ: "!=",
        }
        return op_map.get(type(expr), "=")

    @staticmethod
    def _extract_value(expr: exp.Expression) -> Any:
        """提取值"""
        if isinstance(expr, exp.Literal):
            return expr.this
        elif isinstance(expr, exp.Column):
            return f"{expr.table}.{expr.name}" if expr.table else expr.name
        else:
            return str(expr)

    def _extract_group_by(self, ast: exp.Select) -> Set[Tuple[Optional[str], str]]:
        """提取GROUP BY列"""
        group_by_cols = set()

        if not ast.args.get("group"):
            return group_by_cols

        for expr in ast.args["group"].expressions:
            for col in expr.find_all(exp.Column):
                table = col.table if col.table else None
                group_by_cols.add((table, col.name))

        return group_by_cols

    def _extract_having(self, ast: exp.Select) -> Dict[str, Any]:
        """提取HAVING条件"""
        having_dict = {}

        if not ast.args.get("having"):
            return having_dict

        having_expr = ast.args["having"].this
        conditions = self._parse_condition_tree(having_expr)

        if conditions:
            having_dict = conditions

        return having_dict

    def _extract_order_by(self, ast: exp.Select) -> Set[Tuple]:
        """提取ORDER BY列 - 确保完整列名"""
        order_by_cols = set()

        if not ast.args.get("order"):
            return order_by_cols

        for ordered_expr in ast.args["order"].expressions:
            column_expr = ordered_expr.this
            direction = "DESC" if ordered_expr.args.get("desc") else "ASC"
            if isinstance(column_expr, exp.Column):
                table = column_expr.table if column_expr.table else None
                column_name = column_expr.name  # sqlglot会保留完整的列名
                order_by_cols.add((table, column_name, direction))
            else:
                columns_in_expr = list(column_expr.find_all(exp.Column))
                if columns_in_expr:
                    for col in columns_in_expr:
                        table = col.table if col.table else None
                        column_name = col.name
                        order_by_cols.add((table, column_name, direction))
                else:
                    expr_str = str(column_expr)
                    order_by_cols.add((None, expr_str, direction))

        return order_by_cols

    def _extract_limit(self, ast: exp.Select) -> Optional[int]:
        """提取LIMIT值"""
        if ast.args.get("limit"):
            limit_expr = ast.args["limit"]
            if isinstance(limit_expr.expression, exp.Literal):
                return int(limit_expr.expression.this)

        return None

    def _extract_aliases(self, ast: exp.Select) -> Set[Tuple[str, str]]:
        """提取表别名 - 修复版

        返回格式: (real_table, alias)
        """
        aliases = set()
        from_clause = ast.args.get("from") or ast.args.get("from_")
        if from_clause is not None:
            from_table = from_clause.this
            if isinstance(from_table, exp.Table):
                real_name = from_table.name
                alias = from_table.alias
                if alias:
                    aliases.add((real_name, alias))
        for join in ast.args.get("joins", ()):
            join_table = join.this

            if isinstance(join_table, exp.Table):
                real_name = join_table.name
                alias = join_table.alias
                if alias:
                    aliases.add((real_name, alias))

        return aliases

    def _extract_ctes(self, ast) -> Dict[str, CQS]:
        ctes = {}
        clause = ast.args.get("with") or ast.args.get("with_")
        if clause is None:
            return ctes
        for cte in clause.expressions:
            if not isinstance(cte.this, exp.Select):
                continue
            child = self._from_ast(cte.this)
            names = cte.alias_column_names
            if names and len(names) != len(cte.this.expressions):
                child._column_alias_mismatch = {
                    "alias_count": len(names),
                    "select_count": len(cte.this.expressions),
                    "aliases": names,
                }
            ctes[cte.alias] = child
        return ctes

    def _extract_subqueries(self, ast) -> List[CQS]:
        # Each SELECT belongs to its nearest parent. Its descendants are handled
        # by the recursive call, and named CTE bodies by _extract_ctes.
        children = []
        for node in ast.walk(prune=lambda n: n is not ast and isinstance(n, (exp.CTE, exp.Select))):
            if node is not ast and isinstance(node, exp.Select):
                children.append(self._from_ast(node))
        return children

    def _is_aggregate_expression(self, expr: exp.Expression) -> bool:
        """检查表达式是否是聚合函数"""
        if isinstance(expr, (exp.Sum, exp.Count, exp.Avg, exp.Max, exp.Min)):
            return True
        if isinstance(expr, exp.Anonymous):
            func_name = str(expr.this).upper() if expr.this else ""
            aggregate_funcs = {"SUM", "COUNT", "AVG", "MAX", "MIN", "STDDEV", "VARIANCE"}
            return func_name in aggregate_funcs

        return False

    def _is_column_in_aggregate(self, col: exp.Column) -> bool:
        """检查列是否在聚合函数内部"""
        current = col.parent
        while current:
            if self._is_aggregate_expression(current):
                return True
            current = current.parent
        return False


def get_group_by_columns(sql: str, dialect: str = "mysql") -> List[str]:
    """提取GROUP BY列( 列名列表 )"""
    parser = SQLParser(dialect)
    cqs, error = parser.parse(sql)

    if error or not cqs:
        return []

    return [col for _, col in cqs.group_by]


def get_order_by_columns(sql: str, dialect: str = "mysql") -> List[str]:
    """提取ORDER BY列( 列名列表 )"""
    parser = SQLParser(dialect)
    cqs, error = parser.parse(sql)

    if error or not cqs:
        return []

    columns = []
    for item in cqs.order_by:
        if isinstance(item, tuple):
            if len(item) >= 2:
                columns.append(item[1])  # 第二个元素是column

    return list(set(columns))


def get_all_columns(sql: str, dialect: str = "mysql") -> Set[Tuple[Optional[str], str]]:
    """提取所有列引用( 带表名 )"""
    parser = SQLParser(dialect)
    cqs, error = parser.parse(sql)

    if error or not cqs:
        return set()

    return cqs.columns


def get_where_structure(sql: str, dialect: str = "mysql") -> Dict:
    """提取WHERE条件结构"""
    parser = SQLParser(dialect)
    cqs, error = parser.parse(sql)

    if error or not cqs:
        return {}

    return cqs.filters


def get_having_structure(sql: str, dialect: str = "mysql") -> Dict:
    """提取HAVING条件结构"""
    parser = SQLParser(dialect)
    cqs, error = parser.parse(sql)

    if error or not cqs:
        return {}

    return cqs.having


def get_subqueries(sql: str, dialect: str = "mysql") -> List:
    """提取子查询"""
    parser = SQLParser(dialect)
    cqs, error = parser.parse(sql)

    if error or not cqs:
        return []

    return cqs.subqueries
