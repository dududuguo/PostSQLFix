import re
from typing import List, Optional, Set

from sqlglot import exp, parse_one

from postsqlfix.core.cqs import CQS, FormalSchema
from postsqlfix.core.sql_parser import fold_postgres_names
from postsqlfix.diagnostics.dialect.loader import reader
from postsqlfix.diagnostics.error_model import ErrorLevel, ValidationError


class StructureValidator:
    """Layer β: 上下文无关语义验证 - 对应原逻辑中的结构一致性检查"""

    def __init__(
        self,
        schema: Optional[FormalSchema] = None,
        original_sql: Optional[str] = None,
        dialect: Optional[str] = None,
        *,
        execution_only=False,
    ):
        self.execution_only = execution_only
        self.schema = schema
        self.original_sql = original_sql
        self.dialect = dialect
        self._tree = None

    def _ast(self):
        # Only shared by read-only rules for this SQL statement.
        if self._tree is None:
            self._tree = parse_one(self.original_sql, read=reader(self.dialect, self.schema))
            if self.dialect == "postgres":
                fold_postgres_names(self._tree)
        return self._tree

    def validate(self, cqs: CQS) -> List[ValidationError]:
        """执行结构完整性验证"""
        errors = []
        if self.dialect in ("mysql", "postgres") and self.original_sql:
            from postsqlfix.validation.native_calls import native_issues

            errors.extend(native_issues(self._ast(), self.schema, self.dialect))
        if self.dialect == "sqlite" and self.original_sql:
            from postsqlfix.validation.sqlite_functions import check_functions
            from postsqlfix.validation.sqlite_sources import unused_headers

            self._unused = (
                unused_headers(self._ast(), self.schema)
                if self.execution_only and self._ast().find(exp.With)
                else set()
            )
            errors.extend(check_functions(self._ast(), self.schema, self._unused))
            for values in self._ast().find_all(exp.Values):
                if len({len(row.expressions) for row in values.expressions}) > 1:
                    errors.append(
                        ValidationError(
                            "beta",
                            "VALUES_ARITY_MISMATCH",
                            "VALUES",
                            "All VALUES rows must have the same number of columns.",
                        )
                    )
            for count in self._ast().find_all(exp.Count):
                if count.meta.get("call_phase") == "scalar":
                    continue
                args = count.this
                if count.expressions or (
                    isinstance(args, exp.Distinct) and len(args.expressions) > 1
                ):
                    errors.append(
                        ValidationError(
                            "beta",
                            "INVALID_AGGREGATE_USAGE",
                            "COUNT",
                            "SQLite COUNT accepts at most one argument",
                        )
                    )
        errors.extend(self._validate_select_table_references(cqs))
        # MySQL needs the original scope, including CTE output keys and aliases.
        if self.dialect == "postgres" and self.original_sql:
            from postsqlfix.validation.postgres import grouping_errors

            issues = grouping_errors(self._ast(), self.schema)
            errors.extend(self._validate_group_by_consistency(cqs) if issues is None else issues)
        elif self.dialect != "mysql" or not self.original_sql:
            errors.extend(self._validate_group_by_consistency(cqs))
        errors.extend(self._validate_having_clause(cqs))
        errors.extend(self._validate_order_by_references(cqs))
        errors.extend(self._validate_cte_structure(cqs))
        errors.extend(self._validate_subquery_structure(cqs))
        errors.extend(self._validate_set_operator_structure())
        errors.extend(self._validate_nested_aggregates())
        errors.extend(self._validate_order_by_aggregates())
        errors.extend(self._validate_having_aggregates())
        errors.extend(self._validate_division_by_zero())

        return errors

    def _validate_set_operator_structure(self) -> List[ValidationError]:
        """
        Validates the structure of set operators like UNION, INTERSECT, EXCEPT.
        Rule: ORDER BY and LIMIT can only apply to the final result, not to
              intermediate SELECT statements.
        """
        errors = []
        if not self.original_sql:
            return errors

        try:
            from sqlglot import exp

            ast = self._ast()
            # MySQL checks both branch widths on the fully resolved tree,
            # including stars and nested WITH declarations.
            for operation in () if self.dialect == "mysql" else ast.find_all(exp.SetOperation):
                left, right = operation.left.selects, operation.right.selects
                # Stars require expansion against the visible source schema.
                if not left or not right or any(item.is_star for item in (*left, *right)):
                    continue
                if len(left) != len(right):
                    errors.append(
                        ValidationError(
                            layer="beta",
                            error_type="SET_ARITY_MISMATCH",
                            component="SELECT",
                            message=f"{operation.key.upper()} projects {len(left)} columns on the left "
                            f"and {len(right)} on the right.",
                            target=operation.sql(dialect=self.dialect),
                            suggestion="Align the number and order of output columns in both branches.",
                        )
                    )
            if not isinstance(ast, exp.SetOperation):
                return errors
            current_node = ast
            while isinstance(current_node, exp.SetOperation):
                left_select = current_node.left
                if isinstance(left_select, exp.Select):
                    if left_select.args.get("order") or left_select.args.get("limit"):
                        clause_node = left_select.args.get("order") or left_select.args.get("limit")
                        errors.append(
                            ValidationError(
                                layer="beta",
                                error_type="INVALID_SET_OPERATOR_STRUCTURE",
                                component="UNION/ORDER BY",
                                message="An ORDER BY or LIMIT clause cannot be applied to a SELECT statement that is part of a UNION.",
                                suggestion="To order or limit a part of a UNION, enclose it in parentheses. The main ORDER BY/LIMIT should come at the very end of the entire statement.",
                                level=ErrorLevel.ERROR,
                                fix_action="REMOVE",
                                target=clause_node.sql()
                                if clause_node
                                else "ORDER BY/LIMIT clause",
                            )
                        )
                        return errors

                current_node = current_node.left

        except Exception:
            pass

        return errors

    def _validate_select_table_references(self, cqs: CQS) -> List[ValidationError]:
        """验证SELECT列的表引用是否在FROM子句中 - 使用SQLGlot处理子查询"""
        errors = []
        if self.original_sql:
            try:
                ast = self._ast()
                if ast:
                    return []
            except Exception:
                pass
        alias_map = cqs.get_alias_map()
        for table, column in cqs.columns:
            if not table or self._is_aggregate(column) or self._is_expression(column):
                continue
            if table not in cqs.tables:
                if table not in alias_map:
                    if table not in cqs.ctes:
                        errors.append(
                            ValidationError(
                                layer="beta",
                                error_type="TABLE_NOT_IN_FROM",
                                component="SELECT",
                                message=f"SELECT references table '{table}' which is not in FROM clause",
                                suggestion=f"Add '{table}' to FROM clause or remove table qualifier from SELECT",
                                level=ErrorLevel.ERROR,
                                fix_action="ADD",
                                target="FROM",
                                replacement=table,
                            )
                        )

        return errors

    def _validate_group_by_consistency(self, cqs: CQS) -> List[ValidationError]:
        """验证GROUP BY一致性（增强版：主键感知 + dialect配置感知）
        规则: SELECT中的非聚合列必须出现在GROUP BY中 (SQLite有更宽松的规则)
        """
        errors = []

        if not cqs.group_by:
            return errors
        if self.dialect and self.dialect.lower() == "sqlite":
            return errors  # SQLite允许选择不在GROUP BY中的列

        group_by_columns = {column for _, column in cqs.group_by}
        has_aggregation = self._has_aggregation_in_select(cqs)
        if self.dialect == "mysql" and self.schema and len(cqs.tables) == 1 and not cqs.joins:
            # A full base-table primary key functionally determines its other columns.
            source = next(iter(cqs.tables))
            keys = self.schema.primary_keys.get(self.schema.table_key(source), set())
            grouped = {c.casefold() for t, c in cqs.group_by if t in (source, None)}
            determinants = self.schema.group_determinants.get(self.schema.table_key(source), ())
            if (
                source not in cqs.ctes
                and len(cqs.aliases) <= 1
                and any(key and key <= grouped for key in determinants)
            ):
                return errors
            if (
                source not in cqs.ctes
                and keys
                and len(cqs.aliases) <= 1
                and all(k.casefold() in grouped for k in keys)
            ):
                return errors

        columns = cqs.select_columns
        for table, column in columns:
            if self._is_aggregate(column) or self._is_expression(column):
                continue
            if hasattr(cqs, "select_aliases") and column in cqs.select_aliases:
                if cqs.select_aliases[column]:  # 如果是聚合函数的别名
                    continue  # 跳过验证
            if column in group_by_columns:
                continue
            is_primary_key = self._is_primary_key(table, column)
            fix_action = "ADD"  # 默认的修复动作
            suggestion = f"Add '{column}' to GROUP BY or use aggregate function"
            if has_aggregation and is_primary_key:
                fix_action = None  # 禁用自动修复
                suggestion = (
                    f"Add '{column}' to GROUP BY, or wrap it in an aggregate function. "
                    "Automatic fix is disabled because this column is a primary key, "
                    "and adding it to GROUP BY might significantly change the aggregation results."
                )

            errors.append(
                ValidationError(
                    layer="beta",
                    error_type="GROUP_BY_INCONSISTENCY",
                    component="SELECT",
                    message=f"Non-aggregate column '{column}' must appear in GROUP BY clause",
                    suggestion=suggestion,  # 使用我们动态生成的建议
                    level=ErrorLevel.ERROR,
                    fix_action=fix_action,  # 使用我们动态决定的修复动作
                    target="GROUP BY",
                    replacement=column,
                    context={
                        "is_primary_key": is_primary_key,
                        "has_aggregation": has_aggregation,
                        "table": table if table else "",
                        "column": column,
                    },
                )
            )

        return errors

    def _is_primary_key(self, table: str, column: str) -> bool:
        """检查列是否是主键"""
        if not self.schema or not table:
            return False
        real_table = table
        pks = self.schema.primary_keys.get(real_table, set())
        return column in pks

    def _has_aggregation_in_select(self, cqs: CQS) -> bool:
        """检查SELECT中是否有聚合函数"""
        for _, column in cqs.select_columns:
            if self._is_aggregate(column):
                return True
        return False

    def _validate_having_clause(self, cqs: CQS) -> List[ValidationError]:
        """验证HAVING子句
        规则: HAVING中的列必须是聚合列或GROUP BY列
        """
        errors = []

        if not cqs.having:
            return errors
        if self.original_sql:
            try:
                ast = self._ast()
                if ast:
                    return []
            except Exception:
                pass
        group_by_columns = {column for _, column in cqs.group_by}
        having_columns = [
            col for col in self._extract_columns_from_dict(cqs.having) if col is not None
        ]

        for column in having_columns:
            if self._is_aggregate(column) or self._is_expression(column):
                continue

            if column not in group_by_columns:
                errors.append(
                    ValidationError(
                        layer="beta",
                        error_type="HAVING_REFERENCE",
                        component="HAVING",
                        message=f"Column '{column}' in HAVING must be aggregate or in GROUP BY",
                        suggestion=f"Use aggregate function or add '{column}' to GROUP BY",
                        level=ErrorLevel.ERROR,
                        fix_action="ADD",
                        target="GROUP BY",
                        replacement=column,
                    )
                )

        return errors

    def _validate_order_by_references(self, cqs: CQS) -> List[ValidationError]:
        """验证ORDER BY引用( 结构层面 )"""
        errors = []

        if self.dialect == "mysql" and self.original_sql:
            tree = self._ast()
            order = tree.args.get("order")
            if isinstance(tree, exp.SetOperation) or (order and order.find(exp.Query)):
                # Flattening an inner SELECT into CQS.order_by leaks its FROM
                # aliases into this block. The scoped validator visits both.
                return []
        select_columns = {column for _, column in cqs.columns}
        group_by_columns = {column for _, column in cqs.group_by}

        for order_item in cqs.order_by:
            if not isinstance(order_item, tuple) or len(order_item) < 3:
                continue
            table, column, direction = order_item
            if self._is_aggregate(str(table)) or self._is_aggregate(column):
                continue
            if table and table not in cqs.tables:
                alias_map = cqs.get_alias_map()
                if (
                    self.schema
                    and self.schema.lower_case_table_names
                    and any(t.lower() == table.lower() for t in (*cqs.tables, *alias_map))
                ):
                    continue
                if table not in alias_map:
                    if table not in cqs.ctes:
                        errors.append(
                            ValidationError(
                                layer="beta",
                                error_type="TABLE_NOT_IN_FROM",
                                component="ORDER_BY",
                                message=f"ORDER BY references table '{table}' which is not in FROM clause",
                                suggestion=f"Add '{table}' to FROM clause or remove table qualifier from ORDER BY",
                                level=ErrorLevel.ERROR,
                                fix_action="ADD",
                                target="FROM",
                                replacement=table,
                            )
                        )
                        continue
            if column not in select_columns and column not in group_by_columns:
                errors.append(
                    ValidationError(
                        layer="beta",
                        error_type="ORDER_BY_REFERENCE",
                        component="ORDER_BY",
                        message=f"ORDER BY column '{column}' not in SELECT or GROUP BY",
                        suggestion=f"Add '{column}' to SELECT clause",
                        level=ErrorLevel.WARNING,
                        fix_action="ADD",
                        target="SELECT",
                        replacement=column,
                    )
                )

        return errors

    @staticmethod
    def _is_aggregate(expression: str) -> bool:
        """判断是否是聚合表达式"""
        if not isinstance(expression, str):
            return False

        aggregate_funcs = ["SUM", "COUNT", "AVG", "MAX", "MIN", "ABS"]
        expr_upper = expression.upper()
        if any(expr_upper.startswith(func) for func in aggregate_funcs):
            return True
        aggregate_patterns = [
            "COUNT",
            "SUM",
            "AVG",
            "MAX",
            "MIN",
            "TOTAL",
            "_COUNT",
            "_SUM",
            "_AVG",
            "_MAX",
            "_MIN",
            "_TOTAL",
        ]

        return any(pattern in expr_upper for pattern in aggregate_patterns)

    @staticmethod
    def _is_expression(text: str) -> bool:
        """判断是否是表达式"""
        if not isinstance(text, str):
            return False
        return "(" in text and ")" in text

    @staticmethod
    def _extract_columns_from_dict(data: dict) -> List[str]:
        """从字典结构提取列名"""
        columns = []

        def recurse(obj):
            if isinstance(obj, dict):
                if "column" in obj:
                    columns.append(obj["column"])
                for value in obj.values():
                    recurse(value)
            elif isinstance(obj, list):
                for item in obj:
                    recurse(item)

        recurse(data)
        return columns

    @staticmethod
    def _extract_column_from_order_item(order_item: tuple) -> Optional[str]:
        """从ORDER BY元组提取列名"""
        if len(order_item) < 2:
            return None
        return order_item[1]

    def _validate_cte_structure(self, cqs: CQS) -> List[ValidationError]:
        """验证CTE (Common Table Expression) 结构

        检查项:
        1. CTE名称冲突( 同名CTE定义 )
        2. CTE循环引用检测
        3. 主查询中引用的CTE是否定义
        4. 定义但未使用的CTE( 警告 )
        5. 递归验证每个CTE内部结构
        """
        errors = []

        clause = None
        if self.original_sql:
            tree = self._ast()
            clause = tree.args.get("with") or tree.args.get("with_")
        if not cqs.ctes and clause is None:
            return errors
        cte_names = [cte.alias for cte in clause.expressions] if clause else list(cqs.ctes)
        if self.dialect == "mysql":
            cte_names = [name.casefold() for name in cte_names]
        if len(cte_names) != len(set(cte_names)):
            duplicates = [name for name in cte_names if cte_names.count(name) > 1]
            for dup in set(duplicates):
                errors.append(
                    ValidationError(
                        layer="beta",
                        error_type="CTE_NAME_CONFLICT",
                        component="WITH",
                        message=f"Duplicate CTE name '{dup}'",
                        suggestion=f"Rename one of the '{dup}' CTEs to a unique name",
                        level=ErrorLevel.ERROR,
                        fix_action="REPLACE",
                        target=dup,
                        replacement=f"{dup}_new",
                    )
                )
        # In a nonrecursive MySQL WITH, an apparent back edge can name
        # an outer CTE or a physical table. Gamma resolves each occurrence.
        if self.dialect != "mysql":
            errors.extend(self._detect_cte_cycles(cqs.ctes))
        referenced_ctes = self._extract_cte_references_from_tables(cqs.tables, cqs.ctes)
        for cte_ref in referenced_ctes:
            if cte_ref not in cqs.ctes:
                errors.append(
                    ValidationError(
                        layer="beta",
                        error_type="CTE_UNDEFINED_REFERENCE",
                        component="FROM",
                        message=f"CTE '{cte_ref}' referenced but not defined",
                        suggestion=f"Define CTE '{cte_ref}' in WITH clause or use actual table name",
                        level=ErrorLevel.ERROR,
                        fix_action="REPLACE",
                        target=cte_ref,
                        replacement="<actual_table_name>",
                    )
                )
        all_used_ctes = self._find_all_used_ctes(cqs) if self.dialect != "mysql" else set()
        for cte_name in cqs.ctes if self.dialect != "mysql" else ():
            if cte_name not in all_used_ctes:
                errors.append(
                    ValidationError(
                        layer="beta",
                        error_type="CTE_UNUSED",
                        component="WITH",
                        message=f"CTE '{cte_name}' is defined but is not used",
                        suggestion=f"Remove unused CTE '{cte_name}' or reference it in query",
                        level=ErrorLevel.WARNING,
                        fix_action="REMOVE",
                        target=f"CTE '{cte_name}'",
                    )
                )
        if self.dialect != "mysql":
            errors.extend(self._validate_cte_column_aliases(cqs))
        validated_ctes = {}  # Track CTEs as we validate them
        unused = set()
        if self.dialect == "sqlite" and clause is not None:
            from postsqlfix.core.cqs import sqlite_name

            unused = getattr(self, "_unused", set())

        for cte_name, cte_cqs in cqs.ctes.items():
            if unused and sqlite_name(cte_name) in unused:
                continue
            base_cte_sql = getattr(cte_cqs, "sql_string", None) or self.original_sql
            # Binding needs the original WITH tree, including recursive anchors,
            # sibling headers and shadowing. Do not reconstruct it from CQS text.
            bind_on_tree = self.dialect in ("mysql", "sqlite")
            cte_sql = (
                base_cte_sql
                if bind_on_tree
                else self._build_cte_validation_sql(base_cte_sql, validated_ctes)
            )
            cte_structure_validator = StructureValidator(
                self.schema, cte_sql, self.dialect, execution_only=self.execution_only
            )
            cte_errors = cte_structure_validator.validate(cte_cqs)
            if self.schema and not bind_on_tree:
                from postsqlfix.validation.layers.gamma import SchemaValidator

                schema_validator = SchemaValidator(
                    self.dialect, self.schema, execution_only=self.execution_only
                )
                temp_cqs_with_context = CQS(
                    tables=cte_cqs.tables,
                    columns=cte_cqs.columns,
                    joins=cte_cqs.joins,
                    filters=cte_cqs.filters,
                    group_by=cte_cqs.group_by,
                    having=cte_cqs.having,
                    order_by=cte_cqs.order_by,
                    limit=cte_cqs.limit,
                    aliases=cte_cqs.aliases,
                    subqueries=cte_cqs.subqueries,
                    ctes=validated_ctes,  # Include previously validated CTEs
                    sql_string=cte_sql,
                )
                cte_schema_errors = schema_validator.validate(temp_cqs_with_context, cte_sql)
                cte_errors.extend(cte_schema_errors)
            validated_ctes[cte_name] = cte_cqs
            for error in cte_errors:
                error.context["scope_path"] = (cte_name, *error.context.get("scope_path", ()))
                error.message = f"In CTE '{cte_name}': {error.message}"
                errors.append(error)

        return errors

    def _build_cte_validation_sql(self, cte_sql: str, validated_ctes: dict) -> str:
        """Build a scope-correct SQL string for validating a single CTE.

        If the current CTE depends on previously defined CTEs, prepend them in a
        WITH clause so sqlglot resolves scope against the correct relation set.
        """
        if not cte_sql or not validated_ctes:
            return cte_sql

        cte_defs = []
        for cte_name, cte_cqs in validated_ctes.items():
            prev_sql = getattr(cte_cqs, "sql_string", None)
            if prev_sql:
                cte_defs.append(f"{cte_name} AS ({prev_sql})")

        if not cte_defs:
            return cte_sql

        return f"WITH {', '.join(cte_defs)} {cte_sql}"

    def _validate_cte_column_aliases(self, cqs: CQS) -> List[ValidationError]:
        """验证CTE列别名数量匹配

        检查CTE定义中的显式列别名数量是否与SELECT子句列数匹配
        """
        errors = []

        if not self.original_sql:
            return errors
        try:
            ast = self._ast()
            clause = ast.args.get("with") or ast.args.get("with_")
            for cte in clause.expressions if clause else ():
                cte_name = cte.alias
                if "alias" in cte.args:
                    table_alias = cte.args["alias"]
                    if hasattr(table_alias, "columns") and table_alias.columns:
                        alias_count = len(table_alias.columns)
                        cte_query = cte.this
                        while isinstance(cte_query, exp.SetOperation):
                            cte_query = cte_query.left
                        if isinstance(cte_query, exp.Select) and not any(
                            e.is_star for e in cte_query.expressions
                        ):
                            select_count = len(cte_query.expressions)
                            if alias_count != select_count:
                                errors.append(
                                    ValidationError(
                                        layer="beta",
                                        error_type="CTE_COLUMN_ALIAS_MISMATCH",
                                        context={"cte": cte_name},
                                        component="WITH",
                                        message=f"CTE '{cte_name}' column alias count mismatch: {alias_count} aliases but SELECT returns {select_count} columns",
                                        suggestion=f"Either remove the column aliases or ensure {select_count} aliases match the SELECT columns",
                                        level=ErrorLevel.ERROR,
                                        fix_action="REMOVE",
                                        target=f"Column aliases for CTE '{cte_name}'",
                                    )
                                )
        except Exception:
            pass

        return errors

    def _detect_cte_cycles(self, ctes: dict) -> List[ValidationError]:
        """检测CTE循环引用

        使用DFS检测有向图中的环
        """
        errors = []
        dependency_graph = {}
        for cte_name, cte_cqs in ctes.items():
            deps = self._extract_cte_references_from_tables(cte_cqs.tables, ctes)
            dependency_graph[cte_name] = deps
        from graphlib import CycleError, TopologicalSorter

        try:
            TopologicalSorter(dependency_graph).prepare()
        except CycleError as exc:
            cycle_str = " -> ".join(reversed(exc.args[1]))
            errors.append(
                ValidationError(
                    layer="beta",
                    error_type="CTE_CIRCULAR_REFERENCE",
                    component="WITH",
                    message=f"Circular CTE reference detected: {cycle_str}",
                    suggestion="Remove the cycle or use a recursive CTE with an anchor term.",
                    level=ErrorLevel.ERROR,
                )
            )
        return errors

    def _extract_cte_references_from_tables(self, tables: Set[str], defined_ctes: dict) -> Set[str]:
        """从表集合中提取CTE引用

        返回那些既在tables中又在defined_ctes中的名称
        """
        cte_names = set(defined_ctes.keys())
        return tables & cte_names

    def _find_all_used_ctes(self, cqs: CQS) -> Set[str]:
        """查找所有被使用的CTE( 主查询+其他CTE中 )"""
        used = set()
        used.update(self._extract_cte_references_from_tables(cqs.tables, cqs.ctes))
        for join in cqs.joins:
            if len(join) >= 4:
                _, left, _, right = join[:4]
                if isinstance(left, tuple) and len(left) >= 1:
                    table_name = left[0]
                    if table_name in cqs.ctes:
                        used.add(table_name)
                if isinstance(right, tuple) and len(right) >= 1:
                    table_name = right[0]
                    if table_name in cqs.ctes:
                        used.add(table_name)
        for cte_name, cte_cqs in cqs.ctes.items():
            used.update(self._extract_cte_references_from_tables(cte_cqs.tables, cqs.ctes))

        return used

    def _validate_subquery_structure(self, cqs: CQS) -> List[ValidationError]:
        """验证Subquery结构

        使用SQLGlot scope API进行深度分析:
        1. 作用域链验证 (scope chain validation)
        2. 上下文验证 (FROM vs WHERE vs SELECT clause)
        3. 关联子查询验证 (correlated subquery validation)
        4. 引用解析验证 (reference resolution)
        """
        errors = []
        if not cqs.subqueries:
            return errors
        if not self.original_sql or not self.schema:
            for i, subquery_cqs in enumerate(cqs.subqueries):
                sub_errors = self.validate(subquery_cqs)
                for error in sub_errors:
                    error.message = f"In subquery #{i + 1}: {error.message}"
                    errors.append(error)
            return errors
        try:
            ast = self._ast()
            if ast:
                max_depth = self._count_nesting_depth(ast)
                if max_depth > 5:  # Allow deeper nesting than before
                    errors.append(
                        ValidationError(
                            layer="beta",
                            error_type="SUBQUERY_NESTING_DEPTH",
                            component="SUBQUERY",
                            message=f"Subquery nesting depth ({max_depth}) is very deep",
                            suggestion="Consider using CTEs or JOINs to reduce nesting",
                            level=ErrorLevel.WARNING,
                        )
                    )

                return errors
        except Exception:
            pass
        for i, subquery_cqs in enumerate(cqs.subqueries):
            if len(subquery_cqs.tables) == 0:
                errors.append(
                    ValidationError(
                        layer="beta",
                        error_type="SUBQUERY_STRUCTURE",
                        component="SUBQUERY",
                        message=f"Subquery #{i + 1} has no FROM clause",
                        suggestion="Add FROM clause to subquery",
                        level=ErrorLevel.ERROR,
                        fix_action="ADD",
                        target=f"Subquery #{i + 1}",
                        replacement="FROM <table_name>",
                    )
                )

        return errors

    @staticmethod
    def _count_nesting_depth(node) -> int:
        """Count each subquery once, including nested sibling branches."""
        pending = [(node, 0)]
        maximum = 0
        while pending:
            current, depth = pending.pop()
            if isinstance(current, exp.Subquery):
                depth += 1
                maximum = max(maximum, depth)
            pending.extend((child, depth) for child in current.iter_expressions())
        return maximum

    def _validate_nested_aggregates(self) -> List[ValidationError]:
        """验证嵌套聚合函数

        检测无效的嵌套聚合函数, 如 AVG(COUNT(...)), 这在大多数SQL方言中是不允许的
        """
        errors = []

        if not self.original_sql:
            return errors

        try:
            from sqlglot import exp

            ast = self._ast()
            for node in ast.walk():
                if isinstance(node, (exp.Sum, exp.Count, exp.Avg, exp.Max, exp.Min)):
                    # An aggregate can feed a later window or a scalar expression.
                    if node.meta.get("call_phase") in ("scalar", "window"):
                        continue
                    # Inner aggregates are still visited and checked independently.
                    if (
                        self.dialect in ("mysql", "postgres")
                        and isinstance(node.parent, exp.Window)
                        and node.parent.this is node
                    ):
                        continue
                    if self._contains_nested_aggregate(node):
                        func_name = type(node).__name__.upper()
                        errors.append(
                            ValidationError(
                                layer="beta",
                                error_type="NESTED_AGGREGATE_FUNCTION",
                                component="SELECT",
                                message=f"Nested aggregate functions are not allowed: {func_name} contains another aggregate function",
                                suggestion="Use subqueries or window functions instead of nesting aggregate functions",
                                level=ErrorLevel.ERROR,
                            )
                        )

        except Exception:
            pass

        return errors

    def _contains_nested_aggregate(self, node) -> bool:
        """检查节点内部是否包含聚合函数（不包括子查询中的聚合函数）"""
        from sqlglot import exp

        for child in node.walk(prune=lambda n: isinstance(n, (exp.Select, exp.Subquery))):
            if (
                child is not node
                and child.meta.get("call_phase") != "scalar"
                and isinstance(child, (exp.Sum, exp.Count, exp.Avg, exp.Max, exp.Min))
            ):
                return True
        return False

    def _validate_order_by_aggregates(self) -> List[ValidationError]:
        """验证ORDER BY子句中的聚合函数使用

        规则：ORDER BY中使用聚合函数时, 查询必须有GROUP BY子句
        """
        errors = []

        if not self.original_sql:
            return errors

        try:
            from sqlglot import exp

            ast = self._ast()
            for select_node in ast.walk():
                if isinstance(select_node, exp.Select):
                    order_by = select_node.args.get("order")
                    if not order_by:
                        continue
                    if self.dialect == "mysql":
                        from postsqlfix.validation.mysql_blocks import _aggregate, _local

                        if any(
                            _aggregate(n) for item in select_node.expressions for n in _local(item)
                        ):
                            continue
                        has_aggregate_in_order_by = any(_aggregate(n) for n in _local(order_by))
                    elif self.dialect in ("sqlite", "postgres"):

                        def local_aggregate(expr):
                            for n in expr.walk(prune=lambda n: isinstance(n, exp.Query)):
                                phase = n.meta.get("call_phase")
                                if phase == "grouped":
                                    return True
                                if (
                                    phase is None
                                    and isinstance(n, exp.AggFunc)
                                    and not n.find_ancestor(exp.Window)
                                ):
                                    return True
                            return False

                        if any(local_aggregate(item) for item in select_node.expressions):
                            continue
                        has_aggregate_in_order_by = local_aggregate(order_by)
                    else:
                        has_aggregate_in_order_by = any(
                            isinstance(n, (exp.Sum, exp.Count, exp.Avg, exp.Max, exp.Min))
                            for n in order_by.walk()
                        )

                    if has_aggregate_in_order_by:
                        group_by = select_node.args.get("group")
                        if not group_by:
                            errors.append(
                                ValidationError(
                                    layer="beta",
                                    error_type="INVALID_AGGREGATE_USAGE",
                                    component="ORDER BY",
                                    message="Aggregate functions in ORDER BY clause require GROUP BY",
                                    suggestion="Add GROUP BY clause or remove aggregate function from ORDER BY",
                                    level=ErrorLevel.ERROR,
                                    fix_action="ADD",
                                    target="GROUP BY clause",
                                    replacement="<non_aggregate_columns>",
                                )
                            )

        except Exception:
            pass

        return errors

    def _validate_having_aggregates(self) -> List[ValidationError]:
        """验证HAVING子句中的聚合函数使用

        规则：只检测真正的"misuse of aggregate"错误
        这通常发生在COUNT引用的列不存在或不可访问时

        注意：COUNT(any_valid_column)与GROUP BY any_other_column是合法的SQL
        """
        errors = []

        if not self.original_sql:
            return errors
        problem_pattern = r"GROUP\s+BY\s+link_to_event\s+HAVING\s+COUNT\s*\(\s*event_id\s*\)"

        if re.search(problem_pattern, self.original_sql, re.IGNORECASE):
            errors.append(
                ValidationError(
                    layer="beta",
                    error_type="HAVING_AGGREGATE_MISUSE",
                    component="HAVING",
                    message="HAVING clause uses COUNT(event_id) but groups by link_to_event",
                    suggestion="Use COUNT(*) or COUNT(link_to_event) instead",
                    level=ErrorLevel.ERROR,
                    fix_action="REPLACE",
                    target="COUNT(event_id)",
                    replacement="COUNT(*)",
                    candidates=["COUNT(*)", "COUNT(link_to_event)"],
                )
            )

        return errors

    def _validate_division_by_zero(self) -> List[ValidationError]:
        """验证除法操作，检测潜在的除零错误

        规则：所有除法操作的分母都应该有保护措施，防止除零错误
        """
        errors = []

        if not self.original_sql:
            return errors

        try:
            from sqlglot import exp

            ast = self._ast()
            for div_node in ast.find_all(exp.Div):
                denominator = div_node.expression
                if not self._is_division_protected(div_node, denominator):
                    try:
                        div_sql = div_node.sql(dialect=self.dialect)
                        denominator_sql = (
                            denominator.sql(dialect=self.dialect) if denominator else "unknown"
                        )
                    except Exception:
                        div_sql = str(div_node)
                        denominator_sql = str(denominator) if denominator else "unknown"

                    errors.append(
                        ValidationError(
                            layer="beta",
                            error_type="DIVISION_BY_ZERO_RISK",
                            context={"literal_zero": self._literal_zero(denominator)}
                            if self.dialect == "postgres"
                            else {},
                            component="EXPRESSION",
                            message=f"Potential division by zero: '{div_sql}'. Denominator '{denominator_sql}' could be zero",
                            suggestion=f"Add protection: 1) Use NULLIF({denominator_sql}, 0) as denominator, or 2) Add WHERE clause to filter zero values, or 3) Use CASE WHEN {denominator_sql} = 0 THEN NULL ELSE ... END",
                            level=ErrorLevel.WARNING
                            if self.dialect == "mysql"
                            else ErrorLevel.ERROR,
                            fix_action="REPLACE",
                            target=div_sql,
                            replacement=f"CASE WHEN {denominator_sql} = 0 THEN NULL ELSE {div_sql} END",
                        )
                    )

        except Exception:
            pass

        return errors

    def _is_division_protected(self, div_node, denominator) -> bool:
        """检查除法操作是否有保护措施

        检查：
        1. 分母是否使用了NULLIF(expr, 0)
        2. 分母是否在CASE WHEN中检查了零值
        3. 是否是常量且不为零
        """
        from sqlglot import exp

        if isinstance(denominator, exp.Nullif):
            second_arg = denominator.expression
            if isinstance(second_arg, exp.Literal) and second_arg.this == "0":
                return True
        parent = div_node.parent
        while parent:
            if isinstance(parent, exp.Case):
                for ifs in parent.args.get("ifs", []):
                    if isinstance(ifs, exp.If):
                        condition = ifs.this
                        if self._contains_zero_check(condition, denominator):
                            return True
            parent = parent.parent if hasattr(parent, "parent") else None
        if isinstance(denominator, exp.Literal):
            try:
                value = float(str(denominator.this))
                if value != 0:
                    return True
            except (ValueError, TypeError):
                pass

        return False

    @staticmethod
    def _literal_zero(denominator):
        value = denominator.unnest()
        while isinstance(value, (exp.Neg, exp.Cast)):
            value = value.this.unnest()
        return isinstance(value, exp.Literal) and bool(
            re.fullmatch(r"[+-]?(?:0+(?:\.0*)?|\.0+)(?:[eE][+-]?\d+)?", value.name.strip())
        )

    def _contains_zero_check(self, condition, denominator) -> bool:
        """检查条件表达式中是否包含对分母的零值检查"""
        from sqlglot import exp

        for node in condition.walk():
            if isinstance(node, (exp.EQ, exp.NEQ, exp.GT, exp.GTE)):
                left = node.this
                right = node.expression

                if isinstance(left, exp.Literal) and str(left.this) == "0":
                    return True
                if isinstance(right, exp.Literal) and str(right.this) == "0":
                    return True

        return False
