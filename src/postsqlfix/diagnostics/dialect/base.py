"""方言检测器基类（声明式规则引擎版）"""

import re
from typing import Any, Dict, List, Optional, Set

import sqlglot
import sqlglot.errors
from sqlglot import exp

from postsqlfix.diagnostics.base import BaseDiagnostic, DiagnosticResult, DiagnosticSeverity
from postsqlfix.diagnostics.dialect.loader import DialectConfig, load_dialect_config


class DialectChecker(BaseDiagnostic):
    """方言检测器基类 - 基于 AST 的声明式规则引擎"""

    def __init__(self, dialect: str, *, config=None):
        """
        Args:
            dialect: 方言名称 ('mysql', 'postgres', 'sqlite' ...)
        """
        self.config: DialectConfig = config or load_dialect_config(dialect)
        if config and self.config.sqlglot_dialect != load_dialect_config(dialect).sqlglot_dialect:
            raise ValueError("Dialect configuration does not match the SQL parser")
        self._reserved_keywords: Set[str] = self.config.reserved_keywords
        self._sqlglot_dialect: str = self.config.sqlglot_dialect

    @property
    def category(self) -> str:
        return "dialect"

    @property
    def dialect_name(self) -> str:
        return self.config.dialect_name

    @property
    def _get_sqlglot_dialect(self) -> str:
        return self.config.dialect_name

    def structural_issues(self, tree, sql):
        return ()

    def function_hints(self, tree, sql):
        return ()

    def configured_calls(self, tree, sql):
        return ()

    def check(self, sql: str, **kwargs) -> List[DiagnosticResult]:
        results: List[DiagnosticResult] = []
        results.extend(self._check_raw_sql_patterns(sql))

        try:
            ast = sqlglot.parse_one(sql, read=self._sqlglot_dialect)
        except (sqlglot.errors.ParseError, Exception):
            return results

        if kwargs.get("include_structure", True):
            for issue in self.structural_issues(ast, sql):
                results.append(
                    DiagnosticResult(
                        severity=DiagnosticSeverity.ERROR,
                        category="dialect",
                        issue_type=issue.error_type,
                        message=issue.message,
                        suggestion=issue.suggestion,
                    )
                )
            for hint in self.function_hints(ast, sql):
                results.append(
                    DiagnosticResult(
                        severity=DiagnosticSeverity.WARNING,
                        category="dialect",
                        issue_type=hint.error_type,
                        message=hint.message,
                        suggestion=hint.suggestion,
                    )
                )
        results.extend(self.configured_calls(ast, sql))
        all_rules = self.config.get_enabled_function_validation_rules()
        # SQLGlot also classifies boolean connectors as Func. Rendering their
        # operands to guess a function name copies the entire predicate subtree.
        func_like_nodes = [
            node
            for node in ast.find_all((exp.Func, exp.Anonymous))
            if not isinstance(node, (exp.And, exp.Or))
        ]

        for func_node in func_like_nodes:
            func_name = self._extract_function_name(func_node)
            _DATE_PART_TYPES = tuple(
                t
                for t in (
                    getattr(exp, n, None)
                    for n in ("Day", "Month", "Year", "Hour", "Minute", "Second")
                )
                if t is not None
            )
            _DATE_FUNC_TYPES = tuple(
                t
                for t in (
                    getattr(exp, n, None)
                    for n in ("DateDiff", "TimestampDiff", "DateAdd", "DateSub", "Extract")
                )
                if t is not None
            )
            if _DATE_PART_TYPES and isinstance(func_node, _DATE_PART_TYPES):
                if (
                    func_node.parent
                    and _DATE_FUNC_TYPES
                    and isinstance(func_node.parent, _DATE_FUNC_TYPES)
                ):
                    continue

            for rule in all_rules:
                try:
                    ok = self._evaluate_rule_condition(func_node, func_name, rule, sql)
                    if ok:
                        diag = self._create_diagnostic_from_flat_rule(
                            func_node, func_name, rule, sql
                        )
                        if diag:
                            results.append(diag)
                except Exception:
                    continue

        return results

    def _check_raw_sql_patterns(self, sql: str) -> List[DiagnosticResult]:
        results: List[DiagnosticResult] = []
        if self._sqlglot_dialect == "sqlite":
            if re.search(r"\bQUALIFY\b", sql, re.IGNORECASE):
                results.append(
                    DiagnosticResult(
                        severity=DiagnosticSeverity.ERROR,
                        category="dialect",
                        issue_type="UNSUPPORTED_CLAUSE",
                        message="QUALIFY clause is not supported in SQLite",
                        suggestion="Rewrite QUALIFY by computing ROW_NUMBER() in a subquery/CTE and filtering with WHERE in an outer query",
                    )
                )
        return results

    def _evaluate_rule_condition(
        self, func_node: exp.Expression, func_name: Optional[str], rule: Dict[str, Any], sql: str
    ) -> bool:
        """
        评估规则的 condition 字段（支持 and/or/not + 原子条件）
        """
        condition = rule.get("condition")
        if not condition:
            return False
        return self._evaluate_condition_recursive(func_node, func_name or "", condition)

    def _evaluate_condition_recursive(
        self, func_node: exp.Expression, func_name: str, condition: Dict[str, Any]
    ) -> bool:
        """
        递归评估条件树：
        - 组合：and / or / not
        - 原子：function_name_match / argument_count / ast_node_check
        """
        ctype = (condition.get("type") or "").lower()

        if ctype == "and":
            conds = condition.get("conditions", [])
            return all(self._evaluate_condition_recursive(func_node, func_name, c) for c in conds)

        if ctype == "or":
            conds = condition.get("conditions", [])
            return any(self._evaluate_condition_recursive(func_node, func_name, c) for c in conds)

        if ctype == "not":
            inner = condition.get("condition")
            return not self._evaluate_condition_recursive(func_node, func_name, inner)
        return self._evaluate_atomic_condition(func_node, func_name, condition)

    def _evaluate_atomic_condition(
        self, func_node: exp.Expression, func_name: str, condition: Dict[str, Any]
    ) -> bool:
        """
        原子条件：
        - function_name_match
        - argument_count
        - ast_node_check（支持声明式原语树或旧字符串）
        """
        ctype = (condition.get("type") or "").lower()

        if ctype == "function_name_match":
            expected = (condition.get("value") or "").upper()
            return (func_name or "").upper() == expected

        if ctype == "argument_count":
            operator = condition.get("operator")
            value = condition.get("value")
            if value is None:
                return False
            arg_count = self._get_argument_count(func_node)
            return self._compare_values(arg_count, operator, value)

        if ctype == "ast_node_check":
            target = condition.get("target", "first_argument")
            nth = condition.get("nth")  # for nth_argument
            check_spec = condition.get("check")
            targets = self._get_target_nodes(func_node, target, nth=nth)
            if not targets:
                return False
            for t in targets:
                if self._evaluate_ast_check(t, check_spec):
                    return True
            return False
        return False

    def _evaluate_ast_check(self, node: exp.Expression, check_spec: Any) -> bool:
        """
        解释执行 AST 节点检查：
        - dict 规则树（新声明式）
        - str（旧版字符串检查，向后兼容）
        """
        if isinstance(check_spec, str):
            return self._perform_ast_check_legacy(node, check_spec)

        if not isinstance(check_spec, dict):
            return False

        ctype = (check_spec.get("type") or "").lower()
        if ctype in ("and", "or"):
            conds = check_spec.get("conditions", [])
            vals = [self._evaluate_ast_check(node, c) for c in conds]
            return all(vals) if ctype == "and" else any(vals)

        if ctype == "not":
            inner = check_spec.get("condition")
            return not self._evaluate_ast_check(node, inner)
        if ctype == "node_type_is":
            want = check_spec.get("value")
            return node.__class__.__name__ == want
        if ctype == "numeric_operand_contains":
            # Arithmetic carries the operand type. An outer cast or a function
            # such as COUNT can change the result type, so stop at that node.
            numeric = (
                exp.Paren,
                exp.Neg,
                exp.Add,
                exp.Sub,
                exp.Mul,
                exp.Div,
                exp.Mod,
                exp.Sum,
                exp.Avg,
            )
            nodes = node.walk(prune=lambda n: not isinstance(n, numeric))
            return any(self._evaluate_ast_check(n, check_spec["spec"]) for n in nodes)
        if ctype == "node_property_check":
            path = check_spec.get("property")
            op = check_spec.get("operator")
            expect = check_spec.get("value")
            actual = self._resolve_property_path(node, path)
            return self._compare_dynamic(actual, op, expect)
        if ctype == "node_literal_check":
            if not isinstance(node, exp.Literal):
                return False
            op = check_spec.get("operator")
            expect = check_spec.get("value")
            actual = node.this  # sqlglot Literal 的原始值
            return self._compare_dynamic(actual, op, expect)
        if ctype in ("node_contains", "node_not_contains", "node_child_check"):
            return self._eval_structure_primitive(node, check_spec)
        if ctype == "node_sql_match":
            regex = check_spec.get("regex", "")
            try:
                text = node.sql(dialect=self._sqlglot_dialect)
            except Exception:
                text = ""
            return re.search(regex, text, re.IGNORECASE) is not None
        if ctype == "node_identifier_match":
            which = check_spec.get("which", "name")
            regex = check_spec.get("regex", "")
            ident = self._extract_identifier(node, which)
            if ident is None:
                return False
            return re.search(regex, ident, re.IGNORECASE) is not None
        return False

    def _perform_ast_check_legacy(self, node: exp.Expression, check: str) -> bool:
        """
        旧字符串式检查的向后兼容实现。
        """
        if check == "is_integer_expression":
            return isinstance(node, (exp.Count, exp.Sum))
        if check == "contains_float_cast":
            for cast_node in node.find_all(exp.Cast):
                to = cast_node.args.get("to")
                if to:
                    t = to.sql(dialect=self._sqlglot_dialect).upper()
                    if "FLOAT" in t or "DOUBLE PRECISION" in t:
                        return True
            return False
        if check == "contains_cast_to_invalid_type":
            return self._contains_cast_to_invalid_type(node)
        return False

    def _get_target_nodes(
        self, func_node: exp.Expression, target: str, *, nth: Optional[int] = None
    ) -> List[exp.Expression]:
        target = (target or "").lower()
        nodes: List[exp.Expression] = []

        if target == "first_argument":
            node = func_node.args.get("this")
            if node is None:
                exprs = func_node.args.get("expressions") or []
                if exprs:
                    node = exprs[0]
            if node:
                nodes.append(node)

        elif target == "second_argument":
            exprs = func_node.args.get("expressions") or []
            if len(exprs) >= 1:
                nodes.append(exprs[0])

        elif target in ("all_arguments", "any_argument"):
            if func_node.args.get("this"):
                nodes.append(func_node.args["this"])
            nodes.extend(func_node.args.get("expressions") or [])

        elif target == "nth_argument" and nth is not None:
            flat: List[exp.Expression] = []
            if func_node.args.get("this"):
                flat.append(func_node.args["this"])
            flat.extend(func_node.args.get("expressions") or [])
            if 1 <= nth <= len(flat):
                nodes.append(flat[nth - 1])

        elif target == "callee":
            nodes.append(func_node)

        return nodes

    def _resolve_property_path(self, node: exp.Expression, path: Optional[str]) -> Any:
        """
        解析点路径，如 'to.this.name'，在 sqlglot 节点的 args/属性中查找。
        自动展开枚举为其 name。
        """
        if not path:
            return None
        cur: Any = node
        for key in path.split("."):
            if cur is None:
                return None
            if isinstance(cur, exp.Expression):
                if key in (cur.args or {}):
                    cur = cur.args.get(key)
                else:
                    cur = getattr(cur, key, None)
            elif isinstance(cur, dict):
                cur = cur.get(key)
            else:
                cur = getattr(cur, key, None) if hasattr(cur, key) else None
        try:
            from enum import Enum

            if isinstance(cur, Enum):
                return cur.name
        except Exception:
            pass
        if isinstance(cur, exp.Expression):
            try:
                return cur.sql(dialect=self._sqlglot_dialect)
            except Exception:
                return str(cur)

        return cur

    def _eval_structure_primitive(self, node: exp.Expression, spec: Dict[str, Any]) -> bool:
        """
        结构类原语解释：
        - node_contains：子树任意节点满足 spec 即 True
        - node_not_contains：子树无任何节点满足 spec 即 True
        - node_child_check：仅直接孩子中存在满足 spec 的节点
        """
        ctype = (spec.get("type") or "").lower()
        inner = spec.get("spec")

        if ctype == "node_contains":
            for n in self._iter_subtree(node):
                if self._evaluate_ast_check(n, inner):
                    return True
            return False

        if ctype == "node_not_contains":
            for n in self._iter_subtree(node):
                if self._evaluate_ast_check(n, inner):
                    return False
            return True

        if ctype == "node_child_check":
            for child in (node.args or {}).values():
                if isinstance(child, list):
                    for c in child:
                        if isinstance(c, exp.Expression) and self._evaluate_ast_check(c, inner):
                            return True
                elif isinstance(child, exp.Expression) and self._evaluate_ast_check(child, inner):
                    return True
            return False

        return False

    def _iter_subtree(self, node: exp.Expression):
        """
        遍历子树（含自身），bfs 优先；若 walk 不可用则递归兜底。
        """
        try:
            for n, _ in node.walk(bfs=True):
                yield n
        except Exception:
            yield node
            for child in (node.args or {}).values():
                if isinstance(child, list):
                    for c in child:
                        if isinstance(c, exp.Expression):
                            yield from self._iter_subtree(c)
                elif isinstance(child, exp.Expression):
                    yield from self._iter_subtree(child)

    def _extract_identifier(self, node: exp.Expression, which: str) -> Optional[str]:
        """
        从节点中提取标识符：
        which: name | table | column | alias
        """
        which = (which or "name").lower()
        if isinstance(node, exp.Column):
            if which in ("name", "column"):
                return node.name
            if which == "table":
                return node.table

        if isinstance(node, exp.Table):
            if which in ("name", "table"):
                return node.name

        if isinstance(node, exp.Alias):
            if which in ("name", "alias"):
                return node.alias
        try:
            if which == "name" and hasattr(node, "this"):
                inner = getattr(node, "this", None)
                if hasattr(inner, "this"):
                    return str(inner.this)
                if hasattr(inner, "name"):
                    return str(inner.name)
        except Exception:
            pass

        return None

    def _create_diagnostic_from_flat_rule(
        self, func_node: exp.Expression, func_name: Optional[str], rule: Dict[str, Any], sql: str
    ) -> Optional[DiagnosticResult]:
        """
        从规则构造 DiagnosticResult，保持与旧实现一致的结构与模板语义。
        """
        severity = self._parse_severity(rule.get("severity", "warning"))
        location = self._get_node_location(func_node, sql) or "unknown location"
        first_arg = func_node.args.get("this")
        try:
            expr_sql = first_arg.sql(dialect=self._sqlglot_dialect) if first_arg else "unknown"
        except Exception:
            expr_sql = "unknown"

        arg_count = self._get_argument_count(func_node)

        message = self._format_template(
            rule.get("message_template", "Function validation failed"),
            expr=expr_sql,
            arg_count=arg_count,
            function_name=(func_name or ""),
        )
        suggestion = self._format_template(
            rule.get("suggestion_template", ""),
            expr=expr_sql,
            arg_count=arg_count,
            function_name=(func_name or ""),
        )

        return DiagnosticResult(
            severity=severity,
            category=self.category,
            issue_type=rule.get("issue_type", "FUNCTION_VALIDATION"),
            message=message,
            location=location,
            suggestion=suggestion,
        )

    def _extract_function_name(self, func_node: exp.Expression) -> Optional[str]:
        node_type = func_node.__class__.__name__
        mapping = {
            "Round": "ROUND",
            "Count": "COUNT",
            "Sum": "SUM",
            "Max": "MAX",
            "Min": "MIN",
            "Avg": "AVG",
            "Coalesce": "COALESCE",
            "Concat": "CONCAT",
            "Substring": "SUBSTRING",
            "Year": "YEAR",
            "Month": "MONTH",
            "Day": "DAY",
            "Hour": "HOUR",
            "Minute": "MINUTE",
            "Second": "SECOND",
            "TimestampDiff": "TIMESTAMPDIFF",
            "DateDiff": "DATEDIFF",
        }
        if node_type in mapping:
            return mapping[node_type]
        try:
            if hasattr(func_node, "this"):
                inner = func_node.this
                if hasattr(inner, "this"):
                    return str(inner.this).upper()
                if hasattr(inner, "name"):
                    return str(inner.name).upper()
        except Exception:
            pass
        try:
            sql_text = func_node.sql(dialect=self._sqlglot_dialect)
            m = re.match(r"\s*([A-Za-z_][A-Za-z0-9_]*)\s*\(", sql_text)
            if m:
                return m.group(1).upper()
        except Exception:
            pass

        return None

    def _contains_cast_to_invalid_type(self, node: exp.Expression) -> bool:
        """
        旧逻辑保留：检查是否包含无效的类型转换（基于 DialectConfig 的 is_valid_type）。
        """
        for cast_node in node.find_all(exp.Cast):
            target_type = cast_node.args.get("to")
            if target_type:
                try:
                    type_name = target_type.sql(dialect=self._sqlglot_dialect).upper()
                except Exception:
                    type_name = str(target_type).upper()
                base = type_name.split("(")[0].strip()
                if not self.config.is_valid_type(base):
                    return True
        return False

    def _get_argument_count(self, func_node: exp.Expression) -> int:
        """
        获取函数参数个数（首参 this + expressions 列表）
        特殊处理 SUBSTRING 等具有特定参数结构的函数
        """
        count = 0
        if isinstance(func_node, exp.Round):
            return int(func_node.this is not None) + int(func_node.args.get("decimals") is not None)
        if isinstance(func_node, exp.Substring):
            if func_node.args.get("this"):
                count += 1
            if func_node.args.get("start"):
                count += 1
            if func_node.args.get("length"):
                count += 1
            return count
        if func_node.args.get("this"):
            count += 1
        expressions = func_node.args.get("expressions")
        if expressions:
            count += len(expressions)
        return count

    def _get_node_location(self, node: exp.Expression, sql: str) -> Optional[str]:
        """
        获取 AST 节点在 SQL 文本中的位置（保持旧格式）
        """
        try:
            node_sql = node.sql(dialect=self._sqlglot_dialect)
            pos = sql.find(node_sql)
            snippet = node_sql[:50] + "..." if len(node_sql) > 50 else node_sql
            if pos >= 0:
                return f"at position {pos}: '{snippet}'"
            return f"in: '{snippet}'"
        except Exception:
            return None

    def _parse_severity(self, severity_str: str) -> DiagnosticSeverity:
        return (
            DiagnosticSeverity.ERROR
            if (severity_str or "").lower() == "error"
            else DiagnosticSeverity.WARNING
        )

    def _format_template(self, template: str, **kwargs) -> str:
        try:
            return (template or "").format(**kwargs)
        except (KeyError, ValueError):
            return template or ""

    def _compare_values(self, actual: Any, operator: str, expected: Any) -> bool:
        op = (operator or "").lower()
        if op == "gt":
            return actual > expected
        if op == "lt":
            return actual < expected
        if op == "eq":
            return actual == expected
        if op == "gte":
            return actual >= expected
        if op == "lte":
            return actual <= expected
        if op == "ne":
            return actual != expected
        return False

    def _compare_dynamic(self, actual: Any, operator: str, expected: Any) -> bool:
        """
        更通用的比较操作，支持：
        eq, ne, lt, lte, gt, gte, in, nin, contains, regex_match
        """
        op = (operator or "").lower()
        if op == "eq":
            return actual == expected
        if op == "ne":
            return actual != expected
        if op == "lt":
            return self._coerce_num(actual) < self._coerce_num(expected)
        if op == "lte":
            return self._coerce_num(actual) <= self._coerce_num(expected)
        if op == "gt":
            return self._coerce_num(actual) > self._coerce_num(expected)
        if op == "gte":
            return self._coerce_num(actual) >= self._coerce_num(expected)
        if op == "in":
            return actual in (expected or [])
        if op == "nin":
            return actual not in (expected or [])
        if op == "contains":
            try:
                return expected in actual
            except TypeError:
                return False
        if op == "regex_match":
            actual_str = str(actual) if actual is not None else ""
            if isinstance(expected, list):
                return any(
                    re.search(str(pattern), actual_str, re.IGNORECASE) is not None
                    for pattern in expected
                )
            else:
                return re.search(str(expected), actual_str, re.IGNORECASE) is not None
        return False

    def _coerce_num(self, x: Any) -> float:
        try:
            return float(x)
        except Exception:
            return float("nan")
