"""
Subquery Analysis Module

Handles subquery validation using SQLGlot's scope API including:
- Scope chain validation for column references
- Context validation (FROM vs WHERE vs SELECT clause subqueries)
- Correlation analysis
- Schema consistency validation
"""

from dataclasses import dataclass
from enum import Enum
from typing import Dict, List, Optional, Set, Tuple

import sqlglot
from sqlglot import exp
from sqlglot.optimizer.scope import traverse_scope

from postsqlfix.core.cqs import FormalSchema
from postsqlfix.diagnostics.error_model import ValidationError


class SubqueryContext(Enum):
    """Subquery usage context"""

    FROM_CLAUSE = "from"  # FROM (SELECT ...) AS alias
    WHERE_CLAUSE = "where"  # WHERE col IN (SELECT ...)
    SELECT_CLAUSE = "select"  # SELECT (SELECT ...) AS col
    HAVING_CLAUSE = "having"  # HAVING COUNT(*) > (SELECT ...)
    EXISTS_CLAUSE = "exists"  # WHERE EXISTS (SELECT ...)


@dataclass
class SubqueryScope:
    """Represents a subquery scope with metadata"""

    scope_id: int
    expression: exp.Expression
    context: SubqueryContext
    sources: Set[str]  # Tables available in this scope
    outer_references: Set[Tuple[str, str]]  # (table, column) refs to outer scope
    is_correlated: bool
    parent_scope_id: Optional[int] = None
    depth: int = 0


@dataclass
class ScopeChain:
    """Represents the complete scope chain for a query"""

    scopes: List[SubqueryScope]
    scope_map: Dict[int, SubqueryScope]  # scope_id -> scope
    parent_child_map: Dict[int, List[int]]  # parent_id -> [child_ids]


class SubqueryAnalyzer:
    """Analyzes subqueries using SQLGlot scope API"""

    def __init__(self, schema: FormalSchema, dialect: str = "mysql"):
        self.schema = schema
        self.dialect = dialect

    def analyze_subqueries(self, sql: str) -> Tuple[ScopeChain, List[ValidationError]]:
        """Analyze all subqueries in SQL using scope API

        Returns:
            (ScopeChain, validation_errors)
        """
        try:
            ast = sqlglot.parse_one(sql, dialect=self.dialect)
            scope_chain = self._build_scope_chain(ast)
            errors = self._validate_scope_chain(scope_chain)

            return scope_chain, errors

        except Exception as e:
            return ScopeChain([], {}, {}), [
                ValidationError(
                    layer="beta",
                    error_type="SUBQUERY_PARSE_ERROR",
                    component="SUBQUERY",
                    message=f"Failed to analyze subqueries: {str(e)}",
                )
            ]

    def _build_scope_chain(self, ast: exp.Expression) -> ScopeChain:
        """Build complete scope chain using traverse_scope"""
        scopes = []
        scope_map = {}
        parent_child_map = {}
        for scope in traverse_scope(ast):
            scope_id = len(scopes)
            context = self._determine_context(scope.expression, ast)
            outer_refs = self._find_outer_references(scope)
            subquery_scope = SubqueryScope(
                scope_id=scope_id,
                expression=scope.expression,
                context=context,
                sources=set(scope.sources.keys()) if hasattr(scope, "sources") else set(),
                outer_references=outer_refs,
                is_correlated=len(outer_refs) > 0,
                depth=self._calculate_depth(scope.expression, ast),
            )

            scopes.append(subquery_scope)
            scope_map[scope_id] = subquery_scope
            if scope_id > 0:  # Not root scope
                parent_id = self._find_parent_scope(scope_id, scopes)
                if parent_id is not None:
                    subquery_scope.parent_scope_id = parent_id
                    if parent_id not in parent_child_map:
                        parent_child_map[parent_id] = []
                    parent_child_map[parent_id].append(scope_id)

        return ScopeChain(scopes, scope_map, parent_child_map)

    def _determine_context(
        self, expression: exp.Expression, root_ast: exp.Expression
    ) -> SubqueryContext:
        """Determine where this subquery is used"""
        for node in root_ast.walk():
            if isinstance(node, exp.From) and expression in node.expressions:
                return SubqueryContext.FROM_CLAUSE
            elif isinstance(node, exp.Where) and expression in node.find_all(exp.Subquery):
                if any(isinstance(p, exp.Exists) for p in node.walk()):
                    return SubqueryContext.EXISTS_CLAUSE
                return SubqueryContext.WHERE_CLAUSE
            elif isinstance(node, exp.Select) and expression in node.expressions:
                return SubqueryContext.SELECT_CLAUSE
            elif isinstance(node, exp.Having) and expression in node.find_all(exp.Subquery):
                return SubqueryContext.HAVING_CLAUSE

        return SubqueryContext.FROM_CLAUSE  # Default

    def _find_outer_references(self, scope) -> Set[Tuple[str, str]]:
        """Find column references to outer scopes (correlation detection)"""
        outer_refs = set()
        if hasattr(scope, "external_columns"):
            for col in scope.external_columns:
                if hasattr(col, "table") and hasattr(col, "name"):
                    table = col.table or ""
                    column = col.name
                    outer_refs.add((table, column))

        return outer_refs

    def _calculate_depth(self, expression: exp.Expression, root_ast: exp.Expression) -> int:
        """Calculate nesting depth of subquery"""
        depth = 0
        for node in root_ast.walk():
            if node == expression:
                parent = node.parent
                while parent:
                    if isinstance(parent, (exp.Subquery, exp.Select)):
                        depth += 1
                    parent = getattr(parent, "parent", None)
                break

        return depth

    def _find_parent_scope(self, scope_id: int, scopes: List[SubqueryScope]) -> Optional[int]:
        """Find parent scope ID for given scope by checking AST containment"""
        if scope_id == 0:
            return None

        current_expr = scopes[scope_id].expression
        for candidate_id in range(scope_id - 1, -1, -1):
            candidate_expr = scopes[candidate_id].expression
            if current_expr in candidate_expr.walk():
                return candidate_id
        return 0

    def _validate_scope_chain(self, scope_chain: ScopeChain) -> List[ValidationError]:
        """Validate the complete scope chain"""
        errors = []

        for scope in scope_chain.scopes:
            errors.extend(self._validate_context(scope))
            errors.extend(self._validate_correlation(scope, scope_chain))
            errors.extend(self._validate_schema_consistency(scope))
            errors.extend(self._validate_reference_resolution(scope, scope_chain))

        return errors

    def _validate_context(self, scope: SubqueryScope) -> List[ValidationError]:
        """Validate subquery usage context"""
        errors = []

        if scope.context == SubqueryContext.SELECT_CLAUSE:
            if self._returns_multiple_columns(scope.expression):
                errors.append(
                    ValidationError(
                        layer="beta",
                        error_type="SUBQUERY_CONTEXT_ERROR",
                        component="SELECT",
                        message="Subquery in SELECT clause must return single column",
                    )
                )

        elif scope.context == SubqueryContext.WHERE_CLAUSE:
            if not self._is_valid_where_subquery(scope.expression):
                errors.append(
                    ValidationError(
                        layer="beta",
                        error_type="SUBQUERY_CONTEXT_ERROR",
                        component="WHERE",
                        message="Invalid subquery usage in WHERE clause",
                    )
                )

        return errors

    def _validate_correlation(
        self, scope: SubqueryScope, scope_chain: ScopeChain
    ) -> List[ValidationError]:
        """Validate correlated subquery references"""
        errors = []

        if scope.is_correlated:
            for table, column in scope.outer_references:
                if not self._is_valid_outer_reference(table, column, scope, scope_chain):
                    errors.append(
                        ValidationError(
                            layer="beta",
                            error_type="SUBQUERY_CORRELATION_ERROR",
                            component="SUBQUERY",
                            message=f"Invalid outer reference: {table}.{column}",
                        )
                    )

        return errors

    def _validate_schema_consistency(self, scope: SubqueryScope) -> List[ValidationError]:
        """Validate subquery schema consistency"""
        errors = []
        for table in scope.sources:
            if not self.schema.has_table(table):
                errors.append(
                    ValidationError(
                        layer="gamma",
                        error_type="SUBQUERY_SCHEMA_ERROR",
                        component="SUBQUERY",
                        message=f"Table '{table}' not found in schema",
                    )
                )

        return errors

    def _validate_reference_resolution(
        self, scope: SubqueryScope, scope_chain: ScopeChain
    ) -> List[ValidationError]:
        """Validate that all column references can be resolved"""
        errors = []
        for table, column in scope.outer_references:
            if not self._can_resolve_reference(table, column, scope, scope_chain):
                errors.append(
                    ValidationError(
                        layer="beta",
                        error_type="SUBQUERY_REFERENCE_ERROR",
                        component="SUBQUERY",
                        message=f"Cannot resolve reference: {table}.{column}",
                    )
                )

        return errors

    def _returns_multiple_columns(self, expression: exp.Expression) -> bool:
        """Check if subquery returns multiple columns"""
        if isinstance(expression, exp.Select):
            return len(expression.expressions) > 1
        return False

    def _is_valid_where_subquery(self, expression: exp.Expression) -> bool:
        """Check if subquery is valid in WHERE clause"""
        return isinstance(expression, exp.Select)

    def _is_valid_outer_reference(
        self, table: str, column: str, scope: SubqueryScope, scope_chain: ScopeChain
    ) -> bool:
        """Check if outer reference is valid"""
        if scope.parent_scope_id is not None:
            parent_scope = scope_chain.scope_map.get(scope.parent_scope_id)
            if parent_scope and table in parent_scope.sources:
                return self.schema.has_column(table, column)
        return False

    def _can_resolve_reference(
        self, table: str, column: str, scope: SubqueryScope, scope_chain: ScopeChain
    ) -> bool:
        """Check if column reference can be resolved in scope chain"""
        if table in scope.sources:
            return self.schema.has_column(table, column)
        current_scope = scope
        while current_scope is not None and current_scope.parent_scope_id is not None:
            parent_scope = scope_chain.scope_map.get(current_scope.parent_scope_id)
            if parent_scope is None:
                break
            if table in parent_scope.sources:
                return self.schema.has_column(table, column)
            current_scope = parent_scope

        return False
