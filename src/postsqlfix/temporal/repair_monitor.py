import re
from copy import deepcopy
from dataclasses import dataclass, field, replace
from enum import Enum
from typing import Dict, List, Optional, Set

from postsqlfix.diagnostics.error_model import (
    NON_ACTIONABLE_TYPES,
    ValidationError,
    ValidationResult,
)
from postsqlfix.temporal.identity import block_label, violation_key


class RepairTransition(Enum):
    """Repair transition type"""

    SYNTAX_FIX = "syntax_fix"  # Syntax fix
    COLUMN_FIX = "column_fix"  # Column name fix
    TABLE_FIX = "table_fix"  # Table name fix
    JOIN_ADD = "join_add"  # Add JOIN
    WHERE_MODIFY = "where_modify"  # Modify WHERE
    AGGREGATE_FIX = "aggregate_fix"  # Aggregate fix
    UNEXPECTED_CHANGE = "unexpected"  # Unexpected change


@dataclass
class SQLSemanticState:
    """SQL semantic state representation

    Key point: Store semantic features instead of SQL strings
    """

    tables: Set[str]
    columns: Set[tuple]  # (table, column)
    joins: Set[tuple]
    where_predicates: Set[str]  # Normalized predicate set
    has_aggregation: bool
    group_by_cols: Set[tuple]
    order_by_cols: Set[str]
    has_limit: bool

    def diff(self, other: "SQLSemanticState") -> "SemanticDiff":
        """Calculate the difference between two states"""
        return SemanticDiff(
            tables_added=other.tables - self.tables,
            tables_removed=self.tables - other.tables,
            columns_added=other.columns - self.columns,
            columns_removed=self.columns - other.columns,
            joins_added=other.joins - self.joins,
            joins_removed=self.joins - other.joins,
            where_added=other.where_predicates - self.where_predicates,
            where_removed=self.where_predicates - other.where_predicates,
        )


@dataclass
class SemanticDiff:
    """Semantic difference"""

    tables_added: Set[str] = field(default_factory=set)
    tables_removed: Set[str] = field(default_factory=set)
    columns_added: Set[tuple] = field(default_factory=set)
    columns_removed: Set[tuple] = field(default_factory=set)
    joins_added: Set[tuple] = field(default_factory=set)
    joins_removed: Set[tuple] = field(default_factory=set)
    where_added: Set[str] = field(default_factory=set)
    where_removed: Set[str] = field(default_factory=set)

    def is_empty(self) -> bool:

        return not any(
            [
                self.tables_added,
                self.tables_removed,
                self.columns_added,
                self.columns_removed,
                self.joins_added,
                self.joins_removed,
                self.where_added,
                self.where_removed,
            ]
        )

    def classify_transition(
        self, current_errors: List[ValidationError], error_targets: Set[str]
    ) -> RepairTransition:
        """Classify transition type based on error context and targets"""
        if self.columns_removed:
            for table, col in self.columns_removed:
                col_ref = f"{table}.{col}"
                if col_ref in error_targets or col in error_targets:
                    return RepairTransition.COLUMN_FIX
        if self.columns_added:
            has_replace_action = any(e.fix_action == "REPLACE" for e in current_errors)
            if has_replace_action:
                return RepairTransition.COLUMN_FIX
        if self.where_removed:
            for predicate in self.where_removed:
                if any(target in predicate for target in error_targets):
                    return RepairTransition.WHERE_MODIFY
            return RepairTransition.UNEXPECTED_CHANGE
        if self.joins_added:
            return RepairTransition.JOIN_ADD

        return RepairTransition.SYNTAX_FIX


@dataclass
class RepairStep:
    """Single repair step record"""

    iteration: int
    sql: str
    state: SQLSemanticState
    errors: List[str]
    error_objects: List[ValidationError] = field(default_factory=list)
    diff_from_previous: Optional[SemanticDiff] = None
    transition_type: Optional[RepairTransition] = None


class TemporalRepairMonitor:
    """Temporal repair monitor

    Track the entire repair dialogue and verify temporal properties
    """

    def __init__(
        self, initial_sql: str, initial_errors: List[ValidationError], dialect: str = "mysql"
    ):
        from postsqlfix.core.sql_parser import SQLParser

        self._parser = SQLParser(dialect)
        self.steps: List[RepairStep] = []
        self.initial_sql = initial_sql
        self.initial_state = self._extract_state(initial_sql, self._parser)
        self.initial_errors = self._snapshot(initial_errors)
        self._committed_tip = None
        self._committed_path = []
        self._retired_floor = frozenset()
        self._locked_floor = frozenset()
        self.resolved = {}  # canonical key -> first diagnostic for display
        self._lift_bindings = {}
        self.protected_features: Set[str] = set()
        self.error_targets = self._extract_error_targets(self.initial_errors)
        self._last_invariant_counted = 0
        self.regression_intercept_count: int = 0  # times check_safety detected F_i ∩ V_{i+1} ≠ ∅
        self.invariant_violation_count: int = (
            0  # times check_invariant detected unexpected mutations
        )
        self.liveness_termination_count: int = 0  # times loop/stuck detection fired

    def _extract_error_targets(self, errors: List[ValidationError]) -> Set[str]:
        """Extract target components from all errors"""
        targets = set()

        if not isinstance(errors, list):
            errors = self._normalize_errors(errors)

        for error in errors:
            reference = (error.context or {}).get("reference")
            if self._parser.dialect == "mysql" and isinstance(reference, str) and reference:
                # TABLE_NOT_IN_FROM may name only the missing role in target.
                # The grant covers the diagnosed column, not all uses of it.
                targets.add(reference)
                continue
            if hasattr(error, "target") and error.target:
                targets.add(error.target)
            if hasattr(error, "error_type"):
                if error.error_type == "COLUMN_NOT_FOUND":
                    match = re.search(r"Column '(\w+)' .* table '(\w+)'", error.message)
                    if match:
                        col, table = match.groups()
                        targets.add(f"{table}.{col}")

                elif error.error_type == "TABLE_NOT_FOUND":
                    match = re.search(r"Table '(\w+)'", error.message)
                    if match:
                        targets.add(match.group(1))

        return targets

    @property
    def fixed_errors(self):
        return set(self.resolved.values())

    def candidate_lift_bindings(self, matches, errors=()):
        """Stage witnessed correspondences without changing accepted history."""
        aliases = self._lift_bindings.copy()
        if matches:
            prior = self.steps[-1].error_objects if self.steps else self.initial_errors
            sources = {violation_key(e) for e in prior if e.error_type not in NON_ACTIONABLE_TYPES}
            destinations = {
                violation_key(e) for e in errors if e.error_type not in NON_ACTIONABLE_TYPES
            }
        for old, new in matches:
            source, dest = violation_key(old), violation_key(new)
            if source not in sources or dest not in destinations:
                return None
            key = self._lift_bindings.get(source, source)
            if aliases.setdefault(source, key) != key:
                return None
            if dest in self.resolved or aliases.setdefault(dest, key) != key:
                return None
        if matches and any(aliases.get(k, k) != self._lift_bindings.get(k, k) for k in sources):
            return None
        if self.resolved.keys() & self._history_keys(errors, aliases).keys():
            self.regression_intercept_count += 1
            return None
        return aliases

    def carried_bindings(self, errors):
        return [e for e in errors if violation_key(e) in self._lift_bindings]

    def ledger_stamp(self):
        """Exact committed cursor, including dormant locks and raw (not projected) identities."""
        tip = self.steps[-1]
        raw = frozenset(
            (violation_key(e), e.layer)
            for e in tip.error_objects
            if e.error_type not in NON_ACTIONABLE_TYPES
        )
        return (
            self.initial_sql,
            len(self.steps),
            tip.sql,
            raw,
            frozenset(self._lift_bindings.items()),
            frozenset(self.resolved),
            self._tip_intact(),
        )

    def _tip_intact(self):
        if not self.steps:
            return self._committed_tip is None and not self._committed_path
        if self._parser.dialect == "mysql":
            if len(self.steps) != len(self._committed_path):
                return False
            for saved, live in zip(self._committed_path, self.steps):
                if saved != (live.iteration, live.sql, live.error_objects):
                    return False
        step = self.steps[-1]
        return (
            self._committed_tip == (len(self.steps), step.sql, step.error_objects)
            and self._retired_floor <= self.resolved.keys()
            and self._locked_floor <= self._lift_bindings.items()
        )

    def _history_keys(self, errors, aliases=None):
        if aliases is None:
            aliases = self._lift_bindings
        result = {}
        for error in errors:
            if error.error_type in NON_ACTIONABLE_TYPES:
                continue
            key = violation_key(error)
            result[aliases.get(key, key)] = error.message
        return result

    def current_diagnostics(self, errors):
        """A carried identity can survive a move, its old edit location cannot."""
        current = self.steps[-1].error_objects if self.steps else self.initial_errors
        return (
            self._tip_intact()
            and self._history_keys(errors, {}).keys() == self._history_keys(current, {}).keys()
        )

    def _progress_rejection(self, accepted, proposed, aliases, old, new):
        if len(new) >= len(old):
            return "Candidate does not strictly decrease the violation count"
        return None

    def _progress_rank(self, errors):
        return len(self._history_keys(errors))

    def assess(self, previous, proposed, aliases, *, execution_failure=False):
        """Check against the last accepted state. Only accept_transition commits."""
        return self._ledger_gate(previous, proposed, aliases, execution_failure)

    def _ledger_gate(self, previous, proposed, aliases, execution_failure=False):
        old = set(self._history_keys(previous))
        new = set(self._history_keys(proposed, aliases))
        accepted = self.steps[-1].error_objects
        if not self.current_diagnostics(previous):
            reason = "Proposal uses stale diagnostics"
        elif any(aliases.get(raw) != key for raw, key in self._lift_bindings.items()):
            reason = "Lift would discard a locked binding"
        elif any(
            aliases.get(k, k) != self._lift_bindings.get(k, k)
            for k in (
                violation_key(e) for e in accepted if e.error_type not in NON_ACTIONABLE_TYPES
            )
        ):
            reason = "Lift would change the identity of an active violation"
        elif self._parser.dialect == "mysql" and not self._supported_locks(
            aliases, accepted, proposed, old, new
        ):
            reason = "Lift contains a lock outside the current transition"
        elif self.resolved.keys() & new:
            self.regression_intercept_count += 1
            reason = "Candidate reintroduces a previously resolved violation"
        elif old:
            reason = self._progress_rejection(accepted, proposed, aliases, old, new)
        elif not old and (
            self._parser.dialect == "mysql" or len(self.steps) != 1 or not execution_failure
        ):
            reason = "Clean state is terminal"
        elif not old and new:
            reason = "Execution-driven repair introduced a static violation"
        else:
            reason = None
        return old, new, reason

    def _supported_locks(self, aliases, accepted, proposed, old, new):
        # The old map was already checked above. A fresh lock must be an
        # endpoint of this move and its canonical identity must survive it.
        if len(aliases) == len(self._lift_bindings):
            return True
        endpoints = (
            self._history_keys(accepted, {}).keys() | self._history_keys(proposed, {}).keys()
        )
        return all(
            raw in endpoints and raw not in self.resolved and key in old and key in new
            for raw, key in aliases.items()
            if raw not in self._lift_bindings
        )

    def accept_transition(self, aliases, transition, sql, errors):
        if self._parser.dialect == "mysql":
            # Guard the write itself. A staged map can become stale before execution returns.
            current = self.steps[-1].error_objects
            _, _, reason = self._ledger_gate(current, errors, aliases)
            if reason:
                raise ValueError(reason)
        self.record_step(len(self.steps), sql, errors, aliases=aliases, lift=transition)

    def record_step(
        self, iteration: int, sql: str, errors, *, aliases=None, lift=None
    ) -> RepairStep:

        if self.steps and not self._tip_intact():
            raise ValueError("Cannot advance a modified committed state")
        if aliases is not None and not self._locked_floor <= aliases.items():
            raise ValueError("Cannot discard a committed identity lock")
        error_list = self._snapshot(errors)
        current_state = (
            self.initial_state
            if sql == self.initial_sql
            else self._extract_state(sql, self._parser)
        )
        if self.steps:
            previous_state = self.steps[-1].state
            diff = previous_state.diff(current_state)
        else:
            diff = self.initial_state.diff(current_state)
        prior_sql = self.steps[-1].sql if self.steps else self.initial_sql
        if lift == (prior_sql, sql):
            # The scoped comparison already matched these fields inside the consumed CTE.
            diff.where_removed.clear()
            diff.where_added.clear()
            diff.joins_removed.clear()
            diff.joins_added.clear()
        previous = self.steps[-1].error_objects if self.steps else self.initial_errors
        targets = (
            self._extract_error_targets(previous)
            if self._parser.dialect == "mysql"
            else self.error_targets
        )
        transition = diff.classify_transition(error_list, targets)

        current_error_msgs = {e.message if hasattr(e, "message") else str(e) for e in error_list}

        step = RepairStep(
            iteration=iteration,
            sql=sql,
            state=current_state,
            errors=list(current_error_msgs),
            error_objects=error_list,
            diff_from_previous=diff,
            transition_type=transition,
        )
        old = self._history_keys(previous)
        new = self._history_keys(error_list, aliases)
        initial = self._history_keys(self.initial_errors, {})
        # Same identity does not imply same writable locations. Preserve an
        # independent copy before exposing the step to callers or callbacks.
        committed_tip = (len(self.steps) + 1, sql, deepcopy(error_list))
        # Commit only after both snapshots are computed, using H ∪ (V \\ W).
        if aliases is not None:
            self._lift_bindings = aliases.copy()
        for key in old.keys() - new.keys():
            self.resolved.setdefault(key, initial.get(key, old[key]))
        self.steps.append(step)
        self._committed_tip = committed_tip
        if self._parser.dialect == "mysql":
            # Keep the original snapshot when the tip moves. A later commit
            # cannot certify edits to the SQL or diagnoses of its ancestors.
            self._committed_path.append((iteration, sql, committed_tip[2]))
        self._retired_floor = frozenset(self.resolved)
        self._locked_floor = frozenset(self._lift_bindings.items())
        return step

    def check_liveness(self) -> Dict:

        if len(self.steps) < 3:
            return {"converging": True, "stuck": False, "looping": False}
        recent_sqls = [step.sql for step in self.steps[-5:]]
        if len(recent_sqls) != len(set(recent_sqls)):
            return {
                "converging": False,
                "stuck": False,
                "looping": True,
                "message": "Loop detected, same SQL reappearing",
            }

        recent_errors = [self._progress_rank(step.error_objects) for step in self.steps[-3:]]
        if None in recent_errors or recent_errors[-1] >= recent_errors[0]:
            return {
                "converging": False,
                "stuck": True,
                "looping": False,
                "message": "Progress measure not decreasing, may be stuck",
            }

        return {"converging": True, "stuck": False, "looping": False}

    def check_safety(self) -> List[Dict]:
        """Check safety: Are previously fixed errors being reintroduced?"""
        violations = []

        if len(self.steps) < 2:
            return violations

        current_step = self.steps[-1]
        current_errors = self._history_keys(current_step.error_objects)
        reintroduced = self.resolved.keys() & current_errors.keys()
        if reintroduced:
            self.regression_intercept_count += 1
            violations.append(
                {
                    "type": "SAFETY_VIOLATION",
                    "message": f"Reintroduced previously fixed errors: {reintroduced}",
                    "severity": "HIGH",
                }
            )

        return violations

    def _mysql_predicate_grants(self, sql, removed, authorized):
        """Match a CQS predicate to its original column nodes, on either side.

        CQS display values lose literal quoting. If two leaves share a label,
        require support for both before suppressing an instrumentation warning.
        """
        from sqlglot import exp
        from sqlglot.errors import SqlglotError

        from postsqlfix.core.sql_parser import parse_mysql_query

        try:
            tree = parse_mysql_query(self._parser._strip_ansi_codes(sql))
            where = tree.args.get("where")
            if not where:
                return set()
            allowed, unrelated = set(), set()
            todo = [where.this]
            while todo:
                node = todo.pop().unnest()
                if isinstance(node, (exp.And, exp.Or)):
                    todo.extend((node.left, node.right))
                    continue
                labels = (
                    self._extract_where_predicates(self._parser._condition_leaf(node)) & removed
                )
                if not labels:
                    continue
                # A nested query owns its own references.
                columns = node.walk(prune=lambda n: isinstance(n, (exp.Query, exp.Subquery)))
                supported = any(
                    isinstance(c, exp.Column) and authorized(c.table, c.name) for c in columns
                )
                (allowed if supported else unrelated).update(labels)
            return allowed - unrelated
        except (SqlglotError, RecursionError, ValueError):
            return set()

    def check_invariant(self) -> List[Dict]:
        """
        Check invariants: Are key semantic features being unexpectedly modified?
        """
        violations = []

        if not self.steps:
            return violations

        current_step = self.steps[-1]
        diff = current_step.diff_from_previous

        if not diff:
            return violations

        previous = self.steps[-2] if len(self.steps) > 1 else None
        mysql = self._parser.dialect == "mysql"
        targets = (
            self._extract_error_targets(previous.error_objects)
            if mysql and previous
            else self.error_targets
        )

        def authorized(table, col):
            if mysql:
                from postsqlfix.core.mysql_reference import reference_key

                ref = reference_key((table, col) if table else (col,))
                return ref in targets or f"{table}.*" in targets
            return any(key in targets for key in (f"{table}.{col}", col, f"{table}.*"))

        if diff.columns_removed:
            for table, col in diff.columns_removed:
                if not authorized(table, col):
                    violations.append(
                        {
                            "type": "INVARIANT_VIOLATION",
                            "component": "SELECT",
                            "message": f"Column unexpectedly removed: {table}.{col}",
                            "detail": "This column is not in the error repair targets",
                            "severity": "MEDIUM",
                        }
                    )

        if diff.where_removed:
            grants = (
                self._mysql_predicate_grants(
                    previous.sql if previous else self.initial_sql, diff.where_removed, authorized
                )
                if mysql and current_step.state.where_predicates
                else set()
            )
            for predicate in diff.where_removed:
                if mysql:
                    is_affecting_error_target = predicate in grants
                else:
                    is_affecting_error_target = any(target in predicate for target in targets)

                if not is_affecting_error_target:
                    violations.append(
                        {
                            "type": "INVARIANT_VIOLATION",
                            "component": "WHERE",
                            "message": f"WHERE condition unexpectedly removed: {predicate}",
                            "detail": "This condition is not in the error repair targets",
                            "severity": "MEDIUM",
                        }
                    )

        if violations and self._last_invariant_counted != len(self.steps):
            significant = [v for v in violations if v.get("severity") in ("HIGH", "MEDIUM")]
            self.invariant_violation_count += len(significant)
            self._last_invariant_counted = len(self.steps)

        return violations

    def get_statistics(self) -> Dict:
        """Return aggregate instrumentation counters for repair monitoring."""
        return {
            "regression_intercepts": self.regression_intercept_count,
            "invariant_violations": self.invariant_violation_count,
            "liveness_terminations": self.liveness_termination_count,
            "total_steps": len(self.steps),
        }

    def get_strategic_prompt(self) -> str:
        """Generate strategic prompt

        Based on historical trajectory, guide LLM to avoid traps
        """
        if not self.resolved:
            return ""
        messages = [block_label(key) + msg for key, msg in self.resolved.items()]
        return "Previously resolved diagnostics:\n" + "\n".join(sorted(messages))

    @classmethod
    def _snapshot(cls, errors):
        # Carried-binding checks consult candidates again on the next step.
        # A later change to the proposer's menu must not alter that grant.
        return [
            replace(
                e, context=deepcopy(e.context or {}), candidates=deepcopy(list(e.candidates or ()))
            )
            for e in cls._normalize_errors(errors)
        ]

    @staticmethod
    def _extract_state(sql: str, parser=None) -> SQLSemanticState:
        """从SQL提取语义状态"""
        from postsqlfix.core.sql_parser import SQLParser

        if parser is None:
            parser = SQLParser()
        cqs, error = parser.parse(sql)

        if error or not cqs:
            return SQLSemanticState(
                tables=set(),
                columns=set(),
                joins=set(),
                where_predicates=set(),
                has_aggregation=False,
                group_by_cols=set(),
                order_by_cols=set(),
                has_limit=False,
            )
        where_preds = TemporalRepairMonitor._extract_where_predicates(cqs.filters)

        return SQLSemanticState(
            tables=cqs.tables,
            columns=cqs.columns,
            joins=cqs.joins,
            where_predicates=where_preds,
            has_aggregation=bool(cqs.group_by),
            group_by_cols=cqs.group_by,
            order_by_cols={col for _, col, _ in cqs.order_by},
            has_limit=cqs.limit is not None,
        )

    @staticmethod
    def _extract_where_predicates(filters: dict) -> Set[str]:

        predicates = set()

        pending = [filters]
        while pending:
            obj = pending.pop()
            if isinstance(obj, dict):
                for cond in obj.get("conditions", []):
                    if isinstance(cond, dict):
                        predicates.add(
                            f"{cond.get('table', '')}.{cond.get('column', '')} "
                            f"{cond.get('operator', '')} {cond.get('value', '')}".strip()
                        )
                pending.extend(obj.values())
            elif isinstance(obj, list):
                pending.extend(obj)
        return predicates

    @staticmethod
    def _normalize_errors(errors) -> List[ValidationError]:

        if isinstance(errors, ValidationResult):
            return errors.errors
        if isinstance(errors, list):
            if errors and isinstance(errors[0], ValidationError):
                return errors
            elif errors and isinstance(errors[0], dict):
                return [
                    ValidationError(
                        layer=e.get("layer", "unknown"),
                        error_type=e.get("error_type", e.get("type", "UNKNOWN")),
                        component=e.get("component", ""),
                        message=e.get("message", ""),
                        target=e.get("target"),
                        context=e.get("context") or {},
                    )
                    for e in errors
                ]
        return []
