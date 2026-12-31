"""Opt-in MySQL sibling search on a frozen failed run; no model or gold access.

The original session is immutable. Reconstruct checkpoints by replaying
each accepted edge with current diagnostics, never by importing history
or tickets from the archive. Only a complete alternative is publishable.
"""

from collections import Counter
from copy import copy, deepcopy
from dataclasses import dataclass
from hashlib import sha256

from sqlglot.errors import SqlglotError

from postsqlfix.analysis.mysql_lookup import lookup_plans, render_plan
from postsqlfix.core.sql_parser import SQLParser, parse_mysql_query
from postsqlfix.diagnostics.error_model import NON_ACTIONABLE_TYPES
from postsqlfix.repair.feedback import EMPTY, infrastructure, observe
from postsqlfix.repair.fk_choices import fk_choices
from postsqlfix.repair.mysql_hints import retry_bindings
from postsqlfix.repair.repair_context import RepairContext
from postsqlfix.repair.repair_orchestrator import RepairOrchestrator
from postsqlfix.repair.splice import image
from postsqlfix.validation.validator import HierarchicalValidator


def state_key(sql):
    # Match the monitor: backticks can be a dialect repair in their own right.
    return RepairOrchestrator._sql_state_key(sql, "mysql")


def _edit_key(sql):
    # Historical structural label for audit/replay only. It can erase quotes.
    try:
        return frozenset(image(parse_mysql_query(sql)).items())
    except (SqlglotError, TypeError, ValueError, KeyError, RecursionError):
        return sql


@dataclass
class Bills:
    per_state: int
    hard: int
    extra: int
    used: Counter
    spent: int
    trials: int = 0

    def room(self, key):
        return (
            self.spent < self.hard and self.trials < self.extra and self.used[key] < self.per_state
        )

    def debit(self, key):
        if not self.room(key):
            return False
        self.used[key] += 1
        self.spent += 1
        self.trials += 1
        return True


def fork(parent):
    child = copy(parent)
    # Steps contain mutable diagnostics, including edit spans and role menus.
    # Copy the ledger, not the executor, schema or the search's shared Bills.
    m = child.monitor = deepcopy(parent.monitor)
    if hasattr(parent, "audit"):
        child.audit = deepcopy(parent.audit)
    if getattr(parent, "_recovery_inputs", None) is not None:
        child._recovery_inputs = parent._recovery_inputs.copy()
    child._mysql_function_grant = None
    child._accepted_states = parent._accepted_states.copy()
    child._rejections = {}
    child._rejection_source = None
    child.last_verified_execution = child._verified_origin = None
    child._verified_state = None
    child._finished_context = child._finished_state = None
    if parent._evidence_origin:
        child._evidence_origin = (m, *parent._evidence_origin[1:])
    return child


class Recovery:
    """One search per original run. All paths share spent and per-SQL counters."""

    def __init__(
        self,
        schema,
        executor,
        *,
        dialect_config=None,
        per_state=5,
        max_extra=5,
        k_max=None,
        max_iterations=None,
    ):
        for n in (per_state, max_extra, k_max, max_iterations):
            if n is not None and (type(n) is not int or n < 0):
                raise ValueError("invalid recovery budget")
        if not per_state or max_extra is None:
            raise ValueError("missing recovery limits")
        self.schema, self.executor, self.config = schema, executor, dialect_config
        self.per_state, self.extra, self.cap, self.depth = (
            per_state,
            max_extra,
            k_max,
            max_iterations,
        )
        self.parser = SQLParser("mysql")
        self.validator = HierarchicalValidator(schema, "mysql", dialect_config=dialect_config)
        self._started = False
        self.trace = []
        self.seen = set()
        self._committed = {}

    @staticmethod
    def _edge(parent, sql, kind):
        # A parent instance denotes one immutable DFS checkpoint. Retaining
        # the object prevents id reuse after a sibling frame is popped.
        return parent, sql, kind

    def _options(self, parent):
        step = parent.monitor.steps[-1]
        sql = step.sql
        errors = [e for e in step.error_objects if e.error_type not in NON_ACTIONABLE_TYPES]
        if not errors or any(
            "recursive_slot" in e.context
            or e.error_type
            in {
                "SET_ARITY_MISMATCH",
                "CTE_COLUMN_ALIAS_MISMATCH",
                "DUPLICATE_ALIAS",
                "TABLE_NOT_FOUND",
            }
            for e in errors
        ):
            return
        ctx = RepairContext(
            self.question,
            self.base,
            self.db,
            self.schema,
            current_sql=sql,
            validation_errors=errors,
        )
        local = parent._try_direct_dialect_fix(ctx)
        if local:
            yield "dialect", local
        plans = lookup_plans(errors)
        if not plans:
            for fk in fk_choices(sql, errors, self.schema):
                yield "fk", fk.sql
            plans = retry_bindings(sql, errors, self.schema)
        for p in plans:
            try:
                yield type(p).__name__, render_plan(sql, p)
            except (SqlglotError, ValueError, KeyError, IndexError, StopIteration, RecursionError):
                continue

    def _try(self, parent, sql, kind):
        step = parent.monitor.steps[-1]
        child = fork(parent)
        errors = step.error_objects
        structure = kind == "dialect" or (
            kind != "auto"
            and (
                self.mismatch
                or bool(child._detect_missing_joins(step.sql, self.parser, self.schema))
                or any(
                    e.error_type
                    in {
                        "COLUMN_NOT_FOUND_NEEDS_JOIN",
                        "MISSING_JOIN_PATH",
                        "TABLE_NOT_IN_FROM",
                        "NESTED_AGGREGATE_FUNCTION",
                    }
                    or e.fix_action in {"ADD_JOIN", "ADD", "REPLACE", "MANUAL_FIX"}
                    for e in errors
                )
            )
        )
        ok, details = child._verify_repair_candidate(
            step.sql, sql, errors, self.parser, self.validator, structure
        )
        return (child if ok else None), details

    def _restore(self, audit, loop):
        parents = []
        used = Counter()
        step_attempt = 0
        for e in audit["events"]:
            if (
                not isinstance(e, dict)
                or type(e.get("accepted")) is not bool
                or type(e.get("state")) is not int
                or type(e.get("attempt")) is not int
                or not isinstance(e.get("kind"), str)
            ):
                return None
            step = loop.monitor.steps[-1]
            src = step.sql
            key = state_key(src)
            used[key] += 1
            step_attempt += 1
            sql = e.get("sql")
            # Old abstentions have no candidate or source digest. They
            # still spend a trial, and never supply a negative cache entry.
            if (
                e["state"] != len(parents)
                or e["attempt"] != step_attempt
                or used[key] > self.per_state
                or (sql is not None and not isinstance(sql, str))
                or ((sql or "source" in e) and e.get("source") != sha256(src.encode()).hexdigest())
            ):
                return None
            if not e["accepted"]:
                continue
            if not sql:
                return None
            # An archived failed prefix must never contain a clean terminal.
            child, _ = self._try(loop, sql, e["kind"])
            if not child or not child.monitor._history_keys(child.monitor.steps[-1].error_objects):
                return None
            self._committed[loop] = sql
            parents.append(loop)
            loop = child
            step_attempt = 0
        if (
            audit["accepted"] != len(parents)
            or audit["state_attempts"] != step_attempt
            or audit.get("partial_sql") != loop.monitor.steps[-1].sql
        ):
            return None
        return parents, used

    def run(self, row):
        if self._started:
            raise RuntimeError("Recovery cannot reset a spent search")
        self._started = True
        a = row.get("repair_audit") or {}
        if (
            not isinstance(a, dict)
            or not isinstance(a.get("events"), list)
            or any(
                type(a.get(k)) is not int or a[k] < 0
                for k in ("accepted", "attempts", "per_state", "initial_keys", "state_attempts")
            )
            or (a.get("k_max") is not None and (type(a["k_max"]) is not int or a["k_max"] < 0))
            or (
                "rejected" in a
                and (
                    type(a["rejected"]) is not int
                    or a["rejected"] < 0
                    or a["accepted"] + a["rejected"] != a["attempts"]
                )
            )
        ):
            return dict(status="ineligible")
        if (
            not self.executor
            or not self.extra
            or a.get("published") is not False
            or row.get("postsqlfix") != row["base"]
            or row.get("base_error") in (None, EMPTY)
            or row.get("postsqlfix_error") in (None, EMPTY)
            or not a.get("accepted")
            or a.get("stop") in ("unavailable", "skipped", "success")
            or a.get("per_state") != self.per_state
            or a.get("attempts") != len(a["events"])
        ):
            return dict(status="ineligible")
        self.base, self.question, self.db = row["base"], row["question"], row["db"]
        loop = RepairOrchestrator(
            self.executor,
            "mysql",
            llm_client=object(),
            dialect_config=self.config,
            max_candidates_per_state=self.per_state,
        )
        errors = loop._validate_sql(self.base, self.parser, self.validator)["errors"]
        loop.monitor = loop.monitor_type(self.base, errors, "mysql")
        loop.monitor.record_step(0, self.base, errors)
        loop._evidence_origin = (loop.monitor, self.question, self.db, self.base)
        loop._accepted_states = {loop._sql_state_key(self.base, "mysql")}
        n = len(loop.monitor._history_keys(errors))
        depth = min(n, self.depth if self.depth is not None else n)
        if n == a["initial_keys"] and a["accepted"] > depth:
            return dict(status="prefix_changed")
        hard = depth * self.per_state
        for bound in (self.cap, a.get("k_max")):
            if bound is not None:
                hard = min(hard, bound)
        if n != a["initial_keys"] or a["attempts"] >= hard:
            return dict(status="no_room" if n == a["initial_keys"] else "analysis_changed")
        _, err = observe(self.executor, self.base)
        if err != row["base_error"] or infrastructure(err):
            return dict(status="base_changed")
        ctx = RepairContext(
            self.question, self.base, self.db, self.schema, validation_errors=errors
        )
        self.mismatch = loop._detect_schema_mismatch(ctx, self.parser)
        restored = self._restore(a, loop)
        if restored is None:
            return dict(status="prefix_changed")
        parents, used = restored
        bills = Bills(self.per_state, hard, self.extra, used, a["attempts"])
        stack = [(parent, i, iter(self._options(parent))) for i, parent in enumerate(parents)]
        result = dict(status="exhausted", trace=self.trace, hard=hard, prior=bills.spent)
        while stack and bills.spent < hard and bills.trials < self.extra:
            parent, branch, choices = stack[-1]
            step = parent.monitor.steps[-1]
            source = state_key(step.sql)
            if len(parent.monitor.steps) > depth or not bills.room(source):
                stack.pop()
                continue
            item = next(choices, None)
            if item is None:
                stack.pop()
                continue
            kind, sql = item
            edge = self._edge(parent, sql, kind)
            if self._committed.get(parent) == sql or edge in self.seen or source == state_key(sql):
                continue
            self.seen.add(edge)
            if not bills.debit(source):
                break
            child, details = self._try(parent, sql, kind)
            event = dict(
                branch=branch,
                depth=len(parent.monitor.steps) - 1,
                attempt=used[source],
                source=sha256(step.sql.encode()).hexdigest(),
                sql=sql,
                kind=kind,
                accepted=child is not None,
                reason=details["reason"][:180],
            )
            self.trace.append(event)
            if child is None:
                if infrastructure(details.get("execution_error")):
                    result["status"] = "unavailable"
                    break
                continue
            m = child.monitor
            event["active"] = len(m._history_keys(m.steps[-1].error_objects))
            event["retired"] = len(m.resolved)
            if event["active"]:
                stack.append((child, branch, iter(self._options(child))))
                continue
            from postsqlfix.api.validator_api import verified_output

            output, status = verified_output(self.base, err, sql, child, self.executor)
            if output == sql and status in (None, EMPTY):
                result.update(
                    status="empty" if status else "rows",
                    sql=output,
                    path=[s.sql for s in m.steps],
                    branch=branch,
                )
            else:
                result["status"] = "unverified"
            break
        result.update(
            spent=bills.spent, trials=bills.trials, max_used=max(used.values(), default=0)
        )
        return result
