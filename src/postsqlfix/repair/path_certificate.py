"""Independent publication checks using the monitor's canonical keys.

Local edit authorization remains a prerequisite of every committed step.
"""

from copy import deepcopy
from dataclasses import dataclass
from typing import Optional

from postsqlfix.temporal.repair_monitor import TemporalRepairMonitor

CERTIFIED_DIALECTS = frozenset({"mysql", "postgres", "sqlite"})


def inspect_trail(active, successors, ranks=None):
    """Return the terminal retired set, or None on a gap or invalid descent."""
    retired = set()
    previous = len(active) if ranks is None else next(ranks)
    for proposed in successors:
        rank = len(proposed) if ranks is None else next(ranks)
        if rank is None or previous is None or rank >= previous or not retired.isdisjoint(proposed):
            return None
        retired.update(active - proposed)
        active, previous = proposed, rank
    return None if active else retired


def audited(per_state, limit, commits, events):
    """A rejection spends a slot. Only a commit starts a fresh state."""
    if commits < 1 or (limit is not None and len(events) > limit):
        return False
    state = used = 0
    for event in events:
        used += 1
        if (
            used > per_state
            or not isinstance(event, dict)
            or type(event.get("state")) is not int
            or event["state"] != state
            or type(event.get("attempt")) is not int
            or event["attempt"] != used
            or type(event.get("accepted")) is not bool
        ):
            return False
        if event["accepted"]:
            state += 1
            used = 0
    return state == commits and used == 0


def _config(config):
    return vars(config) if config is not None else None


@dataclass(frozen=True, eq=False)
class PathContext:
    """Value snapshots survive in-place mutations of a shared catalog.

    Snapshot once at entry. The executor and live catalog are retained by
    reference so that a stale result can also be caught after execution.
    """

    schema: object
    catalog: object
    input_schema: object
    input_catalog: object
    config: object
    rules: object
    explicit_config: object
    executor: object
    connection: object
    limits: Optional[tuple]

    @classmethod
    def capture(cls, validator, loop, context=None):
        config = getattr(validator, "dialect_config", None)
        limits = (
            None
            if context is None
            else (
                context.db_id,
                context.query,
                context.max_iterations,
                loop.max_candidates_per_state,
                loop.k_max,
            )
        )
        # A validator may bind the dialect on a copy. Keep both origins
        # instead of equating the caller's schema with the validator's view.
        source = context.schema if context is not None else validator.schema
        catalog = deepcopy(validator.schema)
        return cls(
            validator.schema,
            catalog,
            source,
            catalog if source is validator.schema else deepcopy(source),
            config,
            deepcopy(_config(config)),
            loop.dialect_config,
            loop.sql_executor,
            getattr(loop.sql_executor, "conn", None),
            limits,
        )

    def current(self, loop, validator=None):
        return (
            loop.sql_executor is self.executor
            and getattr(loop.sql_executor, "conn", None) is self.connection
            and self.schema == self.catalog
            and self.input_schema == self.input_catalog
            and _config(self.config) == self.rules
            and loop.dialect_config is self.explicit_config
            and (self.explicit_config is None or _config(self.explicit_config) == self.rules)
            and (
                validator is None
                or (
                    validator.schema is self.schema
                    and _config(getattr(validator, "dialect_config", None)) == self.rules
                )
            )
        )

    def accounted(self, loop):
        # Standalone transition verification (including Recovery) has an
        # external meter. A repair() session can never switch to this mode.
        if self.limits is None:
            return True
        context = loop._finished_context
        db, question, depth, k, cap = self.limits
        audit = getattr(loop, "audit", None)
        if not isinstance(audit, dict):
            return False
        events = audit.get("events")
        steps = loop.monitor.steps
        commits = len(steps) - 1
        return (
            context is not None
            and context.db_id == db
            and context.query == question
            and context.schema is self.input_schema
            and context.original_sql == steps[0].sql
            and context.current_sql == steps[-1].sql
            and context.repair_attempts == [s.sql for s in steps[1:]]
            and context.iteration == commits <= depth == context.max_iterations
            and k == loop.max_candidates_per_state == audit.get("per_state")
            and cap == loop.k_max == audit.get("k_max")
            and isinstance(events, list)
            and audited(k, cap, commits, events)
            and tuple((e["state"], e["attempt"], e["accepted"]) for e in events) == loop._charges
            and audit.get("attempts") == len(events)
            and audit.get("accepted") == commits
            and audit.get("rejected") == len(events) - commits
            and audit.get("state_attempts") == 0
        )


def certified_path(loop):
    """Recompute the path projection independently of the retirement cache."""
    monitor = loop.monitor
    origin = loop._path_context
    if (
        origin is None
        or not origin.current(loop)
        or len(monitor.steps) < 2
        or not monitor._tip_intact()
        or not origin.accounted(loop)
    ):
        return False
    first, *rest = monitor.steps
    if first.sql != monitor.initial_sql:
        return False
    active = monitor._history_keys(first.error_objects).keys()
    successors = (monitor._history_keys(s.error_objects).keys() for s in rest)
    # The default replay uses cardinalities directly. Preserve the separate
    # rank for opt-in experiments without weakening the default comparison.
    ranks = None
    if type(monitor)._progress_rank is not TemporalRepairMonitor._progress_rank:
        ranks = (monitor._progress_rank(s.error_objects) for s in monitor.steps)
    retired = inspect_trail(active, successors, ranks)
    return retired is not None and retired == monitor.resolved.keys()
