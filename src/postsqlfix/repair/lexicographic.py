"""Opt-in MySQL experiment. Never combine count and lex descent with OR."""

from postsqlfix.diagnostics.error_model import NON_ACTIONABLE_TYPES
from postsqlfix.repair.repair_orchestrator import RepairOrchestrator
from postsqlfix.temporal.identity import violation_key
from postsqlfix.temporal.repair_monitor import TemporalRepairMonitor

LAYERS = ("alpha", "beta", "gamma")


def keyed_layers(errors, aliases):
    levels = {}
    for error in errors:
        if error.error_type in NON_ACTIONABLE_TYPES:
            continue
        raw = violation_key(error)
        key = aliases.get(raw, raw)
        if error.layer not in LAYERS or levels.setdefault(key, error.layer) != error.layer:
            return None
    return levels


def rank(levels):
    return tuple(sum(level == layer for level in levels.values()) for layer in LAYERS)


class LexMonitor(TemporalRepairMonitor):
    def _progress_rank(self, errors):
        levels = keyed_layers(errors, self._lift_bindings)
        return None if levels is None else rank(levels)

    def _progress_rejection(self, accepted, proposed, aliases, old, new):
        before = keyed_layers(accepted, self._lift_bindings)
        after = keyed_layers(proposed, aliases)
        if before is None or after is None or before.keys() != old or after.keys() != new:
            return "Cannot certify layers for all active violation identities"
        if any(before[k] != after[k] for k in old & new):
            return "Cannot move a surviving violation to another layer"
        if rank(after) >= rank(before):
            return (
                f"Candidate does not strictly decrease (alpha,beta,gamma): "
                f"{rank(before)} -> {rank(after)}"
            )
        return None


class LexRepairOrchestrator(RepairOrchestrator):
    """Use an explicit max_iterations, independent of the original error count."""

    monitor_type = LexMonitor
