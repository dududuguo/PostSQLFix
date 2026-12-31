"""Bounded, terminal-only composition of existing MySQL edit contracts.

An intermediate SQL is private. Each adapter obtains its permissions from a
fresh analysis at that exact version. Only the final SQL can be submitted.
"""

from dataclasses import dataclass

from sqlglot import exp
from sqlglot.errors import SqlglotError

from postsqlfix.core.sql_parser import parse_mysql_query
from postsqlfix.diagnostics.error_model import NON_ACTIONABLE_TYPES
from postsqlfix.repair.direct_role import direct_role
from postsqlfix.repair.mysql_close import _group, final_plans
from postsqlfix.repair.mysql_metric_stage import KINDS
from postsqlfix.repair.mysql_projection_path import engine_matches
from postsqlfix.repair.mysql_typed import confirmed_issues, possible
from postsqlfix.repair.property_derivation import AGENDA, blocked, joint_options, sole
from postsqlfix.temporal.identity import violation_key
from postsqlfix.validation.mysql_functions import receipt
from postsqlfix.validation.mysql_rules import apply_mysql_edits
from postsqlfix.validation.validator import HierarchicalValidator

_GROUP = {"MYSQL_GROUP_INPUT", "GROUP_BY_INCONSISTENCY"}
_SUPPORTED = KINDS | _GROUP | {"COLUMN_NOT_FOUND", "MYSQL_STATISTIC"}


@dataclass(frozen=True)
class JointPlan:
    sql: str
    families: tuple
    error: str
    previews: tuple


def _active(errors):
    return [e for e in errors if e.error_type not in NON_ACTIONABLE_TYPES]


def _count(errors):
    return len({violation_key(e) for e in errors})


def eligible(sql, errors, config):
    """Cheap filter only. A matching server observation is still required."""
    if not getattr(config, "structural_rules", {}).get("joint_properties"):
        return False
    kinds = {e.error_type for e in _active(errors)}
    if not kinds or not kinds <= _SUPPORTED:
        return False
    if any(e.error_type == "MYSQL_STATISTIC" and not e.context.get("mysql_edit") for e in errors):
        return False
    if any(
        e.error_type == "COLUMN_NOT_FOUND"
        and (
            e.context.get("scope_path") != ()
            or not (e.context.get("lookup_plans") or e.context.get("qualifier_owners"))
        )
        for e in errors
    ):
        return False
    families = (bool(kinds & _GROUP), bool(kinds & KINDS), "COLUMN_NOT_FOUND" in kinds)
    return sum(families) >= 2 or "MYSQL_STATISTIC" in kinds or possible(sql, config, None)


def _safe(tree):
    return (
        isinstance(tree, exp.Select)
        and not tree.find(exp.Lock, exp.Into, exp.Placeholder, exp.Parameter)
        and not any(w.args.get("recursive") for w in tree.find_all(exp.With))
        and not any(n.comments for n in tree.walk())
    )


def _rebind(sql, errors, schema):
    """Only the existing, independently checked direct qualifier repair."""
    refs = [e for e in errors if e.error_type == "COLUMN_NOT_FOUND"]
    if not refs or any(
        e.context.get("scope_path") != ()
        or not e.context.get("binding_key")
        or e.context["binding_key"] != refs[0].context.get("binding_key")
        for e in refs
    ):
        return None
    patch = direct_role(sql, errors, schema)
    if patch and patch.action == "qualifier":
        return patch.sql


def _keys(sql, errors, config):
    """Keep the original grouping authority, including overlapping reports."""
    rules = config.structural_rules
    if (
        not rules.get("only_full_group_by")
        or not rules.get("close_group_inputs")
        or any(e.error_type not in _GROUP | KINDS for e in errors)
    ):
        return None
    reads = [e for e in errors if e.error_type == "MYSQL_GROUP_INPUT"]
    if not reads or not all(e.context.get("diagnostic_only") for e in reads):
        return None
    sites = {e.context.get("group_site") for e in reads}
    for e in errors:
        if e.error_type == "GROUP_BY_INCONSISTENCY" and (
            e.context.get("scope_path") != ()
            or (e.context.get("table"), e.context.get("column")) not in sites
        ):
            return None
    return _group(sql, parse_mysql_query(sql), reads)


def _nest(sql, errors, schema, config):
    if not errors or any(e.error_type not in KINDS for e in errors):
        return None
    plans = final_plans(sql, errors, schema, config)
    if plans:
        if len(plans) == 1 and plans[0].rule in ("grouped_window", "window_expression"):
            return plans[0].sql
        return None
    from postsqlfix.repair.mysql_canonical import canonical
    from postsqlfix.repair.mysql_metric_stage import RULES

    kind = (
        "MYSQL_NESTED_AGGREGATE"
        if any(e.error_type == "MYSQL_NESTED_AGGREGATE" for e in errors)
        else "NESTED_AGGREGATE_FUNCTION"
    )
    pair = canonical(sql, kind, config, errors=errors, schema=schema)
    return pair[1] if pair and pair[0] in RULES else None


def _build(sql, original, schema, config, error):
    if (
        not eligible(sql, original, config)
        or not error
        or "@" in sql
        or not _safe(parse_mysql_query(sql))
    ):
        return None
    engine = HierarchicalValidator(schema, "mysql", dialect_config=config)
    cache = {}

    def issues(text):
        if text not in cache:
            cache[text] = _active(engine.validate_sql(text).errors)
        return cache[text]

    active = issues(sql)
    if active != _active(original) or any(
        e.context.get("unused_cte") or "recursive_slot" in e.context for e in active
    ):
        return None
    # Never transplant a server receipt to a draft. An explicit type error
    # must be handled at the original byte positions before any other edit.
    typed = confirmed_issues(sql, schema, config, error, error)
    binding = [e for e in active if e.error_type == "COLUMN_NOT_FOUND"]
    statistic = [e for e in active if e.error_type == "MYSQL_STATISTIC"]
    nested = any(e.error_type in KINDS for e in active)
    if not typed and not (
        binding
        and engine_matches(error, binding, schema)
        or nested
        and error.removeprefix("Error executing SQL: ").startswith("1111 ")
        or statistic
        and receipt(error) == (1305, statistic[0].target)
    ):
        return None
    if binding and not config.structural_rules.get("close_lookup_group"):
        return None
    if statistic and typed:
        return None
    if nested:
        from postsqlfix.repair.lift_scope import is_flat_nested_projection

        if is_flat_nested_projection(sql, "mysql"):
            return None  # The separate binding-transport witness remains mandatory.
    # An already supported standalone closing plan retains its original slot.
    if not typed and final_plans(sql, active, schema, config):
        return None
    edges = {}

    def advance(text, family):
        es = issues(text)
        if not es or any(
            e.error_type not in _SUPPORTED
            or "recursive_slot" in e.context
            or e.context.get("unused_cte")
            for e in es
        ):
            return None
        if family == "typing":
            return apply_mysql_edits(sql, typed or statistic) if text == sql else None
        if (typed and text == sql) or any(e.error_type == "MYSQL_STATISTIC" for e in es):
            return None
        if family == "binding":
            return _rebind(text, es, schema)
        if family == "grouping":
            return _keys(text, es, config)
        if family == "nesting":
            return _nest(text, es, schema, config)

    def step(text, family):
        key = text, family
        if key not in edges:
            out = advance(text, family)
            edges[key] = out if out and out != text else None
        return edges[key]

    # Conservative priority for the ordinary repair loop. An isolated
    # binding/type edit with decreasing rank may be a useful public step.
    first = tuple(
        (f, _count(issues(t)), f in ("grouping", "nesting"))
        for f in AGENDA
        if (t := step(sql, f)) is not None
    )
    if not first or not blocked(_count(active), [(n, terminal) for _, n, terminal in first]):
        return None
    result = sole(joint_options(sql, step, lambda t: not issues(t)))
    if result:
        if binding and getattr(schema, "source_extensions", ()):
            # A unique visible owner need not be the only repair. Preserve
            # the existing ballot if a complete source extension is viable.
            from postsqlfix.repair.source_extension import proposal

            alt = proposal(sql, active, schema, config)
            if alt and alt.confirms(error) and not issues(alt.sql):
                return None
        script, out = result
        return JointPlan(out, script, error, first)


def compose(sql, errors, schema, config, error):
    """The closing frame calls this afresh against the committed diagnostics."""
    try:
        return _build(sql, errors, schema, config, error)
    except (
        AttributeError,
        ValueError,
        TypeError,
        IndexError,
        KeyError,
        StopIteration,
        RecursionError,
        SqlglotError,
    ):
        return None
