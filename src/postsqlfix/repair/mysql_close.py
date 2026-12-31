"""Opt-in, terminal-only repairs of an already failed MySQL session.

Generate from the last committed diagnostics, never from an edited draft.
Only the exact re-rendered offer is permitted. The main monitor still checks
history, a strict decrease to zero and a receipt from the same executor.
"""

import re
from dataclasses import dataclass

from sqlglot import exp
from sqlglot.errors import ErrorLevel, SqlglotError

from postsqlfix.analysis.mysql_lookup import (
    LookupPlan,
    RebindPlan,
    lookup_plans,
    plans_for,
    render_plan,
)
from postsqlfix.core.mysql_reference import column_key
from postsqlfix.core.sql_parser import parse_mysql_query
from postsqlfix.diagnostics.error_model import NON_ACTIONABLE_TYPES
from postsqlfix.repair.frame import _binding_match
from postsqlfix.repair.property_derivation import domains
from postsqlfix.validation.bindings import binding_key, block_path, scope_sources


@dataclass(frozen=True)
class FinalPlan:
    rule: str
    sql: str
    lookup: LookupPlan | RebindPlan | None = None
    group_sites: tuple = ()
    export: str = ""
    deferred: bool = False


def engine_confirms(error, errors):
    """Require a matching server diagnostic, including on an unpublished tip."""
    if not isinstance(error, str):
        return False
    match = re.match(r"^(\d{4})\b", error.removeprefix("Error executing SQL:").strip())
    if not match:
        return False
    kinds = {e.error_type for e in errors if e.error_type not in NON_ACTIONABLE_TYPES}
    if match[1] == "1235" and "'LIMIT & IN/ALL/ANY/SOME subquery'" in error:
        # 1235 also covers unrelated features such as DISTINCT windows.
        return kinds == {"MYSQL_LIMIT_MEMBERSHIP"}
    if kinds == {"MYSQL_ROW_TOTAL"}:
        from postsqlfix.repair.mysql_row_total import matches

        return len(errors) == 1 and matches(error, errors[0])
    if "MYSQL_GROUP_INPUT" in kinds and kinds & {"COLUMN_NOT_FOUND", "COLUMN_NOT_FOUND_NEEDS_JOIN"}:
        # The grouping report alone cannot authorize the initial lookup.
        return match[1] == "1054"
    codes = {
        "PARSE_ERROR": {1064},
        "MYSQL_FULL_JOIN": {1064},
        "COLUMN_NOT_FOUND": {1054},
        "COLUMN_NOT_FOUND_NEEDS_JOIN": {1054},
        "TABLE_NOT_IN_FROM": {1054},
        "MYSQL_HAVING_INPUT": {1054, 1055},
        "MYSQL_GROUP_INPUT": {1055, 1140},
        "MYSQL_AGGREGATE_LOCATION": {1111},
        "MYSQL_NESTED_AGGREGATE": {1111},
        "MYSQL_SCALAR_OVER": {1064},
        "MYSQL_WINDOW_LOCATION": {3593},
        "MYSQL_WINDOW_ALIAS": {3594},
        "MYSQL_WINDOW_NESTED": {3593, 3595},
        "MYSQL_WINDOW_DISTINCT": {1235},
        "MYSQL_RANK_FRAME": {3586},
        "MYSQL_QUALIFY": {1064},
        "NESTED_AGGREGATE_FUNCTION": {1111},
        "MYSQL_STATISTIC": {1064},
    }
    return any(int(match[1]) in codes.get(e.error_type, ()) for e in errors)


def choice_prompt(plans, sql, question):
    options = []
    for i, p in enumerate(plans):
        item = p.lookup.describe()
        if p.group_sites:
            item += " Group also by " + ", ".join(f"{a}.{b}" for a, b in p.group_sites) + "."
        options.append(f"{chr(65 + i)}. {item}")
    group_note = (
        "Binding alone left ungrouped columns. Each option also adds just those "
        "columns to GROUP BY, which can split groups. "
        if any(p.group_sites for p in plans)
        else ""
    )
    join_note = (
        "Each added LEFT JOIN retains unmatched rows with NULLs before filtering. "
        if any(isinstance(p.lookup, LookupPlan) for p in plans)
        else ""
    )
    return (
        f"Question: {question}\nCurrent failed MySQL query:\n{sql}\n"
        "Choose the edit that supplies the missing column at the requested level of detail. "
        "Compare the role of each table and the keys in the question and existing joins. "
        f"{group_note}{join_note}"
        "Use NONE if none fits.\n" + "\n".join(options) + "\nReturn one listed letter or NONE."
    )


def _render(tree):
    """Decline lossy generator normalizations and unstable AST round trips."""
    candidate = tree.sql(dialect="mysql", unsupported_level=ErrorLevel.RAISE)
    if _binding_match(tree, parse_mysql_query(candidate), {}):
        return candidate
    return None


def scalar_followup(plan, schema, config):
    """Complete a proven two-key lookup only after the export itself failed."""
    if (
        not plan.export
        or plan.rule != "binding_export"
        or not getattr(config, "structural_rules", {}).get("close_scalar_key")
    ):
        return None
    from postsqlfix.repair.mysql_scalar_key import complete_key

    try:
        tree = complete_key(parse_mysql_query(plan.sql), schema)
        if tree is not None and (candidate := _render(tree)):
            return FinalPlan("complete_scalar_key", candidate, plan.lookup, export=plan.export)
    except (
        SqlglotError,
        ValueError,
        IndexError,
        TypeError,
        KeyError,
        RecursionError,
        StopIteration,
    ):
        return None
    return None


def exact_plan(original, candidate, errors, schema, rule, config):
    from postsqlfix.repair.mysql_joint import JointPlan, compose

    if isinstance(rule, JointPlan):
        return (
            candidate == rule.sql and compose(original, errors, schema, config, rule.error) == rule
        )
    from postsqlfix.repair import mysql_metric_stage
    from postsqlfix.repair.mysql_canonical import RULES, canonical

    if rule in mysql_metric_stage.RULES:
        return mysql_metric_stage.exact(original, candidate, errors, schema, rule, config)
    if rule == "confirmed_lookup":
        from postsqlfix.repair.confirmed_lookup import proposal

        p = proposal(original, errors, schema)
        return p is not None and p.sql == candidate
    if rule == "source_extension":
        from postsqlfix.repair.source_extension import proposal

        p = proposal(original, errors, schema, config)
        return p is not None and p.sql == candidate
    if rule in RULES:
        kinds = {e.error_type for e in errors if e.error_type not in NON_ACTIONABLE_TYPES}
        return kinds == {RULES[rule]} and canonical(original, RULES[rule], config) == (
            rule,
            candidate,
        )
    if rule == "scoped_group":
        from postsqlfix.repair.scoped_group import choices

        return not final_plans(original, errors, schema, config) and any(
            p.sql == candidate for p in choices(original, errors, schema, config)
        )
    if rule in ("source_role", "joint_aggregate", "related_filter"):
        from postsqlfix.repair.source_role import terminal_offers

        return not final_plans(original, errors, schema, config) and any(
            p.rule == rule and p.sql == candidate for p in terminal_offers(original, errors, schema)
        )
    for p in final_plans(original, errors, schema, config):
        if rule == "complete_scalar_key":
            p = scalar_followup(p, schema, config)
        if p and p.rule == rule and p.sql == candidate:
            return True
    return False


def _live_bindings(tree, errors, schema, *, closing):
    """Reconstruct the authorized menu from this scope and this catalog."""
    e = errors[0]
    ctx = e.context
    if (
        not ctx.get("reference")
        or not ctx.get("binding_key")
        or any(
            x.context.get("diagnostic_only") or x.context.get("binding_key") != ctx["binding_key"]
            for x in errors
        )
    ):
        return ()
    blocks, bad = scope_sources(tree, schema.lower_case_table_names)
    i = ctx.get("scope_index")
    if bad or type(i) is not int or not 0 <= i < len(blocks):
        return ()
    block = list(blocks)[i]
    sources = blocks[block]
    if (
        block_path(block) != ctx.get("scope_path")
        or not isinstance(block.expression, exp.Select)
        or any(not isinstance(t, exp.Table) or t.db or t.catalog for t in sources.values())
        or any(j.method or j.args.get("using") for j in block.expression.args.get("joins") or [])
    ):
        return ()
    refs = [
        c
        for c in block.find_all(exp.Column)
        if c.find_ancestor(exp.Select) is block.expression and column_key(c) == ctx["reference"]
    ]
    if not refs or any(binding_key(block, c, blocks, schema) != ctx["binding_key"] for c in refs):
        return ()
    return plans_for(block, i, sources, schema, e, closing=closing)


def _lookups(sql, tree, errors, schema):
    # Complete the last binding only. No speculative renaming of the column.
    if (
        schema.foreign_keys
        or not schema.lookup_edges
        or any(
            e.context.get(k)
            for e in errors
            for k in ("lookup_plans", "heuristic_join", "keep_role", "fk_paths", "qualifier_owners")
        )
    ):
        return ()
    result = []
    for plan in _live_bindings(tree, errors, schema, closing=True):
        if not isinstance(plan, LookupPlan) or not plan.preserves_names():
            continue
        output = render_plan(sql, plan)
        if output != sql and _binding_match(plan.materialize(tree), parse_mysql_query(output), {}):
            result.append(FinalPlan("profiled_lookup", output, plan))
    return tuple(result)


def _simple_group(q):
    g = q.args.get("group")
    return (
        g is not None
        and bool(g.expressions)
        and not any(v for k, v in g.args.items() if k != "expressions")
        and all(isinstance(c, exp.Column) and not c.is_star for c in g.expressions)
    )


def _group(sql, tree, errors):
    # Append only qualified row reads pinpointed by the grouping analysis.
    if (
        not isinstance(tree, exp.Select)
        or any(e.context.get("scope_path") != () for e in errors)
        or (tree.args.get("group") and not _simple_group(tree))
    ):
        return None
    q = tree.copy()
    group = q.args.get("group")
    end = None
    if group:
        end = group.expressions[-1].this.meta.get("end")
        if end is None:
            return None
    else:
        if (
            q.args.get("distinct")
            or any(item.is_star for item in q.expressions)
            or not any(
                a.find_ancestor(exp.Select, exp.Window) is q for a in q.find_all(exp.AggFunc)
            )
        ):
            return None
    reads = [issue.context.get("group_site") for issue in errors]
    if any(not site or not all(site) for site in reads):
        return None
    observed = {
        (c.table, c.name) for c in tree.find_all(exp.Column) if c.find_ancestor(exp.Select) is tree
    }
    existing = {(c.table, c.name) for c in group.expressions} if group else set()
    missing = domains(
        existing.__contains__,
        ((site, (True,)) for site in reads),
        lambda site, value: value and site in observed,
    )
    if not missing or not all(missing.values()):
        return None
    additions = [exp.column(name, table=table, quoted=True) for table, name in missing]
    if end is None:
        # Serializing the whole tree changes VAR_POP into VARIANCE_POP.
        # Only insert the requested clause, even when no GROUP BY existed.
        from postsqlfix.repair.scoped_group import insert_keys

        return insert_keys(sql, q, q, additions)
    for col in additions:
        group.append("expressions", col)
    output = sql[: end + 1] + ", " + ", ".join(c.sql("mysql") for c in additions) + sql[end + 1 :]
    return output if _binding_match(q, parse_mysql_query(output), {}) else None


def _lookup_group(sql, tree, errors, schema, rules):
    """Reanalyze the exact binding candidate. Never install that intermediate."""
    from postsqlfix.validation.mysql_blocks import block_issues

    pending = [e for e in errors if e.error_type == "MYSQL_GROUP_INPUT"]
    if pending:
        # A conservative outer read may precede the lookup. Check it against
        # the original analysis, then use only binding errors for the menu.
        from collections import Counter

        def signature(items):
            return Counter((e.error_type, e.component, e.target) for e in items)

        fresh = list(block_issues(tree, rules, schema, sql))
        if (
            tree.args.get("group")
            or signature(pending) != signature(fresh)
            or any(
                not e.context.get("diagnostic_only")
                or e.context.get("scope_path") != ()
                or e.context.get("group_site")
                for e in pending + fresh
            )
        ):
            return ()
        errors = [e for e in errors if e.error_type != "MYSQL_GROUP_INPUT"]
        if not errors or any(e.context.get("scope_path") != () for e in errors):
            return ()
    live = _live_bindings(tree, errors, schema, closing=False)
    if not live:
        return ()
    result = []
    for plan in lookup_plans(errors):
        if not isinstance(plan, (LookupPlan, RebindPlan)) or plan.extra or plan not in live:
            continue
        intermediate = render_plan(sql, plan)
        patched = parse_mysql_query(intermediate)
        if not _binding_match(plan.materialize(tree), patched, {}):
            continue
        issues = list(block_issues(patched, rules, schema, intermediate))
        if not issues or any(e.error_type != "MYSQL_GROUP_INPUT" for e in issues):
            continue
        output = _group(intermediate, patched, issues)
        if output and output != intermediate:
            sites = tuple(e.context["group_site"] for e in issues)
            result.append(FinalPlan("lookup_group", output, plan, sites))
    return tuple(result)


def _conjuncts(node):
    if isinstance(node, exp.And):
        yield from _conjuncts(node.left)
        yield from _conjuncts(node.right)
    else:
        yield node


def _group_filter(tree, errors):
    # Never split OR or move an aggregate out of an inner block.
    where = tree.args.get("where")
    if (
        not _simple_group(tree)
        or where is None
        or any(e.component != "WHERE" or e.context.get("scope_path") != () for e in errors)
    ):
        return None
    keep, move = [], []
    for item in _conjuncts(where.this):
        if not any(a.find_ancestor(exp.Select) is tree for a in item.find_all(exp.AggFunc)):
            keep.append(item.copy())
            continue
        test = item.unnest()
        if not isinstance(test, (exp.EQ, exp.NEQ, exp.LT, exp.LTE, exp.GT, exp.GTE)):
            return None
        lhs, rhs = test.left.unnest(), test.right.unnest()
        if isinstance(rhs, exp.AggFunc):
            lhs, rhs = rhs, lhs
        if (
            not isinstance(lhs, (exp.Count, exp.Avg, exp.Min, exp.Max, exp.Sum))
            or not isinstance(rhs, exp.Literal)
            or test.find(exp.Window, exp.Query)
            or any(c.table == "" for c in test.find_all(exp.Column))
            or len(list(test.find_all(exp.AggFunc))) != 1
        ):
            return None
        move.append(item.copy())
    if not keep or len(move) != len(errors):
        return None
    q = tree.copy()
    q.set("where", exp.Where(this=exp.and_(*keep)))
    if tree.args.get("having"):
        move.insert(0, tree.args["having"].this.copy())
    q.set("having", exp.Having(this=exp.and_(*move)))
    return _render(q)


def _window_expression(tree, errors):
    if len(errors) != 1 or errors[0].context.get("scope_path") != ():
        return None
    q = tree.copy()
    hits = []
    for item in q.expressions:
        if not isinstance(item, exp.Alias):
            continue
        term = item.this
        if errors[0].error_type == "MYSQL_SCALAR_OVER":
            # EXP(AVG(x)) OVER (...) -> EXP(AVG(x) OVER (...)).
            if (
                isinstance(term, exp.Window)
                and isinstance(term.this, exp.Exp)
                and isinstance(term.this.this, exp.Avg)
            ):
                window = term.copy()
                window.set("this", term.this.this.copy())
                hits.append((term, exp.Exp(this=window)))
        elif (
            _simple_group(tree)
            and isinstance(
                term, (exp.Variance, exp.VariancePop, exp.Stddev, exp.StddevPop, exp.StddevSamp)
            )
            and isinstance(term.this, (exp.Count, exp.Sum, exp.Avg, exp.Min, exp.Max))
            and not term.find(exp.Window, exp.Query, exp.Distinct)
        ):
            hits.append((term, exp.Window(this=term.copy(), over="OVER", partition_by=[])))
    if len(hits) != 1:
        return None
    hits[0][0].replace(hits[0][1])
    return _render(q)


def final_plans(sql, errors, schema, config):
    rules = getattr(config, "structural_rules", {})
    active = [e for e in errors if e.error_type not in NON_ACTIONABLE_TYPES]
    if not active or not rules or schema is None:
        return ()
    kinds = {e.error_type for e in active}
    if kinds == {"MYSQL_ROW_TOTAL"} and len(active) == 1:
        from postsqlfix.repair.mysql_row_total import build

        offer = build(sql, schema, config, active[0].context.get("mysql_report"))
        if offer and offer[0] == active[0]:
            return (FinalPlan("row_total", offer[1]),)
        return ()
    try:
        tree = parse_mysql_query(sql)
        if (
            any(n.comments for n in tree.walk())
            or tree.find(exp.Placeholder, exp.Parameter)
            or any(q.args.get("locks") or q.args.get("into") for q in tree.find_all(exp.Select))
            or any(x.args.get("recursive") for x in tree.find_all(exp.With))
        ):
            return ()
        if (
            kinds <= {"NESTED_AGGREGATE_FUNCTION", "MYSQL_NESTED_AGGREGATE"}
            and "NESTED_AGGREGATE_FUNCTION" in kinds
            and rules.get("close_grouped_window")
            and all(e.component == "SELECT" for e in active)
        ):
            from postsqlfix.repair.mysql_grouped_window import grouped_window, splice_windows

            changed = grouped_window(tree)
            output = splice_windows(sql, changed) if changed is not None else None
            return (FinalPlan("grouped_window", output),) if output and output != sql else ()
        if (
            kinds == {"MYSQL_STATISTIC"}
            and rules.get("close_window_expression")
            and len(active) == 1
            and not active[0].context.get("mysql_edit")
        ):
            from postsqlfix.repair.mysql_grouped_window import window_range

            changed = window_range(tree, config)
            output = _render(changed) if changed is not None else None
            return (FinalPlan("window_range", output),) if output and output != sql else ()
        if not isinstance(tree, exp.Select) and kinds not in (
            {"MYSQL_WINDOW_DISTINCT"},
            {"MYSQL_QUALIFY"},
        ):
            return ()
        if (
            kinds <= {"COLUMN_NOT_FOUND", "COLUMN_NOT_FOUND_NEEDS_JOIN", "MYSQL_GROUP_INPUT"}
            and kinds & {"COLUMN_NOT_FOUND", "COLUMN_NOT_FOUND_NEEDS_JOIN"}
            and any(e.context.get("lookup_plans") for e in active)
            and rules.get("close_lookup_group")
            and rules.get("only_full_group_by")
            and rules.get("close_group_inputs")
            and isinstance(tree, exp.Select)
        ):
            return _lookup_group(sql, tree, active, schema, rules)
        if kinds <= {"COLUMN_NOT_FOUND", "TABLE_NOT_IN_FROM"}:
            from postsqlfix.repair.mysql_export import derived_binding, expose_source

            if rules.get("close_source_export") and any(derived_binding(e) for e in active):
                output = expose_source(tree, sql, active, schema)
                if output:
                    return (FinalPlan("expose_source", output),)
                if rules.get("close_export_path"):
                    from postsqlfix.repair.mysql_projection_path import expose_path

                    output = expose_path(tree, sql, active, schema)
                    if output:
                        query, simple = output
                        return (FinalPlan("expose_path", query, deferred=not simple),)
            if rules.get("close_profiled_lookup"):
                found = _lookups(sql, tree, active, schema)
                if found:
                    return found
            if rules.get("close_binding_export"):
                from postsqlfix.repair.mysql_export import export_repairs

                return tuple(
                    FinalPlan("binding_export", query, plan, export=label)
                    for plan, label, query in export_repairs(sql, tree, active, schema)
                )
            return ()
        if not all(e.context.get("diagnostic_only") for e in active):
            return ()
        from postsqlfix.validation.mysql_blocks import block_issues

        def site(e):
            return (
                e.error_type,
                e.component,
                e.target,
                e.context.get("scope_path"),
                e.context.get("group_site"),
            )

        expected = {
            site(e)
            for e in block_issues(tree, rules, schema, sql)
            if not e.context.get("unused_cte")
        }
        if {site(e) for e in active} != expected:
            return ()
        if (
            kinds <= {"MYSQL_GROUP_INPUT", "MYSQL_HAVING_INPUT"}
            and rules.get("close_group_inputs")
            and rules.get("only_full_group_by")
        ):
            name, output = "group_inputs", _group(sql, tree, active)
        elif kinds == {"MYSQL_AGGREGATE_LOCATION"} and rules.get("close_aggregate_filter"):
            name, output = "aggregate_filter", _group_filter(tree, active)
        elif kinds <= {"MYSQL_SCALAR_OVER", "MYSQL_NESTED_AGGREGATE"} and rules.get(
            "close_window_expression"
        ):
            name, output = "window_expression", _window_expression(tree, active)
        elif kinds == {"MYSQL_RANK_FRAME"} and rules.get("close_rank_frame"):
            from postsqlfix.repair.mysql_window import strip_rank_frame

            name, output = "rank_frame", strip_rank_frame(sql, tree, active)
        elif (
            kinds == {"MYSQL_QUALIFY"}
            and rules.get("close_qualify")
            and rules.get("close_window_stage")
        ):
            from postsqlfix.repair.mysql_window import stage_window

            changed = stage_window(tree, active, schema)
            name, output = "qualify_filter", _render(changed) if changed is not None else None
        elif kinds <= {
            "MYSQL_WINDOW_LOCATION",
            "MYSQL_WINDOW_ALIAS",
            "MYSQL_WINDOW_NESTED",
        } and rules.get("close_window_stage"):
            from postsqlfix.repair.mysql_window import stage_window

            changed = stage_window(tree, active, schema)
            name, output = "window_stage", _render(changed) if changed is not None else None
            if not output and kinds == {"MYSQL_WINDOW_NESTED"} and rules.get("close_window_input"):
                from postsqlfix.repair.mysql_window_input import window_input

                changed = window_input(tree, active, schema)
                name, output = "window_input", _render(changed) if changed is not None else None
        elif kinds == {"MYSQL_WINDOW_DISTINCT"} and rules.get("close_window_distinct"):
            from postsqlfix.repair.mysql_partition import partition_count

            changed = partition_count(tree, active, schema)
            name, output = "window_distinct", _render(changed) if changed is not None else None
        else:
            return ()
        return (FinalPlan(name, output),) if output and output != sql else ()
    except (
        SqlglotError,
        KeyError,
        ValueError,
        IndexError,
        TypeError,
        RecursionError,
        StopIteration,
    ):
        return ()
