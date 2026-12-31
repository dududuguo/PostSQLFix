"""MySQL proposals on existing sources. No new JOIN or publication authority."""

from sqlglot import exp
from sqlglot.errors import SqlglotError

from postsqlfix.analysis.mysql_lookup import JoinKeyPlan, RebindPlan, plans_for
from postsqlfix.core.mysql_reference import column_key, reference_parts
from postsqlfix.core.sql_parser import parse_mysql_query
from postsqlfix.repair.frame import check_frame
from postsqlfix.repair.join_witness import full_profile
from postsqlfix.repair.local_patch import LocalPatch, _substitute
from postsqlfix.validation.bindings import block_path, scope_sources


def eligible(mode, writable, visible, complete, stable, anchored, matched, rows, count):
    """Determine whether this candidate has enough evidence."""
    return (
        count == 1
        and writable
        and visible
        and complete
        and stable
        and (mode == "owner" or (mode == "endpoint" and anchored and 0 < rows == matched))
    )


def direct_role(sql, errors, schema):
    if not errors or any(
        e.error_type
        in {
            "TABLE_NOT_FOUND",
            "COLUMN_AMBIGUOUS",
            "JOIN_SOURCE_NOT_VISIBLE",
            "DUPLICATE_ALIAS",
            "SET_ARITY_MISMATCH",
            "CTE_COLUMN_ALIAS_MISMATCH",
        }
        or "recursive_slot" in e.context
        for e in errors
    ):
        return None
    issues = [
        e
        for e in errors
        if e.error_type == "COLUMN_NOT_FOUND"
        and (e.context.get("qualifier_owners") or e.context.get("lookup_plans"))
    ]
    if not issues:
        return None
    try:
        blocks, bad = scope_sources(parse_mysql_query(sql), schema.lower_case_table_names)
        if bad:
            return None
        scopes = list(blocks)
        for error in issues:
            ctx = error.context
            i = ctx.get("scope_index")
            if type(i) is not int or not 0 <= i < len(scopes):
                continue
            scope = scopes[i]
            if block_path(scope) != ctx.get("scope_path"):
                continue
            patch = _resolve(sql, schema, error, scope, blocks[scope])
            if patch and not check_frame(
                sql, patch.sql, "mysql", errors, allow_restructure=False, certified_lift=False
            ):
                return patch
    except (SqlglotError, ValueError, KeyError, IndexError, RecursionError):
        return None
    return None


def _resolve(sql, schema, error, scope, sources):
    ctx = error.context
    ref, i = ctx.get("reference"), ctx["scope_index"]
    parts = reference_parts(ref) if ref else ()
    key = ctx.get("binding_key", ())
    if len(parts) != 2 or len(key) != 4 or key[0] != key[1]:
        return None
    role, name = parts
    norm = str.lower if schema.lower_case_table_names else str
    node = scope.expression
    if not isinstance(node, exp.Select) or any(
        not isinstance(t, exp.Table)
        or t.db
        or t.catalog
        or not schema.columns.get(schema.table_key(t.name))
        for t in sources.values()
    ):
        return None
    source = sources.get(norm(role))
    if source is None:
        return None
    table = schema.table_key(source.name)
    if any(c.casefold() == name.casefold() for c in schema.columns[table]):
        return None
    uses = [
        c
        for c in scope.find_all(exp.Column)
        if c.find_ancestor(exp.Select) is node
        and norm(c.table) == norm(role)
        and c.name.casefold() == name.casefold()
    ]
    if not uses or any(c.is_star or len(c.parts) != 2 or column_key(c) != ref for c in uses):
        return None
    writable = not any(ctx.get(k) for k in ("diagnostic_only", "keep_role", "heuristic_join"))
    stable = not scope.parent or not any(
        not item.alias and any(c is u for c in item.find_all(exp.Column) for u in uses)
        for item in node.expressions
    )
    on = any(isinstance(c.find_ancestor(exp.Join, exp.Select), exp.Join) for c in uses)
    plans = ctx.get("lookup_plans", ())
    owners = ctx.get("qualifier_owners", ())
    owner_token = None
    if on:
        # Reconstruct the whole anchored menu before checking coverage. Filtering
        # partial edges first could make two possible keys appear unique.
        if len(uses) != 1 or owners or len(plans) != 1 or not isinstance(plans[0], JoinKeyPlan):
            return None
        plan = plans[0]
        all_keys = plans_for(scope, i, sources, schema, error)
        anchored = (
            all_keys == (plan,) and not plan.repeated and plan.column in schema.columns[table]
        )
        # keep_role excludes changing the qualifier, not changing its column.
        permitted = not (ctx.get("diagnostic_only") or ctx.get("heuristic_join"))
        total = plan.edge.rows
        join = uses[0].find_ancestor(exp.Join)
        if (
            join.side == "LEFT"
            and isinstance(join.this, exp.Table)
            and schema.table_key(join.this.name) == plan.edge.target
            and plan.edge.nonnull_rows is not None
            and 0 < plan.edge.nonnull_rows < total
        ):
            total = plan.edge.nonnull_rows
        if not full_profile(
            permitted and anchored and not schema.foreign_keys and stable,
            len(all_keys),
            plan.column.casefold() != name.casefold(),
            plan.edge.matched,
            total,
        ):
            return None
        dest, column, action = role, plan.column, "profile_endpoint"
    else:
        matches = [
            (alias, t, c)
            for alias, t in sources.items()
            for c in schema.columns[schema.table_key(t.name)]
            if c.casefold() == name.casefold()
        ]
        if len(matches) != 1:
            return None
        alias, t, column = matches[0]
        grant = RebindPlan(i, ref, alias, schema.table_key(t.name), column)
        visible = t is not source and (not owners or tuple(map(norm, owners)) == (alias,))
        complete = (tuple(plans) == (grant,)) if plans else bool(owners)
        if not eligible("owner", writable, visible, complete, stable, False, 0, 0, len(matches)):
            return None
        dest, action = t.alias_or_name, "qualifier"
        owner_token = (t.args["alias"].this if t.alias else t.this).sql(dialect="mysql")
    changed = _substitute(sql, uses, dest, column, "mysql", owner_token)
    if changed:
        return LocalPatch(sql, changed, action, i, ref, f"{dest}.{column}")
