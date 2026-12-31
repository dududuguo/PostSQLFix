"""Keep the selected FK owner visible to pending correlated reads in MySQL.

These are candidate builders. Neither the prior FK nor a matching name grants
an edit. The current diagnostic and the ordinary monitor are still required.
"""

from sqlglot import exp
from sqlglot.errors import SqlglotError

from postsqlfix.analysis.mysql_lookup import quote
from postsqlfix.core.mysql_reference import column_key
from postsqlfix.core.sql_parser import parse_mysql_query
from postsqlfix.repair.fk_choices import apply_spans
from postsqlfix.repair.frame import _at_path
from postsqlfix.repair.local_patch import LocalPatch, _span
from postsqlfix.validation.bindings import binding_key, block_path, scope_sources, visible_entries


def _key(error):
    if error.error_type not in {"COLUMN_NOT_FOUND", "COLUMN_NOT_FOUND_NEEDS_JOIN"} or any(
        error.context.get(k)
        for k in (
            "diagnostic_only",
            "keep_role",
            "lookup_plans",
            "recursive_slot",
            "heuristic_join",
        )
    ):
        return None
    key = error.context.get("binding_key")
    if (
        key
        and len(key) == 4
        and isinstance(key[1], tuple)
        and key[0] != key[1]
        and key[2][0] == "table"
    ):
        return key
    return None


def _blocks(sql, schema):
    scopes, bad = scope_sources(parse_mysql_query(sql), schema.lower_case_table_names)
    if bad:
        raise ValueError("ambiguous source")
    return scopes, {block_path(scope): scope for scope in scopes}


def _columns(scope, reference):
    for c in scope.find_all(exp.Column):
        if (
            c.find_ancestor(exp.Select) is scope.expression
            and len(c.parts) == 2
            and not c.is_star
            and column_key(c) == reference
        ):
            yield c


def _hidden(scope, col, owner, scopes, fold):
    hidden = set()
    for block, entries in visible_entries(scope, col, scopes, fold):
        if block is owner:
            return hidden, entries
        hidden.update(entries)
    raise ValueError("unreachable owner")


def _shadowed(sql, plan, errors, schema):
    """Only protect a field actually edited by this exact single-block plan."""
    pending = [(e, _key(e)) for e in errors if _key(e)]
    if not pending or plan.mode == "joint" or not plan.edits:
        return False
    fold = schema.lower_case_table_names
    target = plan.table.lower() if fold else plan.table
    spans = {(lo, hi) for lo, hi, replacement in plan.edits if replacement == quote(plan.table)}
    if not spans:
        return False
    scopes, by_path = _blocks(sql, schema)
    owner = list(scopes)[plan.block]
    if target in scopes[owner] or any(
        c.table.casefold() == target.casefold()
        for c in owner.find_all(exp.Column)
        if c.find_ancestor(exp.Select) is owner.expression
    ):
        return False
    for e, key in pending:
        ref = e.context["reference"]
        if by_path.get(key[1]) is not owner:
            continue
        if not any(_span(sql, c.args["table"]) in spans for c in _columns(owner, ref)):
            continue
        inner = by_path[key[0]]
        for col in _columns(inner, ref):
            if (
                binding_key(inner, col, scopes, schema) == key
                and target in _hidden(inner, col, owner, scopes, fold)[0]
            ):
                return True
    return False


def materialize(sql, plan, errors, schema):
    """Alpha-rename only the newly added tail, never an existing declaration."""
    try:
        if not _shadowed(sql, plan, errors, schema):
            return plan.sql
        tree = parse_mysql_query(plan.sql)
        scopes, bad = scope_sources(tree, schema.lower_case_table_names)
        if bad:
            return plan.sql
        block = list(scopes)[plan.block]
        tail = [
            j.this
            for j in block.expression.args.get("joins", ())
            if isinstance(j.this, exp.Table) and j.this.name == plan.table and not j.this.alias
        ]
        if len(tail) != 1:
            return plan.sql
        taken = {t.name.casefold() for t in tree.find_all(exp.Identifier)}
        alias = next(
            f"psf_outer_{i}" for i in range(len(taken) + 1) if f"psf_outer_{i}" not in taken
        )
        _, end = _span(plan.sql, tail[0].this)
        edits = [(end, end, " AS " + quote(alias))]
        for col in block.find_all(exp.Column):
            if col.find_ancestor(exp.Select) is block.expression and col.table == plan.table:
                lo, hi = _span(plan.sql, col.args["table"])
                edits.append((lo, hi, quote(alias)))
        return apply_spans(plan.sql, edits) or plan.sql
    except (
        SqlglotError,
        ValueError,
        KeyError,
        TypeError,
        IndexError,
        StopIteration,
        RecursionError,
    ):
        return plan.sql


def follows(witness, sites):
    """Reach.Binding.follow, after resolving each read in its own scope."""
    role, field, target = witness
    return bool(sites) and all(
        correlated
        and writable
        and owner == role
        and name == field
        and granted == {target}
        and target not in hidden
        for correlated, writable, owner, name, granted, hidden in sites
    )


def _prior_read(steps, key, ref, dest, owner, schema):
    """Witness the same outer read before and after the accepted JOIN.

    A path into the projection must be unchanged. Do not infer a relationship
    merely because some visible table now happens to have the field.
    """
    prefix, role, name = key[1:]
    local = (prefix, prefix, role, name)
    for step in reversed(steps[:-1]):
        if not any(
            e.context.get("binding_key") == local
            and e.context.get("reference") == ref
            and (e.context.get("fk_paths") or e.context.get("fk_extra"))
            and not e.context.get("diagnostic_only")
            for e in step.error_objects
        ):
            continue
        scopes, by_path = _blocks(step.sql, schema)
        old = by_path[prefix]
        if dest in scopes[old]:
            return False
        for col in _columns(old, ref):
            path, node = [], col
            while node is not old.expression:
                path.append((node.arg_key, node.index))
                node = node.parent
            if not path or path[-1][0] != "expressions":
                continue
            now = _at_path(owner.expression, reversed(path))
            if (
                isinstance(now, exp.Column)
                and len(now.parts) == 2
                and now.table == dest
                and now.name.casefold() == name
            ):
                return True
    return False


def continuation(sql, errors, schema, monitor):
    """Close a single outstanding family using its sole unshadowed outer owner."""
    if (
        not errors
        or len(monitor.steps) < 2
        or monitor.steps[-1].sql != sql
        or not monitor.current_diagnostics(errors)
    ):
        return None
    key = _key(errors[0])
    grants = errors[0].context.get("qualifier_owners", ())
    if not key or len(grants) != 1 or any(not _key(e) or _key(e)[1:] != key[1:] for e in errors):
        return None
    try:
        fold = schema.lower_case_table_names
        dest = grants[0]
        ref = errors[0].context["reference"]
        scopes, by_path = _blocks(sql, schema)
        owner = by_path[key[1]]
        target = scopes[owner][dest]
        if (
            not isinstance(target, exp.Table)
            or target.db
            or target.catalog
            or not _prior_read(monitor.steps, key, ref, dest, owner, schema)
        ):
            return None
        edits, sites = set(), []
        for e in errors:
            k = _key(e)
            inner = by_path[k[0]]
            if e.context["reference"] != ref:
                return None
            cols = list(_columns(inner, ref))
            if not cols:
                return None
            for col in cols:
                hidden, entries = _hidden(inner, col, owner, scopes, fold)
                actual = binding_key(inner, col, scopes, schema)
                writable = (
                    actual == k
                    and entries.get(dest) is target
                    and isinstance(col.find_ancestor(exp.Where, exp.Join, exp.Select), exp.Where)
                )
                sites.append(
                    (
                        actual[0] != actual[1],
                        writable,
                        actual[1:3],
                        actual[3],
                        set(e.context.get("qualifier_owners", ())),
                        hidden,
                    )
                )
                lo, hi = _span(sql, col.args["table"])
                edits.add((lo, hi, quote(target.alias_or_name)))
        if not follows((key[1:3], key[3], dest), sites):
            return None
        patched = apply_spans(sql, edits)
        if patched and patched != sql:
            return LocalPatch(
                sql,
                patched,
                "correlated_owner",
                errors[0].context["scope_index"],
                ref,
                target.alias_or_name,
            )
    except (SqlglotError, ValueError, KeyError, TypeError, IndexError, RecursionError):
        return None
    return None
