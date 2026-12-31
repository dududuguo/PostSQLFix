"""Recover a missing physical qualifier through local, transparent sources.

NameOrder.plan checks source identity before column compatibility. A table
appearing twice is ambiguous even if just one alias exports all the names.
"""

from sqlglot import exp
from sqlglot.errors import SqlglotError

from postsqlfix.core.mysql_reference import column_key
from postsqlfix.core.sql_parser import parse_mysql_query
from postsqlfix.repair.frame import _binding_targets, check_frame
from postsqlfix.repair.local_patch import LocalPatch, _span
from postsqlfix.validation.bindings import block_path, join_chain, scope_sources


def pick_origin(level, old, uses):
    # role -> (physical origin, exact pass-through names)
    if not old or old in level or not uses:
        return None
    matches = [a for a, (origin, _) in level.items() if origin == old]
    if len(matches) != 1:
        return None
    (role,) = matches
    if role and all(role in visible and col in level[role][1] for col, visible in uses):
        return role
    return None


def _source(src, blocks, schema, norm, faults):
    layers = []
    visited = set()
    while not isinstance(src, exp.Table):
        if (
            src not in blocks
            or src in visited
            or src.can_be_correlated
            or src.outer_columns
            or not isinstance(src.expression, exp.Select)
            or len(blocks[src]) != 1
            or block_path(src) in faults
        ):
            return None
        visited.add(src)
        ((alias, child),) = blocks[src].items()
        cols = set()
        for item in src.expression.expressions:
            if (
                not isinstance(item, exp.Column)
                or item.is_star
                or len(item.parts) > 2
                or (item.table and norm(item.table) != alias)
                or item.name.casefold() in cols
            ):
                return None
            cols.add(item.name.casefold())
        if not cols:
            return None
        layers.append(cols)
        src = child
    if src.db or src.catalog:
        return None
    names = schema.columns.get(schema.table_key(src.name))
    if not names:
        return None
    available = {n.casefold() for n in names}
    if len(available) != len(names):
        return None
    for layer in reversed(layers):
        if not layer <= available:
            return None
        available = layer
    return norm(src.name), available


def _candidate(sql, schema, blocks, scope, index, role, errors, targets, grants, norm):
    if (
        not isinstance(scope.expression, exp.Select)
        or scope.can_be_correlated
        or scope.is_union
        or role in blocks[scope]
        or role in map(norm, scope.cte_sources)
    ):
        return None
    faults = {e.context.get("scope_path") for e in errors}
    level = {}
    for label, src in blocks[scope].items():
        projection = _source(src, blocks, schema, norm, faults)
        if projection is None:
            return None
        level[label] = projection
    uses, sites = [], []
    for c in scope.find_all(exp.Column):
        if c.find_ancestor(exp.Select) is not scope.expression or norm(c.table) != role:
            continue
        if (
            len(c.parts) != 2
            or c.is_star
            or id(c) not in targets
            or column_key(c) not in grants
            or targets[id(c)][0] != "qualify"
        ):
            return None
        # A computed expression may export its exact source spelling.
        if scope.parent and any(
            not e.alias and e is not c and any(x is c for x in e.find_all(exp.Column))
            for e in scope.expression.expressions
        ):
            return None
        join = c.find_ancestor(exp.Join, exp.Select)
        visible = level
        if isinstance(join, exp.Join):
            if (
                join.parent is not scope.expression
                or not isinstance(c.parent, exp.EQ)
                or join.args.get("on") is not c.parent
            ):
                return None
            peer = c.parent.right if c.parent.left is c else c.parent.left
            if not isinstance(peer, exp.Column) or len(peer.parts) != 2 or peer.is_star:
                return None
            visible = join_chain(scope.expression, schema.lower_case_table_names, join)
            other = norm(peer.table)
            if (
                other not in visible
                or other not in level
                or peer.name.casefold() not in level[other][1]
            ):
                return None
            visible = {
                a for a in visible if a != other and norm(join.this.alias_or_name) in (a, other)
            }
        uses.append((c.name.casefold(), visible))
        sites.append(c)
    if {column_key(c) for c in sites} != grants:
        return None
    dest = pick_origin(level, role, uses)
    if dest is None:
        return None
    labels = {norm(a): a for a, _ in scope.references}
    if dest not in labels:
        return None
    spans = [_span(sql, c.args["table"]) for c in sites]
    if None in spans or len(set(spans)) != len(sites):
        return None
    token = exp.to_identifier(labels[dest], quoted=True).sql(dialect="mysql")
    text = sql
    for lo, hi in sorted(spans, reverse=True):
        text = text[:lo] + token + text[hi:]
    if check_frame(
        sql, text, "mysql", errors, allow_restructure=False, certified_lift=False, schema=schema
    ):
        return None
    return LocalPatch(
        sql, text, "origin_alias", index, ", ".join(sorted(grants)), labels[dest]
    ), frozenset(grants)


def alias_plan(sql, errors, schema):
    if not any(e.error_type == "TABLE_NOT_IN_FROM" for e in errors):
        return None
    if any(
        e.error_type not in {"TABLE_NOT_IN_FROM", "COLUMN_NOT_FOUND"}
        or any(
            e.context.get(k)
            for k in (
                "diagnostic_only",
                "lookup_plans",
                "heuristic_join",
                "fk_paths",
                "mysql_edit",
                "keep_role",
            )
        )
        or "recursive_slot" in e.context
        for e in errors
    ):
        return None
    try:
        norm = str.lower if schema.lower_case_table_names else str
        tree = parse_mysql_query(sql)
        if any(w.args.get("recursive") for w in tree.find_all(exp.With)):
            return None
        blocks, bad = scope_sources(tree, schema.lower_case_table_names)
        if bad:
            return None
        scopes = list(blocks)
        groups = {}
        for e in errors:
            if e.error_type != "TABLE_NOT_IN_FROM":
                continue
            ctx = e.context
            i, key, ref = ctx.get("scope_index"), ctx.get("binding_key", ()), ctx.get("reference")
            if (
                type(i) is not int
                or not 0 <= i < len(scopes)
                or len(key) != 4
                or not ref
                or key[1] != "unresolved"
                or key[0] != block_path(scopes[i])
                or key[0] != ctx.get("scope_path")
            ):
                continue
            groups.setdefault((i, key[2]), set()).add(ref)
        targets = _binding_targets(tree, errors)
        for (i, role), grants in groups.items():
            patch = _candidate(
                sql, schema, blocks, scopes[i], i, role, errors, targets, grants, norm
            )
            if patch:
                return patch
    except (SqlglotError, KeyError, IndexError, ValueError, RecursionError):
        return None
    return None


def origin_alias(sql, errors, schema):
    result = alias_plan(sql, errors, schema)
    return result[0] if result else None
