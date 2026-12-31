"""Exact, block-local ownership. Never extend a producer's projection."""

from sqlglot import exp
from sqlglot.errors import SqlglotError

from postsqlfix.core.mysql_reference import column_key, reference_parts
from postsqlfix.core.sql_parser import parse_mysql_query
from postsqlfix.repair.frame import check_frame
from postsqlfix.repair.local_patch import LocalPatch, _span
from postsqlfix.validation.bindings import block_path, scope_sources


def pick_owner(roles, menus, safe):
    """ScopeOwner.pick, before truncation or ranking."""
    if not safe or not menus:
        return None
    common = [r for r in roles if all(r in menu for menu in menus)]
    return common[0] if len(common) == 1 else None


def interface(source, schema):
    if isinstance(source, exp.Table):
        if source.db or source.catalog:
            return None
        names = schema.columns.get(schema.table_key(source.name))
    else:
        query = source.expression
        if not isinstance(query, exp.Select) or any(c.is_star for c in query.expressions):
            return None
        if source.outer_columns:
            names = source.outer_columns
            if len(names) != len(query.expressions):
                return None
        else:
            if any(not (c.alias or isinstance(c, exp.Column)) for c in query.expressions):
                return None
            names = [c.alias_or_name for c in query.expressions]
    if not names or not all(names):
        return None
    folded = {c.casefold() for c in names}
    return folded if len(folded) == len(names) else None


def _siblings_agree(scope, blocks, schema, role, dest):
    """Sibling roles can veto a choice, never supply an out-of-scope alias."""
    top = scope
    while top.is_union and top.parent is not None:
        top = top.parent
    if top is scope:
        return True
    source = blocks[scope][dest]
    pending = list(top.union_scopes)
    while pending:
        other = pending.pop()
        if other is scope:
            continue
        pending.extend(other.union_scopes)
        entries = blocks.get(other, {})
        if role not in entries:
            continue
        peer = entries[role]
        if (
            not isinstance(source, exp.Table)
            or not isinstance(peer, exp.Table)
            or peer.db
            or peer.catalog
        ):
            return False
        name = schema.table_key(source.name)
        if (
            schema.table_key(peer.name) != name
            or sum(
                isinstance(t, exp.Table) and schema.table_key(t.name) == name
                for t in entries.values()
            )
            != 1
        ):
            return False
    return True


def _candidate(sql, schema, scope, blocks, i, grants, missing, role):
    sources = blocks[scope]
    norm = str.lower if schema.lower_case_table_names else str
    if not isinstance(scope.expression, exp.Select) or scope.can_be_correlated:
        return None
    if missing:
        if role in sources or role in map(norm, scope.cte_sources):
            return None
    elif role not in sources or all(isinstance(t, exp.Table) for t in sources.values()):
        return None
    labels = {norm(alias): alias for alias, _ in scope.references}
    if labels.keys() != sources.keys():
        return None
    exports = {a: interface(t, schema) for a, t in sources.items()}
    if any(names is None for names in exports.values()):
        return None
    sites, menus = [], []
    for c in scope.find_all(exp.Column):
        if c.find_ancestor(exp.Select) is not scope.expression or norm(c.table) != role:
            continue
        ref = column_key(c)
        if not missing and ref not in grants:
            continue
        if (
            len(c.parts) != 2
            or c.is_star
            or ref not in grants
            or c.find_ancestor(exp.Join, exp.Select) is not scope.expression
        ):
            return None
        if not missing and c.name.casefold() in exports[role]:
            return None
        sites.append(c)
        menus.append({a for a, names in exports.items() if c.name.casefold() in names})
    if {column_key(c) for c in sites} != set(grants):
        return None
    dest = pick_owner(sources, menus, True)
    if dest is None or dest == role:
        return None
    if missing and not _siblings_agree(scope, blocks, schema, role, dest):
        return None
    # A missing physical name may refer to its own alias, not an unrelated table.
    if missing and schema.table_key(role) in schema.columns:
        src = sources[dest]
        if not isinstance(src, exp.Table) or norm(src.name) != role:
            return None
    if (
        not missing
        and isinstance(sources[role], exp.Table)
        and isinstance(sources[dest], exp.Table)
    ):
        return None
    replacement = exp.to_identifier(labels[dest], quoted=True).sql(dialect="mysql")
    spans = [_span(sql, c.args["table"]) for c in sites]
    if None in spans or len(set(spans)) != len(sites):
        return None
    edited = sql
    for start, end in sorted(spans, reverse=True):
        edited = edited[:start] + replacement + edited[end:]
    return LocalPatch(sql, edited, "scope_owner", i, ", ".join(grants), labels[dest])


def scope_owner(sql, errors, schema):
    if not any(e.error_type in ("TABLE_NOT_IN_FROM", "COLUMN_NOT_FOUND") for e in errors):
        return None
    if any(
        e.context.get("lookup_plans")
        or e.context.get("heuristic_join")
        or "recursive_slot" in e.context
        or e.error_type
        in {
            "TABLE_NOT_FOUND",
            "DUPLICATE_ALIAS",
            "JOIN_SOURCE_NOT_VISIBLE",
            "CTE_COLUMN_ALIAS_MISMATCH",
            "SET_ARITY_MISMATCH",
        }
        for e in errors
    ):
        return None
    try:
        tree = parse_mysql_query(sql)
        if any(w.args.get("recursive") for w in tree.find_all(exp.With)):
            return None
        blocks, bad = scope_sources(tree, schema.lower_case_table_names)
        if bad:
            return None
        scopes = list(blocks)
        groups = {}
        norm = str.lower if schema.lower_case_table_names else str
        for e in errors:
            ctx = e.context
            ref = ctx.get("reference")
            i = ctx.get("scope_index")
            if not ref or type(i) is not int or not 0 <= i < len(scopes):
                continue
            key = ctx.get("binding_key", ())
            parts = reference_parts(ref)
            if (
                len(key) != 4
                or len(parts) != 2
                or key[0] != block_path(scopes[i])
                or key[0] != ctx.get("scope_path")
            ):
                continue
            missing = e.error_type == "TABLE_NOT_IN_FROM" and key[1] == "unresolved"
            if not missing and (e.error_type != "COLUMN_NOT_FOUND" or key[1] != key[0]):
                continue
            if any(
                ctx.get(k) for k in ("keep_role", "diagnostic_only", "qualifier_owners", "fk_paths")
            ):
                continue
            groups.setdefault((i, missing, norm(parts[0])), {})[ref] = e
        for (i, missing, role), grants in groups.items():
            scope = scopes[i]
            patch = _candidate(sql, schema, scope, blocks, i, grants, missing, role)
            if patch and not check_frame(
                sql, patch.sql, "mysql", errors, allow_restructure=False, certified_lift=False
            ):
                return patch
    except (SqlglotError, ValueError, IndexError, KeyError, RecursionError):
        return None
    return None
