"""Rebuild a single scoped edit from the committed text. No publication authority."""

from dataclasses import dataclass

from sqlglot import exp, parse
from sqlglot.errors import SqlglotError

from postsqlfix.core.mysql_reference import column_key, reference_parts
from postsqlfix.core.sql_parser import parse_mysql_query
from postsqlfix.repair.frame import _at_path, check_frame
from postsqlfix.validation.bindings import block_path, join_chain, scope_sources


@dataclass(frozen=True)
class LocalPatch:
    source: str
    sql: str
    action: str
    block: int
    reference: str
    replacement: str
    adds_sources: bool = False


def unique_binding(destinations, writable, visible):
    if writable and visible and len(destinations) == 1:
        return destinations[0]
    return None


def group_witness(old, proposed, key, stable, granted):
    if not (stable and granted and old and key not in old and key in proposed):
        return False
    remaining = list(proposed)
    remaining.remove(key)
    return remaining == old


def _single(sql, dialect):
    if dialect == "mysql":
        return parse_mysql_query(sql)
    trees = parse(sql, read=dialect)
    if len(trees) == 1 and isinstance(trees[0], exp.Select):
        return trees[0]
    return None


def _span(sql, identifier):
    if not isinstance(identifier, exp.Identifier):
        return None
    start, end = identifier.meta.get("start"), identifier.meta.get("end")
    if start is None or end is None or not 0 <= start <= end < len(sql):
        return None
    token = sql[start : end + 1]
    if token != identifier.name and not any(
        token == q + identifier.name.replace(q, q + q) + q for q in ('"', "`")
    ):
        return None
    return start, end + 1


def _substitute(sql, columns, role, name, dialect, owner_token=None):
    edits = {}
    for col in columns:
        for token, value in ((col.args.get("table"), role), (col.this, name)):
            if token is None:
                return None
            if token.name == value and not (owner_token and token is col.this):
                continue
            span = _span(sql, token)
            if not span:
                return None
            edits[span] = (
                owner_token
                if owner_token and token is not col.this
                else exp.to_identifier(value, quoted=True).sql(dialect=dialect)
            )
    for (start, end), replacement in sorted(edits.items(), reverse=True):
        sql = sql[:start] + replacement + sql[end:]
    return sql if edits else None


def _same_sources(left, right):
    # A draft can suggest a slot only in the same block with the same sources.
    return isinstance(right, exp.Select) and all(
        left.args.get(k) == right.args.get(k) for k in ("from", "from_", "joins", "with", "with_")
    )


def _group_roles(node):
    """Preserve each relation, alias, join kind and position. Discard ON text only."""

    def signature(part):
        return part.sql(dialect="mysql") if part is not None else None

    cte = node.find_ancestor(exp.CTE)
    roles = [cte.alias if cte else None]
    roles.extend(signature(node.args.get(k)) for k in ("from", "from_", "with", "with_"))
    for join in node.args.get("joins") or ():
        shape = join.copy()
        if shape.args.get("on") is not None:
            shape.set("on", exp.true())
        roles.append(signature(shape))
    return roles


def _draft_name(cols, node, peer, alias):
    names = set()
    for col in cols:
        path = []
        while col is not node:
            path.append((col.arg_key, col.index))
            col = col.parent
        other = _at_path(peer, reversed(path))
        if (
            not isinstance(other, exp.Column)
            or other.table != alias
            or len(other.parts) != 2
            or other.is_star
        ):
            return None
        names.add(other.name.casefold())
    return next(iter(names)) if len(names) == 1 else None


def solve_endpoint(edges, peer, visible):
    """Only distinct local fields compatible with the fixed peer count."""
    choices = list(dict.fromkeys(name for name, target in edges if target == peer))
    return unique_binding(choices, True, visible)


def _endpoint(node, col, table, sources, schema, norm):
    # The opposite endpoint and source order are fixed. Do not infer a new JOIN.
    eq = col.parent
    if not isinstance(eq, exp.EQ) or schema.single_column_fks is None:
        return None
    other = eq.right if eq.left is col else eq.left
    if not isinstance(other, exp.Column) or len(other.parts) != 2 or other.is_star:
        return None
    term = eq
    while isinstance(term.parent, (exp.Paren, exp.And)):
        term = term.parent
    join = term.parent
    if (
        not isinstance(join, exp.Join)
        or join.parent is not node
        or join.args.get("on") is not term
        or not isinstance(join.this, exp.Table)
    ):
        return None
    peer = sources.get(norm(other.table))
    if not isinstance(peer, exp.Table) or peer.db or peer.catalog:
        return None
    tables = [t for t in schema.columns if norm(t) == norm(peer.name)]
    if len(tables) != 1 or tables[0] == table:
        return None
    target = tables[0]
    if not any(c.casefold() == other.name.casefold() for c in schema.columns[target]):
        return None
    left, right = norm(col.table), norm(other.table)
    joined = norm(join.this.alias_or_name)
    prefix = join_chain(node, norm is str.lower, join)
    visible = joined in (left, right) and (right if joined == left else left) in prefix
    edges = []
    for edge in schema.foreign_keys:
        if not schema.supports_fk(edge):
            continue
        for (t, c), (u, d) in (edge, edge[::-1]):
            if t == table and c in schema.columns[t] and d:
                edges.append((c, (u, d.casefold())))
    return solve_endpoint(edges, (target, other.name.casefold()), visible)


def _binding(sql, dialect, schema, e, i, scope, sources, peer):
    ctx = e.context
    ref = ctx.get("reference") if dialect == "mysql" else e.target
    if not ref or ctx.get("keep_role"):
        return None
    parts = reference_parts(ref)
    if len(parts) != 2 or not all(parts):
        return None
    role, name = parts
    norm = str.lower if dialect == "sqlite" or schema.lower_case_table_names else str
    src = sources.get(norm(role))
    if not isinstance(src, exp.Table) or src.db or src.catalog:
        return None
    key = ctx.get("binding_key", ())
    if dialect == "mysql" and (len(key) != 4 or key[0] != key[1]):
        return None
    table = schema.table_key(src.name)
    if dialect == "sqlite":
        tables = [t for t in schema.columns if t.casefold() == table.casefold()]
        if len(tables) != 1:
            return None
        table = tables[0]
    catalog = schema.columns.get(table, ())
    if not catalog or any(c.casefold() == name.casefold() for c in catalog):
        return None
    node = scope.expression
    cols = [
        c
        for c in scope.find_all(exp.Column)
        if c.find_ancestor(exp.Select) is node
        and norm(c.table) == norm(role)
        and c.name.casefold() == name.casefold()
    ]
    if not cols or any(c.is_star or len(c.parts) != 2 or column_key(c) != ref for c in cols):
        return None
    if any(c.find_ancestor(exp.Join, exp.Select) is not node for c in cols):
        if len(cols) != 1 or peer is not None or ctx.get("qualifier_owners"):
            return None
        endpoint = _endpoint(node, cols[0], table, sources, schema, norm)
        if not endpoint:
            return None
        sql2 = _substitute(sql, cols, role, endpoint, dialect)
        return LocalPatch(sql, sql2, "fk_endpoint", i, ref, f"{role}.{endpoint}") if sql2 else None
    locations = {id(c) for c in cols}
    if scope.parent and any(
        not item.alias and any(id(c) in locations for c in item.find_all(exp.Column))
        for item in node.expressions
    ):
        return None
    owners = ctx.get("qualifier_owners", ())
    owner_token = None
    if peer is not None and not _same_sources(node, peer):
        return None
    if peer is not None and not owners:
        if not isinstance(e.candidates, (list, tuple)) or len(e.candidates) != 1:
            return None
        hint = _draft_name(cols, node, peer, role)
        # One suggestion in a draft does not disambiguate a catalog menu.
        # Other choices still go through the structured proposer.
        if not hint:
            return None
        choices = [
            (role, c)
            for c in catalog
            if c.casefold() == hint and e.candidates[0] in (f"{role}.{c}", f"{src.name}.{c}")
        ]
        action = "extract_binding"
    elif owners:
        if len(owners) != 1 or e.error_type != "COLUMN_NOT_FOUND":
            return None
        dest = sources.get(norm(owners[0]))
        if (
            not isinstance(dest, exp.Table)
            or dest.db
            or dest.catalog
            or dest is src
            or schema.table_key(dest.name) == table
        ):
            return None
        choices = [
            (dest.alias_or_name, c)
            for c in schema.columns.get(schema.table_key(dest.name), ())
            if c.casefold() == name.casefold()
        ]
        owner_token = (dest.args["alias"].this if dest.alias else dest.this).sql(dialect=dialect)
        if (
            peer is not None
            and _draft_name(cols, node, peer, dest.alias_or_name) != name.casefold()
        ):
            return None
        action = "qualifier" if peer is None else "extract_qualifier"
    else:
        # Only ASCII underscore/camel spelling differences, no fuzzy matching.
        folded = name.replace("_", "").casefold()
        if not name.isascii() or not folded.isalnum() or len(folded) < 4:
            return None
        choices = [
            (role, c) for c in catalog if c.isascii() and c.replace("_", "").casefold() == folded
        ]
        action = "spelling"
    selected = unique_binding(choices, not ctx.get("diagnostic_only"), bool(cols))
    if not selected:
        return None
    changed = _substitute(sql, cols, *selected, dialect, owner_token)
    if changed:
        return LocalPatch(sql, changed, action, i, ref, ".".join(selected))


def _group(sql, e, i, scope, peer):
    node = scope.expression
    old, new = node.args.get("group"), peer.args.get("group")
    if (
        not old
        or not new
        or not old.expressions
        or any(v for g in (old, new) for k, v in g.args.items() if k != "expressions")
    ):
        return None

    def keys(g):
        return [
            (c.table, c.name.casefold())
            for c in g.expressions
            if isinstance(c, exp.Column) and not (c.db or c.catalog or c.is_star)
        ]

    xs, ys = keys(old), keys(new)
    if len(xs) != len(old.expressions) or len(ys) != len(new.expressions):
        return None
    table, name = e.context.get("table", ""), e.context.get("column")
    if not name or not group_witness(
        xs,
        ys,
        (table, name.casefold()),
        _group_roles(node) == _group_roles(peer),
        not e.context.get("diagnostic_only"),
    ):
        return None
    span = _span(sql, old.expressions[-1].this)
    if not span:
        return None
    col = exp.column(name, table=table or None, quoted=True).sql(dialect="mysql")
    changed = sql[: span[1]] + ", " + col + sql[span[1] :]
    return LocalPatch(sql, changed, "extract_group", i, "GROUP BY", col)


def local_patch(sql, errors, schema, dialect, draft=None):
    """Fail closed on conflicting evidence, uncertain scope or unsupported edit families."""
    if dialect not in ("mysql", "sqlite") or (draft is not None and dialect != "mysql"):
        return None
    if any(
        e.context.get("lookup_plans")
        or e.context.get("heuristic_join")
        or "recursive_slot" in e.context
        or e.error_type
        in {
            "TABLE_NOT_FOUND",
            "CTE_COLUMN_ALIAS_MISMATCH",
            "SET_ARITY_MISMATCH",
            "DUPLICATE_ALIAS",
            "COLUMN_AMBIGUOUS",
            "JOIN_SOURCE_NOT_VISIBLE",
        }
        for e in errors
    ):
        return None
    relevant = [
        e
        for e in errors
        if not e.context.get("diagnostic_only")
        and (
            e.error_type == "COLUMN_NOT_FOUND"
            or (dialect == "sqlite" and e.error_type == "COLUMN_NOT_FOUND_NEEDS_JOIN")
            or (draft is not None and e.error_type == "GROUP_BY_INCONSISTENCY")
        )
    ]
    if not relevant:
        return None
    try:
        tree = _single(sql, dialect)
        if tree is None:
            return None
        fold = dialect == "sqlite" or schema.lower_case_table_names
        blocks, bad = scope_sources(tree, fold)
        if bad or (dialect == "sqlite" and len(blocks) != 1):
            return None
        peers = {}
        if draft is not None:
            other, bad = scope_sources(_single(draft, dialect), fold)
            if bad:
                return None
            peers = {block_path(s): s.expression for s in other}
        patches = {}
        for i, (scope, sources) in enumerate(blocks.items()):
            if not isinstance(scope.expression, exp.Select):
                continue
            path = block_path(scope)
            peer = peers.get(path)
            if draft is not None and not isinstance(peer, exp.Select):
                continue
            for e in relevant:
                if e.error_type == "GROUP_BY_INCONSISTENCY":
                    if path != tuple(e.context.get("scope_path", ())):
                        continue
                    patch = _group(sql, e, i, scope, peer)
                else:
                    if dialect == "mysql" and e.context.get("scope_index") != i:
                        continue
                    patch = _binding(sql, dialect, schema, e, i, scope, sources, peer)
                if patch and patch.sql != draft:
                    patches[patch.sql] = patch
        if len(patches) == 1:
            (patch,) = patches.values()
            if not check_frame(
                sql, patch.sql, dialect, errors, allow_restructure=False, certified_lift=False
            ):
                return patch
    except (SqlglotError, ValueError, IndexError, KeyError, RecursionError):
        return None
    return None
