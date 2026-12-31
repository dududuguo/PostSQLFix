"""MySQL FK proposals. Rebuild diagnosed blocks, then compare the entire AST."""

from sqlglot import exp

from postsqlfix.core.mysql_reference import column_key, reference_parts
from postsqlfix.validation.bindings import block_path, join_chain, protected_output, scope_sources


def _hop(join, left, right, table, source, norm):
    """Match one ordinary inner equijoin, allowing aliases and reversed equality."""
    node = join.this
    if not isinstance(node, exp.Table) or not isinstance(node.this, exp.Identifier):
        return None
    if (
        join.kind not in ("", "INNER")
        or node.alias_column_names
        or any(v for k, v in join.args.items() if k not in {"this", "on", "kind"})
        or any(v for k, v in node.args.items() if k not in {"this", "alias"})
    ):
        return None
    name, alias = norm(node.name), node.alias_or_name
    physical = source.get(norm(alias))
    if name != norm(table) or not isinstance(physical, exp.Table) or norm(physical.name) != name:
        return None
    on = join.args.get("on")
    eq = on.unnest() if on is not None else None
    if not isinstance(eq, exp.EQ):
        return None
    cols = [e.unnest() for e in (eq.left, eq.right)]
    if not all(
        isinstance(c, exp.Column)
        and c.table
        and not c.db
        and not c.catalog
        and isinstance(c.this, exp.Identifier)
        for c in cols
    ):
        return None
    actual = {(norm(c.table), c.name.casefold()) for c in cols}
    expected = {(norm(left[0]), left[1].casefold()), (norm(alias), right.casefold())}
    return alias if actual == expected and len(actual) == 2 else None


def path_anchor(roles, reference, folded):
    """Distinguish repeated roles only by the reported local qualifier."""
    if len(roles) == 1:
        return roles[0]
    parts = reference_parts(reference)
    if len(parts) != 2:
        return None
    norm = str.lower if folded else str
    names = [a for a in roles if norm(a) == norm(parts[0])]
    return names[0] if len(names) == 1 else None


def _destination(route, extra, refs, original, updated, block, folded, position, local=()):
    if not route or len(route) != len(extra):
        return None
    norm = str.lower if folded else str
    first = route[0][0][0]
    roles = [
        alias
        for alias, node in original.items()
        if isinstance(node, exp.Table) and norm(node.name) == norm(first)
    ]
    if not roles:
        return None
    anchor = path_anchor(roles, column_key(refs[0]), folded)
    if position:
        visible = join_chain(block, folded, block.args["joins"][position - 1])
    else:
        first_from = block.args.get("from") or block.args.get("from_")
        visible = {norm(first_from.this.alias_or_name)} if first_from else set()
    if anchor not in roles or anchor not in visible:
        return None
    occupied = set(original)
    # A fresh binder must not silently capture an old correlated reference.
    occupied.update(
        norm(c.table) for c in block.find_all(exp.Column) if c.table and id(c) not in local
    )
    for ((_, left), (table, right)), join in zip(route, extra):
        anchor = _hop(join, (anchor, left), right, table, updated, norm)
        if not anchor or norm(anchor) in occupied:
            return None
        occupied.add(norm(anchor))
    return anchor


def _independent_left(join, visible, norm):
    """The old nullable branch may depend on its prefix, never on the new path."""
    table = join.this
    if (
        join.side != "LEFT"
        or join.kind not in ("", "OUTER")
        or not isinstance(table, exp.Table)
        or not isinstance(table.this, exp.Identifier)
        or any(v for k, v in join.args.items() if k not in {"this", "side", "kind", "on"})
        or any(v for k, v in table.args.items() if k not in {"this", "alias", "db", "catalog"})
    ):
        return False
    right = norm(table.alias_or_name)
    if not right or right in visible:
        return False

    def role(node):
        if (
            isinstance(node, exp.Column)
            and node.table
            and not node.db
            and not node.catalog
            and isinstance(node.this, exp.Identifier)
        ):
            return norm(node.table)
        return None

    key = False
    pending = [join.args.get("on")]
    while pending:
        atom = pending.pop()
        if isinstance(atom, exp.Paren):
            pending.append(atom.this)
        elif isinstance(atom, exp.And):
            pending.extend((atom.left, atom.right))
        elif isinstance(atom, exp.EQ):
            a, b = role(atom.left), role(atom.right)
            if (a == right and b in visible) or (a in visible and b == right):
                key = True
            elif not (
                (a == right and isinstance(atom.right, exp.Literal))
                or (b == right and isinstance(atom.left, exp.Literal))
            ):
                return False
        elif not (
            isinstance(atom, exp.In)
            and role(atom.this) == right
            and atom.expressions
            and all(isinstance(x, exp.Literal) for x in atom.expressions)
            and not any(v for k, v in atom.args.items() if k not in {"this", "expressions"})
        ):
            return False
    return key


def _on_endpoint(col, join, block, folded):
    """Only a broken prefix-side endpoint of a plain INNER equality is writable."""
    if (
        join.parent is not block
        or join.side
        or join.kind not in ("", "INNER")
        or not isinstance(join.this, exp.Table)
        or not isinstance(join.args.get("on"), exp.EQ)
    ):
        return False
    eq = join.args["on"]
    if col is not eq.left and col is not eq.right:
        return False
    other = eq.right if col is eq.left else eq.left
    norm = str.lower if folded else str
    role = norm(join.this.alias_or_name)
    return (
        isinstance(other, exp.Column)
        and len(other.parts) == len(col.parts) == 2
        and not other.is_star
        and norm(other.table) == role
        and norm(col.table) != role
        and norm(col.table) in join_chain(block, folded, join)
    )


def _placement(block, proposed, match, terminal, folded, refs):
    """Insertion may shift a later role index only if no active keys survive."""
    original = block.args.get("joins") or []
    count = len(proposed) - len(original)
    if count <= 0:
        return None
    pos = next(
        (i for i, old in enumerate(original) if not match(old, proposed[i], {})), len(original)
    )
    if pos < len(original):
        if not terminal:
            return None
        # A diagnosed ON endpoint must see its new binder at that exact
        # join. Later joins are not crossed by moving an independent edit.
        if any(_on_endpoint(c, original[pos], block, folded) for c in refs):
            return pos, proposed[pos : pos + count]
        norm = str.lower if folded else str
        first = block.args.get("from") or block.args.get("from_")
        visible = (
            join_chain(block, folded, original[pos - 1])
            if pos
            else {norm(first.this.alias_or_name)}
            if first
            else set()
        )
        for j in original[pos:]:
            inner = (
                not j.side
                and j.kind in ("", "INNER")
                and isinstance(j.args.get("on"), exp.EQ)
                and isinstance(j.this, exp.Table)
            )
            if not inner and not _independent_left(j, visible, norm):
                return None
            visible.add(norm(j.this.alias_or_name))
    return pos, proposed[pos : pos + count]


def _restore_sites(scope, peer, errors, ctx, path, alias, local, pos):
    """Check the same source, target and route at every diagnosed use."""
    from postsqlfix.repair.frame import _at_path

    columns = dict(ctx["fk_columns"])
    norm = str.lower if ctx.get("fold_aliases") else str
    added = [columns[t] for _, (t, _) in path]
    grants = {
        e.context["reference"]: e.context
        for e in errors
        if e.error_type == "COLUMN_NOT_FOUND_NEEDS_JOIN"
        and not e.context.get("diagnostic_only")
        and e.context.get("scope_path") == ctx["scope_path"]
        and e.context.get("binding_key", ())[:3] == ctx["binding_key"][:3]
        and (path in e.context.get("fk_paths", ()) or path in e.context.get("fk_direct", ()))
    }
    chosen, patches = {}, []
    for col in scope.expression.find_all(exp.Column):
        ref = column_key(col)
        name = col.name.casefold()
        direct = col.find_ancestor(exp.Select) is scope.expression
        if not direct or ref not in grants:
            if not col.table and id(col) not in local and any(name in names for names in added):
                return False  # The addition could shadow a bare or correlated input.
            continue
        join = col.find_ancestor(exp.Join, exp.Select)
        if protected_output(scope, col):
            return False
        address = []
        node = col
        while node is not scope.expression:
            address.append((node.arg_key, node.index))
            node = node.parent
        if isinstance(join, exp.Join):
            if join.parent is not scope.expression or join.index is None:
                return False
            address[-1] = ("joins", join.index + (len(path) if join.index >= pos else 0))
        use = _at_path(peer.expression, reversed(address))
        if not isinstance(use, exp.Column) or use.db or use.catalog or use.is_star:
            return False
        grant = grants[ref]
        key = grant["binding_key"]
        # A listed path permits corrections to distinct keys. It never
        # requires all those keys to be fixed together. An untouched
        # qualified reference keeps its old owner after this fresh JOIN.
        if grant.get("fk_named"):
            # The new source resolves an existing qualified read. It does
            # not license renaming the qualifier or changing its column.
            if norm(col.table) != norm(alias) or (col.table, col.name) != (use.table, use.name):
                return False
            chosen[key] = (norm(alias), name)
            continue
        if col.table and (col.table, col.name) == (use.table, use.name):
            if chosen.setdefault(key, None) is not None:
                return False
            continue
        if isinstance(join, exp.Join) and (
            join.index != pos
            or not _on_endpoint(col, join, scope.expression, ctx.get("fold_aliases"))
        ):
            return False
        dest = (norm(use.table), use.name.casefold())
        if chosen.setdefault(key, dest) != dest:
            return False
        target = grant["fk_target"][1].casefold()
        if not use.table:
            if col.table or name != target or use.name != col.name:
                return False
            if sum(name in names for names in added) != 1:
                return False
        elif norm(use.table) == norm(alias) and use.name.casefold() == target:
            patches.append((col, use))
        else:
            return False
    if chosen.get(ctx["binding_key"]) is None:
        return False
    for col, use in patches:
        col.set("table", use.args["table"].copy())
        col.set("this", use.this.copy())
    return True


def _rebuild_block(scope, peer, old, new, permissions, errors, match, terminal, folded):
    from postsqlfix.repair.frame import _at_path

    block = scope.expression
    norm = str.lower if folded else str
    if (
        not isinstance(block, exp.Select)
        or not isinstance(peer.expression, exp.Select)
        or block_path(scope) != block_path(peer)
        or any(isinstance(x, exp.Star) for x in block.expressions)
    ):
        return False
    original = block.args.get("joins") or []
    seen = set()
    for ctx in permissions:
        ref = ctx.get("reference")
        if (
            not ref
            or ref in seen
            or len(reference_parts(ref)) > 2
            or block_path(scope) != ctx.get("scope_path")
            or len(ctx.get("binding_key", ())) != 4
        ):
            continue
        seen.add(ref)
        refs = [
            col
            for col in scope.find_all(exp.Column)
            if col.find_ancestor(exp.Select) is block and column_key(col) == ref
        ]
        named = ctx.get("fk_named")
        if not refs or (not named and refs[0].table and norm(refs[0].table) not in old[scope]):
            continue
        placement = _placement(
            block, peer.expression.args.get("joins") or [], match, terminal, folded, refs
        )
        if not placement:
            continue
        pos, extra = placement
        table, column = ctx["fk_target"]
        local = {id(_at_path(block, address)) for address in ctx.get("fk_local_sites", ())}
        if named:
            if not terminal or norm(refs[0].table) != norm(table) or pos != len(original):
                continue
            local.update(map(id, refs))
        for path in (*ctx["fk_paths"], *ctx.get("fk_direct", ())):
            if not path:
                continue
            if path[-1][1][0] != table and not (
                (
                    path in ctx.get("fk_extra", ())
                    or (len(path) == 1 and path in ctx.get("fk_direct", ()))
                )
                and column.casefold() == refs[0].name.casefold()
            ):
                continue
            alias = _destination(
                path, extra, refs, old[scope], new[peer], block, folded, pos, local
            )
            if not alias:
                continue
            if not _restore_sites(scope, peer, errors, ctx, path, alias, local, pos):
                continue
            block.set("joins", [*original[:pos], *(j.copy() for j in extra), *original[pos:]])
            return True
    return False


def fk_change(before, after, errors, match, terminal=False):
    """Require an exact per-block grant. A batch may only close disjoint blocks."""
    by_index = {}
    modes = set()
    for error in errors:
        ctx = error.context
        index = ctx.get("scope_index")
        if (
            error.error_type == "COLUMN_NOT_FOUND_NEEDS_JOIN"
            and ctx.get("fk_paths")
            and not ctx.get("diagnostic_only")
            and type(index) is int
        ):
            modes.add(bool(ctx.get("fold_aliases")))
            by_index.setdefault(index, []).append(ctx)
    if len(modes) != 1:
        return False
    folded = modes.pop()
    rebuilt = before.copy()
    old, old_error = scope_sources(rebuilt, folded)
    new, new_error = scope_sources(after, folded)
    if old_error or new_error or len(old) != len(new):
        return False
    edits = []
    for i, (scope, peer) in enumerate(zip(old, new)):
        old_count = len(scope.expression.args.get("joins") or [])
        new_count = len(peer.expression.args.get("joins") or [])
        if old_count == new_count:
            continue
        if new_count < old_count or i not in by_index:
            return False
        edits.append((i, scope, peer))
    if not edits:
        return False
    if len(edits) > 1:
        if not terminal:
            return False
        # Restrict the batch to pairwise disjoint SELECTs reading base
        # relations. No modified producer can feed another modified block.
        paths = [block_path(s) for _, s, _ in edits]
        if any(
            a == b[: len(a)] for i, a in enumerate(paths) for j, b in enumerate(paths) if i != j
        ) or any(not isinstance(t, exp.Table) for _, s, _ in edits for t in old[s].values()):
            return False
    for i, scope, peer in edits:
        if not _rebuild_block(scope, peer, old, new, by_index[i], errors, match, terminal, folded):
            return False
    return match(rebuilt, after, {})
