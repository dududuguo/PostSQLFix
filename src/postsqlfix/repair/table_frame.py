"""Reconstruct a MySQL missing-table repair without trusting proposal text."""

from sqlglot import exp

from postsqlfix.validation.bindings import block_path, scope_sources, visible_entries


def _owner(scope, col, name, sources, fold):
    return next(
        (s for s, entries in visible_entries(scope, col, sources, fold) if name in entries), None
    )


def rebind_tables(before, after, errors):
    """Build the allowed AST, or None if no consistent catalog substitution exists.

    The original AST may be cached. Mutate a private copy only. The caller
    compares the reconstructed statement with the entire proposed statement.
    """
    missing = [e for e in errors if e.error_type == "TABLE_NOT_FOUND" and e.target]
    if not missing:
        return None
    fold = missing[0].context.get("fold_aliases", False)
    norm = str.lower if fold else str
    catalog = {norm(t) for t in missing[0].context.get("catalog_tables", ())}
    names = {norm(e.target) for e in missing}
    expected = before.copy()
    old, error = scope_sources(expected, fold)
    new, other_error = scope_sources(after, fold)
    if error or other_error or len(old) != len(new):
        return None

    by_path = {block_path(s): s for s in new}
    mates, replacements, policies, renamed = {}, {}, {}, {}
    for scope, entries in old.items():
        peer = by_path.get(block_path(scope))
        if peer is None or len(peer.tables) != len(scope.tables):
            return None
        mates[scope] = peer
        for src, dst in zip(scope.tables, peer.tables):
            name, role = norm(src.name), norm(src.alias_or_name)
            if name not in names or entries.get(role) is not src:
                continue  # A shadowing WITH binding is not the missing table.
            target = norm(dst.name)
            if replacements.setdefault(name, target) != target:
                return None
            if target == name:
                continue
            if (
                target not in catalog
                or src.db
                or src.catalog
                or dst.db
                or dst.catalog
                or not isinstance(dst.this, exp.Identifier)
                or new[peer].get(norm(dst.alias_or_name)) is not dst
            ):
                return None  # Including capture of a physical name by a CTE.
            if not src.alias:
                preserve = bool(dst.alias)
                if policies.setdefault(name, preserve) != preserve:
                    return None
                if preserve:
                    if dst.alias != src.name:
                        return None
                    src.set("alias", exp.TableAlias(this=src.this.copy()))
                else:
                    renamed[scope, role] = dst.name
            src.set("this", dst.this.copy())

    if not any(k != v for k, v in replacements.items()):
        return None
    if renamed:
        # A qualifier must reach the same declaration on both sides. This
        # catches inner shadowing as well as previously unresolved names
        # captured by the replacement in a correlated subquery.
        for scope in old:
            mate = mates[scope]
            for col, candidate in zip(scope.find_all(exp.Column), mate.find_all(exp.Column)):
                if not col.table:
                    continue
                role = norm(col.table)
                origin = _owner(scope, col, role, old, fold)
                dest = renamed.get((origin, role))
                new_owner = _owner(mate, candidate, norm(dest) if dest else role, new, fold)
                if new_owner is not mates.get(origin):
                    return None
                if dest:
                    if col.db or col.catalog:
                        return None
                    col.set("table", exp.to_identifier(dest))
    return expected
