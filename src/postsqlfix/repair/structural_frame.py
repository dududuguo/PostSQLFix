"""Compare the parsed source and proposal using source-local edit permissions.

Paths include every SQLGlot argument and list index, including CTEs, nested
queries and set arms. Keep these addresses local to one attempt. They are
not the fault keys that the monitor transports between states.
"""

from itertools import zip_longest

from sqlglot import exp

from postsqlfix.core.cqs import sqlite_name
from postsqlfix.validation.bindings import (
    expression_path,
    join_chain,
    local_column_sites,
    scope_sources,
)

BINDINGS = frozenset(
    {
        "COLUMN_NOT_FOUND",
        "COLUMN_NOT_FOUND_NEEDS_JOIN",
        "TABLE_NOT_IN_FROM",
        "COLUMN_AMBIGUOUS",
        "JOIN_SOURCE_NOT_VISIBLE",
    }
)
_PROTECTED = frozenset(
    {
        "where",
        "having",
        "qualify",
        "on",
        "using",
        "group",
        "order",
        "limit",
        "offset",
        "distinct",
        "windows",
        "partition_by",
    }
)


def cells(root, *, protected_only=False, omitted=()):
    """A lossless walk of the structural arguments under comparison.

    A column is a single replaceable subtree. Everything else, including
    scalar type, literal value and argument position, remains observable.
    Never use SQLGlot hashes as equality or mutate the cached trees.
    """
    pending = [((), root, not protected_only)]
    while pending:
        path, node, inside = pending.pop()
        if path in omitted:
            continue
        if (
            isinstance(node, exp.Column)
            and all(isinstance(part, exp.Identifier) for part in node.parts)
            and not any(
                v for k, v in node.args.items() if k not in {"this", "table", "db", "catalog"}
            )
        ):
            if inside:
                yield path, ("column", tuple((p.name, p.quoted) for p in node.parts))
        elif isinstance(node, exp.Expression):
            if inside:
                yield path, ("node", node.key)
            for key in sorted(node.args, reverse=True):
                value = node.args[key]
                if value is None:
                    continue
                keep = inside or key in _PROTECTED
                if isinstance(value, list):
                    for index in reversed(range(len(value))):
                        pending.append((path + ((key, index),), value[index], keep))
                else:
                    pending.append((path + ((key, None),), value, keep))
        elif inside:
            yield path, (type(node).__name__, node)


def first_denied(before, after, allowed):
    """Structural.AST.compare. Both the address and the two values matter."""
    for index, (left, right) in enumerate(zip_longest(before, after)):
        if left is None or right is None:
            return (left or right)[0]
        path, value = left
        if path != right[0] or (value != right[1] and not allowed(index, left, right)):
            return path
    return None


def at_path(tree, path):
    """Follow a source address. A missing node carries no permission."""
    for key, index in path:
        if not isinstance(tree, exp.Expression):
            return None
        tree = tree.args.get(key)
        if index is not None:
            if not isinstance(tree, list) or not 0 <= index < len(tree):
                return None
            tree = tree[index]
    return tree


def _owner(root, error, norm):
    owner = root
    for name in error.context.get("scope_path", ()):
        if not isinstance(name, str):
            return at_path(owner, error.context["scope_path"])
        matches = [cte.this for cte in owner.ctes if norm(cte.alias) == norm(name)]
        if len(matches) != 1:
            return None
        owner = matches[0]
    return owner


def _sites(root, errors, norm):
    for error in errors:
        if error.error_type not in BINDINGS or error.context.get("diagnostic_only"):
            continue
        owner = _owner(root, error, norm)
        if owner is None:
            continue
        for local, ref in error.context.get("edit_sites", ()):
            col = at_path(owner, local)
            if not isinstance(col, exp.Column) or col.is_star:
                continue
            if tuple(norm(p.name) for p in col.parts) != tuple(map(norm, ref)):
                continue
            block = col.find_ancestor(exp.Select)
            if block is not None:
                yield expression_path(col), expression_path(block), error.error_type, col


def _order_uses(before, after, sites, norm):
    """An unaliased SELECT column exports its name to this block's ORDER BY.
    A use may follow that exact replacement, never an unrelated output.
    """
    for path, scope, _, col in sites:
        if path[:-1] != scope or path[-1][0] != "expressions":
            continue
        old = at_path(before, scope)
        new = at_path(after, path)
        order = old.args.get("order")
        if not order or not isinstance(new, exp.Column) or new.is_star:
            continue
        outputs = [norm(e.output_name) for e in old.expressions]
        if outputs.count(norm(col.name)) != 1 or norm(col.name) == norm(new.name):
            continue
        for item in order.expressions:
            ref = item.this
            if isinstance(ref, exp.Column) and not ref.table and norm(ref.name) == norm(col.name):
                yield expression_path(ref), norm(new.name)


def _group_edits(before, after, errors, norm):
    """Undo only diagnosed grouping edits before comparing the entire statement."""
    grants = {}
    for e in errors:
        if e.error_type != "GROUP_BY_INCONSISTENCY" or e.context.get("diagnostic_only"):
            continue
        owner = _owner(before, e, norm)
        if not isinstance(owner, exp.Select) or not e.context.get("column"):
            continue
        key = norm(e.context.get("table") or ""), norm(e.context["column"])
        grants.setdefault(expression_path(owner), set()).add(key)
    aligned = after.copy()
    for path, keys in grants.items():
        source = at_path(before, path)
        dest = at_path(aligned, path)
        if not isinstance(dest, exp.Select):
            return None
        wrapped = set()
        for original, candidate in zip(source.expressions, dest.expressions):
            col = original.unalias()
            agg = candidate.unalias()
            if not isinstance(col, exp.Column) or not isinstance(agg, exp.AggFunc):
                continue
            key = norm(col.table), norm(col.name)
            if (
                key not in keys
                or col.db
                or col.catalog
                or col.is_star
                or not isinstance(agg.this, exp.Column)
                or any(v for k, v in agg.args.items() if k != "this")
                or list(cells(agg.this)) != list(cells(col))
            ):
                return None
            wrapped.add(key)
            agg.replace(col.copy())
        keys.difference_update(wrapped)
        old = source.args.get("group")
        group = dest.args.get("group")
        if not group:
            continue
        if any(v for g in (old, group) if g for k, v in g.args.items() if k != "expressions"):
            continue
        previous = old.expressions if old else []
        if len(group.expressions) <= len(previous):
            continue
        kept = []
        for item in group.expressions:
            if len(kept) < len(previous) and list(cells(item)) == list(cells(previous[len(kept)])):
                kept.append(item)
                continue
            if not isinstance(item, exp.Column) or item.is_star or item.db or item.catalog:
                return None
            key = norm(item.table), norm(item.name)
            if key not in keys or item in previous:
                return None
            keys.remove(key)
        if len(kept) != len(previous):
            return None
        dest.set("group", old.copy() if old else None)
    return aligned


def _parents(join, visible, norm):
    """Each newly inserted source must connect back to an earlier role.
    Keep extra predicates and unrelated sources out of the insertion.
    """
    table = join.this
    if (
        not isinstance(table, exp.Table)
        or not isinstance(table.this, exp.Identifier)
        or table.db
        or table.catalog
        or table.alias_column_names
        or join.kind not in ("", "INNER")
        or join.side not in ("", "LEFT")
        or any(v for k, v in join.args.items() if k not in {"this", "kind", "side", "on"})
        or any(v for k, v in table.args.items() if k not in {"this", "alias"})
    ):
        return None
    role = norm(table.alias_or_name)
    if not role or role in visible:
        return None
    parents = set()
    pending = [join.args.get("on")]
    while pending:
        node = pending.pop()
        if isinstance(node, exp.Paren):
            pending.append(node.this)
        elif isinstance(node, exp.And):
            pending.extend((node.left, node.right))
        elif isinstance(node, exp.EQ):
            pair = [node.left.unnest(), node.right.unnest()]
            if not all(
                isinstance(c, exp.Column) and len(c.parts) == 2 and not c.is_star for c in pair
            ):
                return None
            roles = {norm(c.table) for c in pair}
            if role not in roles or len(roles) != 2 or not (roles - {role}) <= visible:
                return None
            parents.update(roles - {role})
        else:
            return None
    return (role, parents) if parents else None


def _extensions(before, after, sites, norm, schema, links=None):
    """Compare the rest of the AST after isolating each evidenced addition."""
    omitted = set()
    owners = None
    for block in before.find_all(exp.Select):
        path = expression_path(block)
        other = at_path(after, path)
        if not isinstance(other, exp.Select):
            return None
        old = block.args.get("joins") or []
        new = other.args.get("joins") or []
        if len(new) <= len(old):
            continue
        if schema is None or any(isinstance(e, exp.Star) for e in block.expressions):
            return None
        if owners is None:
            sources, err = scope_sources(before)
            proposed, new_err = scope_sources(after, norm is sqlite_name)
            if err or new_err:
                return None
            owners = {id(s.expression): s for s in sources}
            providers = {id(s.expression): entries for s, entries in proposed.items()}
        if id(block) not in owners or id(other) not in providers:
            return None
        local = [
            (p, col)
            for p, scope, kind, col in sites
            if scope == path
            and kind in {"COLUMN_NOT_FOUND_NEEDS_JOIN", "TABLE_NOT_IN_FROM", "COLUMN_NOT_FOUND"}
        ]
        if not local:
            return None
        first = block.args.get("from") or block.args.get("from_")
        if first is None:
            return None
        visible = {norm(t.alias_or_name) for t in [first.this, *(j.this for j in old)]}
        edges = {}
        for i in range(len(old), len(new)):
            join = new[i]
            edge = _parents(join, visible, norm)
            if not edge or not schema.has_table(join.this.name):
                return None
            if links is not None and not links.supports_append(other, i):
                return None
            role, parents = edge
            if providers[id(other)].get(role) is not join.this:
                return None
            visible.add(role)
            edges[role] = (join.this.name, parents)
            omitted.add(path + (("joins", i),))
        # A new role must not capture a reference previously resolved in
        # an outer scope. A bare reference can also be shadowed by a new key.
        active = {id(c) for _, c in local}
        # An inner binding with its own provider cannot be captured by a
        # new outer table. Correlated and unresolved uses remain protected.
        for site in local_column_sites(owners[id(block)], sources, schema):
            active.add(id(at_path(block, site)))
        for col in block.find_all(exp.Column):
            if id(col) in active:
                continue
            if col.table:
                if norm(col.table) in edges:
                    return None
            elif any(schema.has_column(table, col.name) for table, _ in edges.values()):
                return None
        used = set()
        for site, _ in local:
            new_col = at_path(after, site)
            if not isinstance(new_col, exp.Column) or new_col.is_star:
                continue
            matching = {
                alias
                for alias, (table, _) in edges.items()
                if (not new_col.table or norm(new_col.table) == alias)
                and schema.has_column(table, new_col.name)
            }
            if len(matching) == 1:
                used.update(matching)
        for role in reversed(edges):
            if role not in used:
                return None
            used.update(edges[role][1])
    return omitted


def compare_edits(before, after, dialect, errors, schema, allow_restructure):
    """Keep binding authority local, including when a new JOIN is needed."""
    kinds = {e.error_type for e in errors if not e.context.get("diagnostic_only")}
    if errors and not kinds:
        return ["diagnostics alone do not authorize a SQL rewrite"]
    norm = sqlite_name if dialect == "sqlite" else str
    if "GROUP_BY_INCONSISTENCY" in kinds:
        after = _group_edits(before, after, errors, norm)
        if after is None:
            return ["expected only diagnosed grouping edits in their original scope"]
    sites = list(_sites(before, errors, norm))
    grants = {}
    for path, scope, kind, col in sites:
        grants.setdefault(path, (scope, set(), col))[1].add(kind)
    order_uses = dict(_order_uses(before, after, sites, norm))
    binding = bool(kinds & BINDINGS) or "TABLE_NOT_FOUND" in kinds
    omitted = set()
    links = None
    if (
        binding
        and dialect == "postgres"
        and schema is not None
        and schema.single_column_fks is not None
    ):
        from postsqlfix.repair.key_constraints import compatible_keys
        from postsqlfix.repair.role_paths import Links

        links = Links(schema)
        if not compatible_keys(before, after, sites, links):
            return ["binding does not preserve a catalog key across the comparison"]
    if binding and allow_restructure:
        omitted = _extensions(before, after, sites, norm, schema, links)
        if omitted is None:
            return ["a new JOIN must connect to a diagnosed reference in its own scope"]
    replacements = {}
    for path, (scope, _, col) in grants.items():
        updated = at_path(after, path)
        if not isinstance(updated, exp.Column):
            return ["expected a column at the diagnosed position"]
        key = scope, tuple(norm(p.name) for p in col.parts)
        dest = tuple(norm(p.name) for p in updated.parts)
        if replacements.setdefault(key, dest) != dest:
            return ["inconsistent replacement of the same reference in one scope"]

    def allowed(_, left, right):
        path, atom = left
        value = right[1]
        if atom[0] != "column" or value[0] != "column":
            return False
        dest = tuple(norm(name) for name, _ in value[1])
        if path in order_uses:
            return dest == (order_uses[path],)
        if path not in grants:
            return False
        scope, kinds_at_site, col = grants[path]
        if not dest or len(dest) > 2 or not dest[-1]:
            return False
        if kinds_at_site != {"COLUMN_NOT_FOUND"} and dest[-1] != norm(col.name):
            return False
        key = scope, tuple(norm(p.name) for p in col.parts)
        return replacements[key] == dest

    # PostgreSQL operator templates have their own exact replay. A failed
    # template must never fall back to an unrestricted SELECT list.
    full_tree = dialect == "postgres" or binding or "GROUP_BY_INCONSISTENCY" in kinds
    blocked = first_denied(
        cells(before, protected_only=not full_tree),
        cells(after, protected_only=not full_tree, omitted=omitted),
        allowed,
    )
    if blocked is None:
        if binding:
            from postsqlfix.repair.binding_contract import _condition_error

            for block in before.find_all(exp.Select):
                mate = at_path(after, expression_path(block))
                for j, candidate in zip(block.args.get("joins", ()), mate.args.get("joins", ())):
                    if j.args.get("on") is None:
                        continue
                    issue = _condition_error(
                        j.args["on"],
                        candidate.args["on"],
                        block,
                        mate,
                        join_chain(block, dialect == "sqlite", j),
                        norm(j.this.alias_or_name),
                        norm,
                    )
                    if issue:
                        return [issue]
        return []
    clause = next((k for k, _ in reversed(blocked) if k in _PROTECTED), None)
    label = clause.upper() if clause else "AST"
    return [f"changed protected {label} outside the diagnosed edits"]
