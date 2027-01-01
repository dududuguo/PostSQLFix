"""Role correspondence for query blocks with catalogued, physical inputs."""

from dataclasses import dataclass

from sqlglot import exp

from postsqlfix.validation.bindings import expression_path


@dataclass(frozen=True)
class Role:
    position: int
    name: str
    table: str
    columns: frozenset[str]


def sources(block, schema):
    """Only plain FROM inputs. CTE, USING and coalesced outputs need other rules."""
    if not isinstance(block, exp.Select) or not schema or block.find_ancestor(exp.CTE):
        return ()
    source = block.args.get("from") or block.args.get("from_")
    if not source or source.expressions or block.args.get("with") or block.args.get("with_"):
        return ()
    roles = []
    for i, item in enumerate([source, *block.args.get("joins", ())]):
        table = item.this
        if (
            not isinstance(table, exp.Table)
            or not isinstance(table.this, exp.Identifier)
            or table.alias_column_names
            or not table.alias_or_name
            or any(v for k, v in table.args.items() if k not in ("this", "alias"))
            or item.args.get("method")
            or item.args.get("using")
            or any(r.name == table.alias_or_name for r in roles)
        ):
            return ()
        columns = schema.columns.get(table.name)
        if not columns:
            return ()
        roles.append(Role(i, table.alias_or_name, table.name, frozenset(columns)))
    return tuple(roles)


def owner(roles, col):
    if col.is_star or len(col.parts) > 2:
        return None
    matches = [r for r in roles if (not col.table or r.name == col.table) and col.name in r.columns]
    return matches[0] if len(matches) == 1 else None


def _ambiguous_output(block, col):
    if col.table:
        return False
    return col.find_ancestor(exp.Order, exp.Group, exp.Distinct) is not None and any(
        p.alias == col.name for p in block.expressions
    )


def _inner_edges(block, roles):
    """Map each physical edge to its original, ordered predicate."""
    if not roles or len({r.table for r in roles}) != len(roles):
        return None
    known = {roles[0].name: roles[0].table}
    edges = {}
    for role, join in zip(roles[1:], block.args.get("joins", ())):
        on = join.args.get("on")
        if (
            join.kind not in ("", "INNER")
            or any(v for k, v in join.args.items() if k not in {"this", "kind", "on"})
            or not isinstance(on, exp.EQ)
            or not all(
                isinstance(c, exp.Column) and len(c.parts) == 2 and not c.is_star
                for c in (on.left, on.right)
            )
        ):
            return None
        a, b = on.left.table, on.right.table
        if a == role.name:
            a, b = b, a
        if a not in known or b != role.name:
            return None
        edges[frozenset((known[a], role.table))] = on
        known[role.name] = role.table
    return edges


def _align_inner(before, view, left, right):
    """Consume candidate edges once. Normalization never changes the executed SQL."""
    previous, pending = _inner_edges(before, left), _inner_edges(view, right)
    if previous is None or pending is None or not previous.keys() <= pending.keys():
        return False
    source = view.args.get("from") or view.args.get("from_")
    tables = {item.this.name: item.this for item in (source, *view.args.get("joins", ()))}
    if left[0].table not in tables:
        return False
    source.set("this", tables[left[0].table].copy())
    seen = {left[0].table}
    joins = []
    order = list(previous)
    while pending:
        pair = order.pop(0) if order else next((p for p in pending if len(p & seen) == 1), None)
        if not pair or len(pair - seen) != 1:
            return False
        new = next(iter(pair - seen))
        joins.append(exp.Join(this=tables[new].copy(), on=pending.pop(pair).copy()))
        seen.add(new)
    view.set("joins", joins)
    return True


def aligned_view(before, after, schema):
    """Return a comparison-only copy. Never mutate a cached tree or publish this view."""
    if not schema or any(
        not isinstance(t, exp.Select)
        or t.find(exp.Subquery, exp.With, exp.Star)
        or any(s is not t for s in t.find_all(exp.Select))
        for t in (before, after)
    ):
        return None
    left, right = sources(before, schema), sources(after, schema)
    if not left or len(right) < len(left):
        return None
    view = after.copy()
    if any(a.table != b.table for a, b in zip(left, right)):
        if not _align_inner(before, view, left, right):
            return None
        right = sources(view, schema)
    prefix, extra = right[: len(left)], right[len(left) :]
    if [s.table for s in left] != [s.table for s in prefix]:
        return None
    if {r.name for r in left} & {r.name for r in extra}:
        return None
    renamed = any(a.name != b.name for a, b in zip(left, prefix))
    old = {expression_path(c): c for c in before.find_all(exp.Column)}
    added = {id(j) for j in view.args.get("joins", ())[len(left) - 1 :]}
    for col in list(view.find_all(exp.Column)):
        ref = old.get(expression_path(col))
        dest = owner(right, col)
        if ref is None and id(col.find_ancestor(exp.Join)) in added:
            # Translate only the existing endpoint. The new join, its other
            # role and all predicates still undergo the normal FK checks.
            if not col.table or dest is None:
                return None
            if renamed and dest.position < len(left):
                col.set("table", exp.to_identifier(left[dest.position].name, quoted=True))
            continue
        if ref is None or _ambiguous_output(before, ref) or _ambiguous_output(view, col):
            if renamed:
                return None
            continue
        if dest is None:
            if renamed:
                return None
            continue
        src = owner(left, ref)
        if src and src.position == dest.position and col.name == ref.name:
            # Restore just the identifier fields, never a parent expression.
            for field in ("table", "this"):
                ident = ref.args.get(field)
                col.set(field, ident.copy() if ident else None)
        elif renamed and col.table and dest.position < len(left):
            col.set("table", exp.to_identifier(left[dest.position].name, quoted=True))
    old_items = [before.args.get("from") or before.args.get("from_"), *before.args.get("joins", ())]
    new_items = [view.args.get("from") or view.args.get("from_"), *view.args.get("joins", ())]
    for a, b in zip(old_items, new_items):
        if renamed:
            alias = a.this.args.get("alias")
            b.this.set("alias", alias.copy() if alias else None)
        if (
            isinstance(a, exp.Join)
            and a.kind in ("", "INNER")
            and b.kind in ("", "INNER")
            and not a.side
            and not b.side
            and a.args.get("on")
            and b.args.get("on")
        ):
            b.set("kind", a.args.get("kind"))
    return view
