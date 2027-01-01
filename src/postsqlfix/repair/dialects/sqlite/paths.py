"""Bounded SQLite FK paths. Each role is anchored to its original SELECT."""

from sqlglot import exp

from postsqlfix.core.cqs import sqlite_name as fold
from postsqlfix.repair.role_paths import Links
from postsqlfix.repair.scoped_roles import Role, sources
from postsqlfix.repair.dialects.sqlite.edits import (
    fields,
    plain_column,
    quote,
    require,
    unique,
    visible_star,
)
from postsqlfix.repair.dialects.sqlite.keys import _supported, key_affinity


def routes(graph, start, goal, occupied, limit):
    """Enumerate simple paths, including alternative paths to the same goal."""
    if limit == 0:
        return
    for edge in graph.get(start, ()):
        if edge.source != start or edge.target == start or edge.target in occupied:
            continue
        if edge.target == goal:
            yield (edge,)
        else:
            for rest in routes(graph, edge.target, goal, occupied | {start}, limit - 1):
                yield (edge,) + rest


def pinned(path, left_bad, left, right):
    if not path:
        return False
    if len(path) == 1:
        return fold(path[0].right) == fold(right) if left_bad else fold(path[0].left) == fold(left)
    edge = path[-1] if left_bad else path[0]
    return fold(edge.left) == fold(left) and fold(edge.right) == fold(right)


def nearest(paths, choose=unique, *, cost=len):
    """One missing key authorizes at most one switch between key domains."""
    best = []
    for path in paths:
        if sum(fold(a.right) != fold(b.left) for a, b in zip(path, path[1:])) > 1:
            continue
        if not best or cost(path) < cost(best[0]):
            best = [path]
        elif len(best) < 5 and cost(best[0]) == cost(path):
            best.append(path)
    require(best and len(best) <= 4)
    return choose(sorted(best, key=lambda p: [(e.source, e.target, e.left, e.right) for e in p]))


def _key_link(edge, schema):
    if _supported(edge, schema):
        return True
    ends = ((edge.source, edge.left), (edge.target, edge.right))
    metadata = schema.dialect_metadata.get("comparison_keys", {})
    for pair in (ends, ends[::-1]):
        if pair not in schema.single_column_fks or pair not in schema.foreign_keys:
            continue
        src, (table, name) = pair
        # A numeric join against a unique text index could coerce distinct
        # text keys to the same value. Restrict the additional key source.
        typ = key_affinity(schema, src)
        if (
            typ
            and typ == key_affinity(schema, (table, name))
            and name in metadata.get(table, ())
            and src[0] in metadata
        ):
            return True
    return False


def _graph(schema):
    return {
        t: tuple(edge for edge in edges if _key_link(edge, schema))
        for t, edges in Links(schema).neighbors.items()
    }


def _clean(block):
    return all(
        not j.side
        and j.kind in ("", "INNER")
        and j.args.get("on") is not None
        and not any(v for k, v in j.args.items() if k not in {"this", "kind", "on"})
        for j in block.args.get("joins", ())
    )


def _anchor(script, block, roles, introduced, schema, sites, *, confirmed=False):
    """Pin stable reads before a new source can shadow a binding."""
    require(not visible_star(block) and _clean(block))
    reserved = {fold(n) for r in roles for n in (r.name, r.table)}
    require(len({fold(t) for t in introduced}) == len(introduced))
    require(not reserved.intersection(map(fold, introduced)))
    new = {c for t in introduced for c in fields(schema, t)}
    aliases = {fold(e.alias) for e in block.expressions if e.alias}
    require(not aliases.intersection(new))
    for col in block.find_all(exp.Column):
        if id(col) in sites:
            continue
        if col.table:
            require(fold(col.table) not in {fold(t) for t in introduced})
            continue
        name = fold(col.name)
        require(name not in ("rowid", "oid", "_rowid_"))
        if name not in new:
            continue
        # Exactly one original role must own this read, even in a block
        # with several tables. Never qualify against a future ON input.
        require(col.find_ancestor(exp.Select) is block and name not in aliases)
        require(len(roles) == 1 or confirmed)
        owner = unique(r for r in roles if name in {fold(c) for c in r.columns})
        join = col.find_ancestor(exp.Join)
        if join:
            require(join.parent is block and owner.position <= join.index + 1)
        script.bind(col, quote(owner.name, col.name))


def bridge(script, block, sites, schema, limit, choose=unique, *, scoped=False, payload=False):
    """Split one inner equality, retaining the key on the valid operand."""
    roles = sources(block, schema)
    require(roles)
    if len(list(block.find_all(exp.Select))) != 1:
        # A scalar subquery is outside the edit. _anchor checks its reads,
        # including all correlations, against the newly introduced names.
        require(scoped and not block.find(exp.CTE, exp.SetOperation))
        require(all(c.find_ancestor(exp.Select) is block for c in sites))
        require(all(not j.find(exp.Select) for j in block.args.get("joins", ())))
    by_name = {fold(r.name): r for r in roles}
    require(len(by_name) == len(roles))
    require(len({fold(r.table) for r in roles}) == len(roles))
    bad = unique(c for c in sites if c.find_ancestor(exp.Join))
    eq = bad.parent
    require(isinstance(eq, exp.EQ))
    term = eq
    while scoped and isinstance(term.parent, (exp.And, exp.Paren)):
        term = term.parent
    join = term.parent
    require(isinstance(join, exp.Join) and join.parent is block and join.args.get("on") is term)
    left, right = eq.left, eq.right
    require(all(plain_column(c) and c.table for c in (left, right)))
    if fold(left.table) == fold(join.this.alias_or_name):
        left, right = right, left
    a, b = [by_name[fold(c.table)] for c in (left, right)]
    require(a.position < b.position and block.args["joins"][b.position - 1] is join)
    require((fold(left.name) in fields(schema, a.table)) == (bad is right))
    require((fold(right.name) in fields(schema, b.table)) == (bad is left))
    require(all(fold(c.table) == fold(bad.table) for c in sites))
    graph = _graph(schema)
    occupied = {r.table for r in roles} - {a.table, b.table}
    paths = (
        p
        for p in routes(graph, a.table, b.table, occupied, limit)
        if pinned(p, bad is left, left.name, right.name)
    )
    path = nearest(paths, choose)
    require(len(path) > 1)
    via = [e.target for e in path[:-1]]
    _anchor(
        script, block, roles, via, schema, {id(c) for c in sites}, confirmed=choose is not unique
    )
    owner = via[-1] if bad is left else via[0]
    for c in sites:
        if c is not bad:
            require(not c.find_ancestor(exp.Join))
            name = fold(c.name)
            if name != fold(bad.name):
                require(payload and not any(name in fields(schema, r.table) for r in roles))
                require(unique(t for t in via if name in fields(schema, t)) == owner)
            script.bind(c, quote(owner, fields(schema, owner)[name]))
    # The last equality lives on the old incoming JOIN. The previous
    # edges are inserted at that frontier, in dependency order.
    script.bind(left, quote(via[-1], path[-1].left))
    script.bind(right, quote(b.name, path[-1].right))
    additions = [e.join(a.name if i == 0 else e.source) for i, e in enumerate(path[:-1])]
    if bad is right and eq.left is right:
        # SQLite gives a left operand's collation precedence. Keep the
        # orientation of the original equality when it becomes the first hop.
        first = additions[0].args["on"]
        additions[0].set("on", exp.EQ(this=first.right.copy(), expression=first.left.copy()))
    script.insert(block, b.position - 1, additions)


def _inputs(block, schema):
    roles = sources(block, schema)
    if roles:
        return roles
    # An independent aggregate can be a sibling, never a path endpoint.
    require(not block.ctes and not block.find_ancestor(exp.CTE) and block.args.get("joins"))
    base = (block.args.get("from_") or block.args["from"]).this
    require(
        isinstance(base, exp.Table)
        and not base.db
        and not base.catalog
        and not base.alias_column_names
    )
    roles = [Role(0, base.alias_or_name, base.name, frozenset(schema.columns[base.name]))]
    for i, j in enumerate(block.args.get("joins", ()), 1):
        t = j.this
        require(isinstance(t, exp.Subquery) and t.alias and not t.alias_column_names)
        require(isinstance(t.this, exp.Select) and not t.this.args.get("group"))
        require(all(e.alias and e.find(exp.AggFunc) for e in t.this.expressions))
        require(not t.this.find(exp.Window))
        roles.append(Role(i, t.alias, "", frozenset(e.alias for e in t.this.expressions)))
    return roles


def _prefix(block, roles, path):
    by_table = {r.table: r for r in roles if r.table}
    seen = set()
    for j in block.args.get("joins", ()):
        on = j.args.get("on")
        if isinstance(on, exp.EQ) and all(plain_column(c) and c.table for c in (on.left, on.right)):
            pair = tuple((fold(c.table), fold(c.name)) for c in (on.left, on.right))
            seen.add(pair)
            seen.add(pair[::-1])
    for i, e in enumerate(path):
        if e.target not in by_table:
            # Re-entering the existing graph would create a cycle.
            return i if all(x.target not in by_table for x in path[i:]) else None
        if (
            (fold(by_table[e.source].name), fold(e.left)),
            (fold(by_table[e.target].name), fold(e.right)),
        ) not in seen:
            return None
    return None


def _lookups(script, block, sites, schema, roles):
    """Group independent missing reads by their certified destination.

    Only forward foreign keys qualify. A shared target needs the same
    incoming edge, so two FKs to different roles never collapse together.
    """
    require(isinstance(block, exp.Select) and len(list(block.find_all(exp.Select))) == 1)
    require(not block.find_ancestor(exp.SetOperation))
    graph = _graph(schema)
    destinations = {}
    edits = []
    for c in sites:
        anchor = unique(r for r in roles if r.table and fold(r.name) == fold(c.table))
        require(all(fold(c.name) not in fields(schema, r.table) for r in roles))
        edge = unique(
            e
            for e in graph[anchor.table]
            if ((e.source, e.left), (e.target, e.right)) in (schema.single_column_fks or ())
            and fold(c.name) in fields(schema, e.target)
        )
        # The bag proof requires uniqueness under the comparison actually
        # used in ON. A unique TEXT key compared numerically does not suffice.
        catalogs = schema.dialect_metadata.get("comparison_keys", {})
        affinity = key_affinity(schema, (anchor.table, edge.left))
        require(anchor.table in catalogs and edge.right in catalogs.get(edge.target, ()))
        require(affinity and key_affinity(schema, (edge.target, edge.right)) == affinity)
        require(destinations.setdefault(edge.target, edge) == edge)
        edits.append((c, quote(edge.target, fields(schema, edge.target)[fold(c.name)])))
    _anchor(script, block, roles, list(destinations), schema, {id(c) for c in sites})
    for c, new in edits:
        script.bind(c, new)
    joins = [
        e.join(unique(r for r in roles if r.table == e.source).name) for e in destinations.values()
    ]
    script.insert(block, len(block.args.get("joins", ())), joins)


def extend(
    script,
    block,
    sites,
    schema,
    limit,
    choose=unique,
    *,
    absent=False,
    bundle=False,
    variants=False,
    output_spelling=False,
    bound_below=(),
    normalized=False,
):
    """Supply missing fields without changing any existing comparison."""
    roles = _inputs(block, schema)
    require(roles and not any(c.find_ancestor(exp.Join) for c in sites))
    require(len({fold(r.name) for r in roles}) == len(roles))
    require(len({r.table for r in roles}) == len(roles))
    occupied = {r.table for r in roles}
    names = {fold(c.name) for c in sites}
    targets = {fold(c.table) for c in sites if c.table}
    if absent:
        require(len(targets) == 1 and all(c.table for c in sites))
        require(not targets.intersection(fold(r.name) for r in roles))
    else:
        require(targets <= {fold(r.name) for r in roles if r.table})
        for c in sites:
            for r in roles:
                if not c.table or fold(c.table) == fold(r.name):
                    require(fold(c.name) not in {fold(x) for x in r.columns})
        if bundle and len(targets) > 1:
            _lookups(script, block, sites, schema, roles)
            return
    graph = _graph(schema)
    anchors = [r for r in roles if r.table]
    if targets and not absent:
        require(len(targets) == 1)
        # A qualified demand is relative to this occurrence. Do not start
        # at an unrelated sibling merely because it has a shorter route.
        anchors = [r for r in anchors if fold(r.name) in targets]
    # A set arm's public projection is not a license to import a field
    # from another arm. WHERE demands may still be solved independently.
    if block.find_ancestor(exp.SetOperation):
        require(
            all(c.find_ancestor(exp.Where, exp.Select) is block.args.get("where") for c in sites)
        )
    paths = {}
    for t in graph:
        if t in occupied or (absent and fold(t) not in targets):
            continue
        if not names <= fields(schema, t).keys():
            continue
        for anchor in anchors:
            for path in routes(graph, anchor.table, t, set(), limit):
                offset = _prefix(block, roles, path)
                if offset is not None:
                    paths[path] = offset
    renamed = None
    if (
        normalized
        and not paths
        and variants
        and not absent
        and len(names) == 1
        and (len(sites) > 1 or not all(c.parent is block for c in sites))
    ):
        from .fields import normalized_field

        try:
            target, field = normalized_field(next(iter(sites)).name, schema)
        except ValueError:
            target = None
        if target and target not in occupied:
            for anchor in anchors:
                for path in routes(graph, anchor.table, target, set(), limit):
                    offset = _prefix(block, roles, path)
                    if offset is not None:
                        paths[path] = offset
            if paths:
                renamed = field
    if not paths and variants and not absent and len(sites) == 1 and len(anchors) == 1:
        from .fields import linked_variant

        col = next(iter(sites))
        edge, renamed, confirm = linked_variant(
            col, anchors[0], graph, occupied, schema, output_spelling=output_spelling
        )
        require(not confirm or choose is not unique)
        paths[(edge,)] = 0
    # With a set projection compare the number of new edges required.
    # Different shortest extensions remain distinct choices.
    if block.args.get("distinct") and all(c.parent is block for c in sites):
        full = nearest(paths, choose, cost=lambda p: len(p) - paths[p])
    else:
        full = nearest(paths, choose)
    path = full[paths[full] :]
    if absent and len(full) == 1 and fold(full[0].left) != fold(full[0].right):
        # A missing relation with differently named keys is a choice of
        # relationship. Keep the one-edge case on the model proposal path.
        require(choose is not unique)
    base = unique(r for r in roles if r.table == path[0].source)
    added = [e.target for e in path]
    destination = fields(schema, added[-1])
    # Positions handled in a descendant are safe only if this same atomic
    # plan qualifies all of them there. Any failing arm aborts the plan.
    _anchor(
        script,
        block,
        roles,
        added,
        schema,
        {id(c) for c in sites}.union(bound_below),
        confirmed=choose is not unique,
    )
    for c in sites:
        script.bind(c, quote(added[-1], renamed or destination[fold(c.name)]))
    additions = [e.join(base.name if i == 0 else e.source) for i, e in enumerate(path)]
    script.insert(block, base.position, additions)
