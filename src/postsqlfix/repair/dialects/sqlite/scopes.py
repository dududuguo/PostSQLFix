"""Resolve SQLite demands at declaration occurrences, including correlated reads."""

from sqlglot import exp

from postsqlfix.core.cqs import sqlite_name as fold
from postsqlfix.repair.role_paths import Links
from postsqlfix.repair.scoped_roles import sources
from postsqlfix.repair.dialects.sqlite.edits import (
    fields,
    plain_column,
    quote,
    require,
    unique,
    visible_star,
)
from postsqlfix.repair.dialects.sqlite.keys import _supported
from postsqlfix.validation.bindings import scope_sources, visible_entries


def _owner(all_sources, col):
    """Resolve the qualifier before looking at the field, even if the field is missing."""
    require(plain_column(col) and col.table and col.table.lower() == fold(col.table))
    block = col.find_ancestor(exp.Select)
    scope = unique(s for s in all_sources if s.expression is block)
    for level, names in visible_entries(scope, col, all_sources, True):
        if fold(col.table) in names:
            return level, names[fold(col.table)]
    raise ValueError("unresolved source role")


def _physical(table, schema):
    require(isinstance(table, exp.Table) and not table.db and not table.catalog)
    require(isinstance(table.this, exp.Identifier) and not table.alias_column_names)
    return unique(t for t in schema.columns if fold(t) == fold(table.name))


def _group_key(body, key, producers, schema):
    """A named group has one stable value per group, even with HAVING."""
    require(
        not any(
            v
            for k, v in body.args.items()
            if k not in {"expressions", "from", "from_", "where", "group", "having", "joins"}
        )
    )
    group = body.args["group"]
    require(not any(v for k, v in group.args.items() if k != "expressions"))
    ref = unique(group.expressions)
    require(plain_column(ref) and ref.table and fold(ref.name) == key)
    require(
        all(
            e.alias
            and fold(e.alias) != key
            and e.find(exp.AggFunc)
            and not e.find(exp.Window, exp.Subquery, exp.Select)
            for e in body.expressions
        )
    )
    require(not any(c for c in body.find_all(exp.Column) if not c.table and fold(c.name) == key))
    level, source = _owner(producers, ref)
    require(level.expression is body and key in fields(schema, _physical(source, schema)))
    return ref


def _expose(script, tree, refs, producers, schema, grouped):
    """Thread a single requested field through a chain of plain projections."""
    key = fold(refs[0].name)
    require(all(fold(c.name) == key for c in refs))
    require(not visible_star(tree))
    # New output names must not change a NATURAL/USING join, capture a bare
    # outer reference, or change the interface of an unrelated CTE consumer.
    require(not any(j.args.get("using") or j.args.get("method") for j in tree.find_all(exp.Join)))
    require(not any(w.args.get("recursive") for w in tree.find_all(exp.With)))
    producer = _owner(producers, refs[0])[1]
    require(all(_owner(producers, c)[1] is producer for c in refs))
    seen = set()
    while not isinstance(producer, exp.Table):
        require(producer not in seen and producer in producers)
        seen.add(producer)
        require(sum(s is producer for m in producers.values() for s in m.values()) == 1)
        for c in tree.find_all(exp.Column):
            if c.table or fold(c.name) != key:
                continue
            local = unique(s for s in producers if s.expression is c.find_ancestor(exp.Select))
            for _, visible in visible_entries(local, c, producers, True):
                require(not any(src is producer for src in visible.values()))
        body = producer.expression
        require(isinstance(body, exp.Select))
        require(isinstance(body.parent, (exp.CTE, exp.Subquery)))
        require(not body.parent.alias_column_names)
        require(body.expressions)
        exports = {fold(e.alias_or_name) for e in body.expressions}
        require(key not in exports and len(exports) == len(body.expressions))
        if body.args.get("group"):
            require(grouped)
            script.expose(body, _group_key(body, key, producers, schema))
            return
        require(
            not any(
                v
                for k, v in body.args.items()
                if k not in {"expressions", "from", "from_", "where"}
            )
        )
        require(len(producers[producer]) == 1)
        require(all(plain_column(e.unalias()) for e in body.expressions))
        source = (body.args.get("from_") or body.args["from"]).this
        require(isinstance(source, (exp.Table, exp.Subquery)) and source.alias_or_name)
        script.expose(body, quote(source.alias_or_name, refs[0].name))
        producer = unique(producers[producer].values())
    require(seen and key in fields(schema, _physical(producer, schema)))


def _correlated(script, refs, owners, schema):
    """Only the column name can change. All outer uses keep the same declaration."""
    # A single slot already has a proposal and a relation guard. Only
    # reconstruct here when more than one use needs a coordinated change.
    require(len(refs) > 1)
    level, table = _owner(owners, refs[0])
    source = _physical(table, schema)
    target = fold(refs[0].name)
    require(target not in fields(schema, source))
    keys = set()
    links = Links(schema)
    for col in refs:
        scope, role = _owner(owners, col)
        require(level is scope and role is table and fold(col.name) == target)
        eq = col.parent
        if not isinstance(eq, exp.EQ):
            require(col.parent is not col.find_ancestor(exp.Select))
            continue
        peer = eq.right if col is eq.left else eq.left
        if not plain_column(peer):
            continue
        pscope, other = _owner(owners, peer)
        require(pscope is not level and other is not table)
        require(eq.find_ancestor(exp.Select) is pscope.expression)
        other_table = _physical(other, schema)
        keys.add(
            unique(
                e.left
                for e in links.neighbors[source]
                if e.target == other_table
                and fold(e.right) == fold(peer.name)
                and _supported(e, schema)
            )
        )
    name = unique(keys)
    for c in refs:
        script.rename(c, name)


def resolve_missing(script, tree, refs, schema, *, grouped=False):
    owners, error = scope_sources(tree, True)
    require(not error and refs)
    if isinstance(_owner(owners, refs[0])[1], exp.Table):
        _correlated(script, refs, owners, schema)
    else:
        _expose(script, tree, refs, owners, schema, grouped)


def tie_output(script, tree, refs, schema):
    """A plain output and its ORDER BY use follow a single inner FK equality."""
    roles = sources(tree, schema)
    require(len(roles) == 2 and len(list(tree.find_all(exp.Select))) == 1)
    left, right = roles
    require(left.table != right.table and fold(left.name) != fold(right.name))
    join = tree.args["joins"][0]
    on = join.args.get("on")
    require(not join.side and join.kind in ("", "INNER") and isinstance(on, exp.EQ))
    require(all(plain_column(x) and x.table for x in (on.left, on.right)))
    key = fold(refs[0].name)
    require(all(not c.table and fold(c.name) == key for c in refs))
    require({fold(x.table) for x in (on.left, on.right)} == {fold(left.name), fold(right.name)})
    require(all(fold(x.name) == key for x in (on.left, on.right)))
    edge = unique(
        e
        for e in schema.single_column_fks or ()
        if schema.supports_fk(e)
        and {e[0][0], e[1][0]} == {left.table, right.table}
        and fold(e[0][1]) == fold(e[1][1]) == key
    )
    owner = left if left.table == edge[1][0] else right
    projected = unique(e for e in tree.expressions if fold(e.output_name) == key)
    require(any(projected is c for c in refs) and not visible_star(tree))
    writes = {id(c) for c in refs}
    for c in tree.find_all(exp.Column):
        if c.table or fold(c.name) != key:
            continue
        if id(c) not in writes:
            require(isinstance(c.parent, exp.Ordered))
            require(c.parent.parent is tree.args.get("order"))
        script.bind(c, quote(owner.name, c.name))
