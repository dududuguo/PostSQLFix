"""Key projections for SQLite. Keep valid endpoint values and their roles."""

from sqlglot import exp
from sqlglot.errors import SqlglotError

from postsqlfix.core.cqs import sqlite_name as fold
from postsqlfix.repair.local_patch import LocalPatch
from postsqlfix.repair.scoped_roles import sources
from postsqlfix.repair.dialects.sqlite.keys import key_affinity
from postsqlfix.repair.dialects.sqlite.edits import (
    Script,
    fields,
    plain_column,
    quote,
    require,
    single,
    unique,
    visible_star,
)


def _inner(join):
    require(
        not join.side
        and join.kind in ("", "INNER")
        and not any(v for k, v in join.args.items() if k not in {"this", "kind", "on"})
    )
    on = join.args.get("on")
    require(isinstance(on, exp.EQ))
    require(all(plain_column(c) and c.table for c in (on.left, on.right)))
    require(fold(on.left.table) != fold(on.right.table))
    return on


def _primary(schema, table, key):
    # The chosen key must actually identify a row, including in SQLite's
    # non-STRICT tables where an ordinary PRIMARY KEY may still admit NULL.
    return (
        schema.primary_keys.get(table) == {key}
        and key in schema.dialect_metadata.get("total_keys", {}).get(table, ())
        and (schema.types.get((table, key)) or "").upper() == "INTEGER"
    )


def inverse_key(script, tree, missing, schema):
    """A parent has no scalar child id. Compare the pinned id with its FK image."""
    roles = sources(tree, schema)
    require(len(roles) == 2 and not visible_star(tree))
    on = _inner(tree.args["joins"][0])
    require(missing is on.left or missing is on.right)
    peer = on.right if missing is on.left else on.left
    require(fold(peer.name) == fold(missing.name))
    parent = unique(r for r in roles if fold(r.name) == fold(missing.table))
    child = unique(r for r in roles if fold(r.name) == fold(peer.table))
    require(parent.table != child.table and fold(missing.name) not in fields(schema, parent.table))
    ident = fields(schema, child.table)[fold(peer.name)]
    require(_primary(schema, child.table, ident))
    (_, fk), (_, pk) = unique(
        e
        for e in schema.single_column_fks or ()
        if e[0][0] == child.table and e[1][0] == parent.table and schema.supports_fk(e)
    )
    require(_primary(schema, parent.table, pk) and fk != ident)
    require(key_affinity(schema, (child.table, fk)) == "INTEGER")
    alias = "_ps_child"
    require(all(fold(r.name) != alias for r in roles))
    table = exp.Table(
        this=exp.to_identifier(child.table, quoted=True),
        alias=exp.TableAlias(this=exp.to_identifier(alias, quoted=True)),
    )
    image = (
        exp.select(quote(alias, ident))
        .from_(table)
        .where(exp.EQ(this=quote(alias, fk), expression=quote(parent.name, pk)))
    )
    script.predicate(on, exp.In(this=peer.copy(), query=exp.Subquery(this=image)))


def missing_source(sql, error, schema):
    """An absent relay with exactly two uses of the same key.

    Reconstruct its sole visible field as the projection of the referenced
    key. Both old equalities remain intact. No filters or other reads of
    the missing table are permitted.
    """
    if not schema or not error.target or error.context.get("diagnostic_only"):
        return None
    try:
        tree = single(sql)
        require(isinstance(tree, exp.Select) and len(list(tree.find_all(exp.Select))) == 1)
        require(not tree.ctes and not visible_star(tree))
        joins = tree.args.get("joins", ())
        base = (tree.args.get("from_") or tree.args["from"]).this
        tables = [base, *(j.this for j in joins)]
        require(
            all(
                isinstance(t, exp.Table)
                and isinstance(t.this, exp.Identifier)
                and not any(v for k, v in t.args.items() if k not in {"this", "alias"})
                and not t.alias_column_names
                for t in tables
            )
        )
        name = fold(error.target)
        require(not any(fold(t) == name for t in schema.tables))
        pos = unique(i for i, t in enumerate(tables) if fold(t.name) == name)
        require(0 < pos < len(joins) and not tables[pos].alias)
        labels = {fold(t.alias_or_name): t for t in tables}
        require(len(labels) == len(tables))
        for j in joins:
            _inner(j)
        relays, fixed = [], []
        for join in joins[pos - 1 : pos + 1]:
            eq = join.args["on"]
            relay = unique(c for c in (eq.left, eq.right) if fold(c.table) == name)
            relays.append(relay)
            fixed.append(eq.right if relay is eq.left else eq.left)
        require(fold(relays[0].name) == fold(relays[1].name))
        for c in tree.find_all(exp.Column):
            require(plain_column(c) and c.table)
            if fold(c.table) == name:
                require(c is relays[0] or c is relays[1])
        a, b = (labels[fold(c.table)] for c in fixed)
        require(a in tables[:pos] and b is tables[pos + 1] and a.name != b.name)
        edge = ((a.name, fixed[0].name), (b.name, fixed[1].name))
        require(schema.supports_fk(edge) and edge in (schema.single_column_fks or ()))
        keys = schema.dialect_metadata.get("comparison_keys", {})
        require(a.name in keys and fixed[1].name in keys.get(b.name, ()))
        affinity = key_affinity(schema, edge[0])
        require(affinity and affinity == key_affinity(schema, edge[1]))
        require(fold(relays[0].name) == fold(fixed[1].name))
        query = exp.select(quote(b.name, fixed[1].name)).from_(
            exp.Table(this=exp.to_identifier(b.name, quoted=True))
        )
        sub = exp.Subquery(
            this=query, alias=exp.TableAlias(this=exp.to_identifier(tables[pos].name, quoted=True))
        )
        script = Script(sql, tree)
        script.source(tables[pos], sub)
        return LocalPatch(sql, script.finish(), "key_source", 0, error.target, b.name)
    except (SqlglotError, KeyError, ValueError, IndexError, RecursionError):
        return None
