"""A scalar read of a two-key GROUP BY must constrain both keys.

Only a private, nonrecursive CTE with a single reader can expose its hidden
key. The other side of both equalities must be the same outer base row.
"""

from sqlglot import exp

from postsqlfix.validation.bindings import scope_sources

_CMP = (exp.EQ, exp.NEQ, exp.LT, exp.LTE, exp.GT, exp.GTE)


def _plain(q, allowed):
    return isinstance(q, exp.Select) and not any(
        v for k, v in q.args.items() if k not in ("from", "from_", "expressions", *allowed)
    )


def _field(c, role, norm):
    return (
        isinstance(c, exp.Column)
        and not c.db
        and not c.catalog
        and not c.is_star
        and (not c.table or norm(c.table) == role)
    )


def complete_key(tree, schema):
    result = tree.copy()
    blocks, bad = scope_sources(result, schema.lower_case_table_names)
    sub = [s for s in blocks if s.is_subquery]
    if (
        bad
        or len(sub) != 1
        or result.find(exp.Star)
        or any(w.args.get("recursive") for w in result.find_all(exp.With))
    ):
        return None
    (scalar,) = sub
    read = scalar.expression
    outer = scalar.parent
    if (
        outer not in blocks
        or not _plain(read, ("where",))
        or len(read.expressions) != 1
        or not isinstance(read.parent, exp.Subquery)
        or not isinstance(read.parent.parent, _CMP)
        or not isinstance(read.parent.find_ancestor(exp.Where, exp.Select), exp.Where)
        or len(blocks[scalar]) != 1
        or read.args.get("where") is None
    ):
        return None
    alias, grouped = next(iter(blocks[scalar].items()))
    if (
        isinstance(grouped, exp.Table)
        or not grouped.is_cte
        or grouped.outer_columns
        or sum(s is grouped for m in blocks.values() for s in m.values()) != 1
        or len(blocks[grouped]) != 1
    ):
        return None
    role, base = next(iter(blocks[grouped].items()))
    q = grouped.expression
    if (
        not _plain(q, ("group",))
        or len(q.expressions) != 2
        or not isinstance(base, exp.Table)
        or base.db
        or base.catalog
    ):
        return None
    group = q.args.get("group")
    if (
        not group
        or len(group.expressions) != 2
        or any(v for k, v in group.args.items() if k != "expressions")
    ):
        return None
    norm = str.lower if schema.lower_case_table_names else str
    keys = group.expressions
    left, measure = q.expressions
    value = read.expressions[0]
    if (
        not all(_field(k, role, norm) for k in [left, *keys])
        or not isinstance(measure, exp.Alias)
        or not isinstance(measure.this, (exp.Avg, exp.Sum, exp.Min, exp.Max, exp.Count))
        or not _field(measure.this.this, role, norm)
        or not _field(value, alias, norm)
        or value.name.casefold() != measure.alias.casefold()
        or left.name.casefold() == measure.alias.casefold()
    ):
        return None
    names = {k.name.casefold(): k for k in keys}
    if len(names) != 2 or left.name.casefold() not in names:
        return None
    (hidden,) = [k for k in keys if k.name.casefold() != left.name.casefold()]
    cond = read.args["where"].this.unnest()
    if not isinstance(cond, exp.EQ):
        return None
    a, b = cond.left, cond.right
    if _field(b, alias, norm):
        a, b = b, a
    if (
        not _field(a, alias, norm)
        or a.name.casefold() != left.name.casefold()
        or not isinstance(b, exp.Column)
        or not b.table
        or b.db
        or b.catalog
        or b.name.casefold() != a.name.casefold()
        or norm(b.table) == alias
    ):
        return None
    anchor = blocks[outer].get(norm(b.table))
    if (
        not isinstance(anchor, exp.Table)
        or anchor.db
        or anchor.catalog
        or schema.table_key(anchor.name) != schema.table_key(base.name)
    ):
        return None
    # No type conversion or truncating comparisons on the two keys.
    table = schema.table_key(base.name)
    for col in keys:
        typ = schema.get_column_type(table, col.name)
        if not typ or typ.lower().partition("(")[0] not in {
            "char",
            "varchar",
            "tinyint",
            "smallint",
            "mediumint",
            "int",
            "integer",
            "bigint",
            "decimal",
            "date",
            "datetime",
            "timestamp",
            "year",
        }:
            return None
    # Do not extend a SELECT * consumer or capture a correlated reference.
    new = "_psf_group_key"
    if any(n.name.casefold() == new for n in result.find_all(exp.Identifier)):
        return None
    q.append("expressions", exp.alias_(hidden.copy(), new, quoted=True))
    src = (read.args.get("from") or read.args["from_"]).this.alias_or_name
    extra = exp.EQ(
        this=exp.column(new, table=src, quoted=True),
        expression=exp.column(hidden.name, table=b.table, quoted=True),
    )
    read.set("where", exp.Where(this=exp.and_(read.args["where"].this.copy(), extra)))
    return result
