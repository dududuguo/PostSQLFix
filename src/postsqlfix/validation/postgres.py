"""PostgreSQL name resolution and grouping on the current SELECT block."""

from sqlglot import exp

from postsqlfix.diagnostics.error_model import ValidationError


def _sources(tree, schema):
    """Restrict key and type evidence to visible, unambiguous base relations."""
    if not isinstance(tree, exp.Select) or not schema:
        return {}
    source = tree.args.get("from") or tree.args.get("from_")
    if not source or tree.args.get("with") or tree.args.get("with_"):
        return {}
    tables = {}
    for table in [source.this, *(j.this for j in tree.args.get("joins", []))]:
        if not isinstance(table, exp.Table) or table.db or table.alias_column_names:
            return {}
        if table.alias_or_name in tables or table.name not in schema.columns:
            return {}
        tables[table.alias_or_name] = table.name
    return tables


def _owner(col, tables, schema):
    owners = [
        alias
        for alias, table in tables.items()
        if (not col.table or col.table == alias) and col.name in schema.columns[table]
    ]
    return owners[0] if len(owners) == 1 else None


def operand_errors(tree, schema, rules):
    tables = _sources(tree, schema)
    if not tables:
        return
    denied = rules.get("unsupported_operands", {})
    for div in tree.find_all(exp.Div):
        if _interval(div.this) and _interval(div.expression):
            yield ValidationError(
                "gamma",
                "TYPE_MISMATCH",
                "EXPRESSION",
                "PostgreSQL cannot divide an interval by another interval",
                suggestion="For a duration ratio, convert both operands with EXTRACT(EPOCH FROM ...).",
                target=div.sql(dialect="postgres"),
            )
    for node in tree.find_all(exp.Avg, exp.Sum, exp.Like, exp.ILike):
        col = node.this
        if not isinstance(col, exp.Column) or col.find_ancestor(exp.Select) is not tree:
            continue
        if isinstance(node.parent, exp.Dot):
            continue
        owner = _owner(col, tables, schema)
        if not owner:
            continue
        typ = schema.get_column_type(tables[owner], col.name)
        op = node.key.upper()
        if typ and typ.lower() in denied.get(op, ()):
            yield ValidationError(
                "gamma",
                "TYPE_MISMATCH",
                "EXPRESSION",
                f"PostgreSQL does not support {op} on {typ} column {col.sql(dialect='postgres')}",
                target=col.name,
            )


def _interval(expr):
    expr = expr.unnest()
    if isinstance(expr, exp.Cast):
        return expr.is_type(exp.DataType.Type.INTERVAL)
    if isinstance(expr, exp.Interval):
        return True
    if isinstance(expr, (exp.Min, exp.Max, exp.Sum, exp.Avg)):
        return _interval(expr.this)
    if isinstance(expr, (exp.Add, exp.Sub)):
        return _interval(expr.this) and _interval(expr.expression)
    return False


def grouping_errors(tree, schema):
    """Check simple column groups. Return None for blocks requiring the fallback."""
    tables = _sources(tree, schema)
    if not tables or tree.find(exp.Subquery, exp.Window, exp.Filter):
        return None
    group = tree.args.get("group")
    if group and any(group.args.get(k) for k in ("cube", "rollup", "grouping_sets")):
        return None
    if not group and not any(p.find(exp.AggFunc) for p in tree.expressions):
        return None
    grouped = {alias: set() for alias in tables}
    for key in group.expressions if group else ():
        if not isinstance(key, exp.Column) or not (owner := _owner(key, tables, schema)):
            return None
        grouped[owner].add(key.name)

    # ORDER BY can reference the entire output alias. Inside expressions,
    # names still resolve against the input relations.
    projections = [(p, "SELECT") for p in tree.expressions]
    aliases = {p.alias for p in tree.expressions if p.alias}
    if order := tree.args.get("order"):
        for term in order.expressions:
            key = term.this
            if isinstance(key, exp.Column) and not key.table and key.name in aliases:
                continue
            projections.append((key, "ORDER BY"))
    errors = []
    for projection, clause in projections:
        if any(not star.find_ancestor(exp.AggFunc) for star in projection.find_all(exp.Star)):
            return None
        for col in projection.find_all(exp.Column):
            if col.find_ancestor(exp.AggFunc):
                continue
            owner = _owner(col, tables, schema)
            if not owner:
                return None
            keys = schema.primary_keys.get(tables[owner])
            if col.name in grouped[owner] or (keys and set(keys) <= grouped[owner]):
                continue
            name = col.sql(dialect="postgres")
            errors.append(
                ValidationError(
                    "beta",
                    "GROUP_BY_INCONSISTENCY",
                    clause,
                    f"Column {name} must be grouped or aggregated",
                    target="GROUP BY",
                    context={"column": col.name, "table": owner},
                )
            )
    return errors
