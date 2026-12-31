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


def family_errors(tree, schema, rules, installed):
    """Only compare known, incompatible type families. String literals are untyped."""
    families = {name: family for family, names in rules["families"].items() for name in names}

    def kind(expr, tables):
        if isinstance(expr, exp.Literal) and not expr.is_string:
            return "numeric"
        if isinstance(expr, exp.Column) and (owner := _owner(expr, tables, schema)):
            typename = schema.get_column_type(tables[owner], expr.name) or ""
            return families.get(typename.lower().split("(")[0].strip())
        return None

    def outputs(block):
        tables = _sources(block, schema)
        if not tables or len(tables) != 1 or block.args.get("joins"):
            return []
        alias, table = next(iter(tables.items()))
        result = []
        for item in block.expressions:
            if item.is_star:
                cols = schema.column_order.get(table)
                if not cols or (isinstance(item, exp.Column) and item.table != alias):
                    return []
                result.extend(kind(exp.column(c), tables) for c in cols)
            else:
                result.append(kind(item.unalias(), tables))
        return result

    if isinstance(tree, exp.SetOperation) and not (tree.args.get("with") or tree.args.get("with_")):
        left, right = outputs(tree.left), outputs(tree.right)
        if len(left) == len(right) and any(a and b and a != b for a, b in zip(left, right)):
            yield ValidationError(
                "gamma",
                "TYPE_MISMATCH",
                "SELECT",
                "Set operands have incompatible column types.",
                target=tree.key,
                context={"diagnostic_only": True},
            )
    tables = _sources(tree, schema)
    if not tables:
        return
    for node in tree.find_all(exp.Func):
        if node.find_ancestor(exp.Select) is not tree or isinstance(node.parent, exp.Dot):
            continue
        name = node.meta.get("name", "").lower()
        if isinstance(node, exp.GroupConcat):
            name = "string_agg"
        if name in installed:
            continue
        expected = rules["arguments"].get(name)
        common = name in rules["common_type"]
        if not common and not expected:
            continue
        args = [kind(a, tables) for a in node.iter_expressions()]
        conflict = (
            len(set(args) - {None}) > 1
            if common
            else any(x and x != y for x, y in zip(args, expected))
        )
        if conflict:
            yield ValidationError(
                "gamma",
                "TYPE_MISMATCH",
                "EXPRESSION",
                f"Incompatible argument types for {name}.",
                target=node.sql(dialect="postgres"),
                context={"diagnostic_only": True},
            )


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
    if not tables or tree.find(exp.Subquery, exp.Filter):
        return None
    group = tree.args.get("group")
    if group and any(group.args.get(k) for k in ("cube", "rollup", "grouping_sets")):
        return None

    def grouped_call(node):
        return isinstance(node, exp.AggFunc) and not isinstance(node.parent, exp.Window)

    if not group and not any(grouped_call(n) for p in tree.expressions for n in p.walk()):
        if tree.find(exp.Window):
            return []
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
            if grouped_call(col.find_ancestor(exp.AggFunc)):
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
