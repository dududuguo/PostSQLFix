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
    from postsqlfix.validation.bindings import expression_path

    tables = _sources(tree, schema)
    if not tables:
        return
    denied = rules.get("unsupported_operands", {})
    # Preserve the argument address. A type failure on one calendar input
    # cannot grant edits to another call or to its enclosing predicate.
    for node in tree.find_all(exp.Extract, exp.Anonymous):
        if node.find_ancestor(exp.Select) is not tree or isinstance(node.parent, exp.Dot):
            continue
        if isinstance(node, exp.Extract):
            if node.this.name.lower() not in rules.get("calendar_fields", ()):
                continue
            op, arguments = "EXTRACT", [node.expression]
        elif (
            not isinstance(node.this, exp.Identifier)
            and node.name.upper() == "AGE"
            and "age" not in schema.dialect_metadata.get("overloads", {})
            and "age" not in (schema.functions or ())
        ):
            op, arguments = "AGE", node.expressions
        else:
            continue
        for col in arguments:
            if isinstance(col, exp.Column) and (role := _owner(col, tables, schema)):
                typ = schema.get_column_type(tables[role], col.name)
                if typ and typ.lower() in denied.get(op, ()):
                    yield ValidationError(
                        "gamma",
                        "TYPE_MISMATCH",
                        "EXPRESSION",
                        f"{op} requires a temporal input for {col.sql(dialect='postgres')}",
                        target=col.name,
                        context={"operator_path": expression_path(col), "operands": "calendar"},
                    )
    for div in tree.find_all(exp.Div):
        if _interval(div.this) and _interval(div.expression):
            yield ValidationError(
                "gamma",
                "TYPE_MISMATCH",
                "EXPRESSION",
                "PostgreSQL cannot divide an interval by another interval",
                suggestion="For a duration ratio, convert both operands with EXTRACT(EPOCH FROM ...).",
                target=div.sql(dialect="postgres"),
                context={"operator_path": expression_path(div), "operands": "interval_ratio"},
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
                context={"operator_path": expression_path(node), "operands": node.key},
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


def grouping_errors(sources, schema, rules):
    """Resolve GROUP BY against each block's input relations."""
    from postsqlfix.validation.bindings import block_path, exported_names

    for scope, entries in sources.items():
        block = scope.expression
        if not isinstance(block, exp.Select) or not entries:
            continue
        columns = {a: exported_names(src, schema, sources) for a, src in entries.items()}
        keys = {
            a: schema.primary_keys.get(src.name, set())
            for a, src in entries.items()
            if rules.get("group_by_primary_key")
            and isinstance(src, exp.Table)
            and not src.db
            and not src.alias_column_names
        }
        for error in _group_block(block, columns, keys, rules.get("alias_sites", ())):
            path = block_path(scope)
            if path:
                error.context["scope_path"] = path
            yield error


def _group_block(block, columns, keys, alias_sites):
    group = block.args.get("group")
    if group and any(group.args.get(k) for k in ("cube", "rollup", "grouping_sets")):
        return

    def aggregate(node):
        if not isinstance(node, exp.AggFunc):
            return False
        parent = node.parent
        if isinstance(parent, exp.Filter):
            parent = parent.parent
        return not isinstance(parent, exp.Window)

    def nested(node):
        return isinstance(node, exp.Query)

    projections = [(p.unalias(), "SELECT") for p in block.expressions]
    aliases = {p.alias: p.unalias() for p in block.expressions if p.alias}
    if order := block.args.get("order"):
        for term in order.expressions:
            key = term.this
            if (
                "order" in alias_sites
                and isinstance(key, exp.Column)
                and not key.table
                and key.name in aliases
            ):
                continue
            projections.append((key, "ORDER BY"))
    if having := block.args.get("having"):
        projections.append((having, "HAVING"))
    if (
        not group
        and not having
        and not any(aggregate(n) for p, _ in projections for n in p.walk(prune=nested))
    ):
        return

    def owner_of(col):
        matches = [
            a
            for a, names in columns.items()
            if (not col.table or col.table == a) and col.name in names
        ]
        return matches[0] if len(matches) == 1 else None

    def qualify(node):
        if isinstance(node, exp.Column) and not node.table and (alias := owner_of(node)):
            node.set("table", exp.to_identifier(alias))
        return node

    grouped = {alias: set() for alias in columns}
    expressions = set()
    for key in group.expressions if group else ():
        key = key.unnest()
        if (
            isinstance(key, exp.Literal)
            and key.is_int
            and 1 <= int(key.this) <= len(block.expressions)
        ):
            key = block.expressions[int(key.this) - 1].unalias()
        if (
            isinstance(key, exp.Column)
            and not key.table
            and not any(key.name in names for names in columns.values())
            and "group" in alias_sites
        ):
            key = aliases.get(key.name, key)
        key = key.unnest()
        if isinstance(key, exp.Column):
            if owner := owner_of(key):
                grouped[owner].add(key.name)
        else:
            expressions.add(key.transform(qualify))

    def skip(node):
        if nested(node) or aggregate(node) or (expressions and node in expressions):
            return True
        return isinstance(node, exp.Filter) and aggregate(node.this)

    for projection, clause in projections:
        if expressions:
            projection = projection.transform(qualify)
        for col in projection.walk(prune=skip):
            if not isinstance(col, exp.Column) or not (owner := owner_of(col)):
                continue
            pk = keys.get(owner)
            if col.name in grouped[owner] or (pk and set(pk) <= grouped[owner]):
                continue
            yield ValidationError(
                "beta",
                "GROUP_BY_INCONSISTENCY",
                clause,
                f"Column {col.sql(dialect='postgres')} must be grouped or aggregated",
                target="GROUP BY",
                context={"column": col.name, "table": owner},
            )
