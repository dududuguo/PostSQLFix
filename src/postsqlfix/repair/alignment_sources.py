"""Visible, typed attributes for the deterministic outer-filter alignment."""

from dataclasses import dataclass

from sqlglot import exp

from postsqlfix.validation.bindings import scope_sources


@dataclass(frozen=True)
class Exports:
    # One entry per ordinal position. An unknown type is not a conversion.
    columns: tuple
    ordered: bool = True


def _typed(expr, inputs, role, label):
    if isinstance(expr, exp.Column):
        names = [
            typ
            for alias, src in inputs.items()
            if not expr.table or role(expr.table) == alias
            for col, typ in src.columns
            if label(col) == label(expr.name)
        ]
        return names[0] if len(names) == 1 else None
    if isinstance(expr, exp.Literal):
        return "TEXT" if expr.is_string else "NUMERIC"
    if isinstance(expr, exp.Cast) and isinstance(expr.args.get("to"), exp.DataType):
        return expr.args["to"].sql()
    if isinstance(expr, (exp.Count, exp.Sum, exp.Avg)):
        return "NUMERIC"
    if isinstance(expr, (exp.Min, exp.Max, exp.Paren)):
        return _typed(expr.this, inputs, role, label)
    return None


def _project(query, inputs, role, label):
    result = []
    ordered = True
    for item in query.expressions:
        if item.is_star:
            if isinstance(item, exp.Column) and item.table:
                name = role(item.table)
                if name not in inputs:
                    return None
                refs = [inputs[name]]
            else:
                # A joined star may merge columns or change ordinal order.
                # A qualified star has no such ambiguity.
                if len(inputs) != 1:
                    return None
                refs = list(inputs.values())
            for src in refs:
                ordered = ordered and src.ordered
                result.extend(src.columns)
        else:
            result.append((item.output_name, _typed(item.unalias(), inputs, role, label)))
    return Exports(tuple(result), ordered)


def visible_attributes(tree, schema, validator, dialect):
    """Transport column types through direct projections, stars, aliases and sets.

    A positional header after a star requires catalog order. Ambiguous sources
    and recursive cycles with no established interface are left unchanged.
    """
    metadata = getattr(validator, "schema", None)
    label = str.casefold
    fold = dialect == "sqlite" or (
        dialect == "mysql" and getattr(metadata, "lower_case_table_names", 0)
    )
    role = str.lower if fold else str
    catalog = {role(t): cols for t, cols in schema["Cols"].items()}
    order = {role(t): cols for t, cols in getattr(metadata, "column_order", {}).items()}
    types = {
        (role(t), label(c)): str(k).upper()
        for (t, c), k in getattr(metadata, "types", {}).items()
        if k
    }
    sources, err = scope_sources(tree, fold)
    if err:
        return {}

    def physical(node):
        if node.db or node.catalog:
            return None
        key = role(node.name)
        cols = catalog.get(key)
        if not cols:
            return None
        if key in order and set(order[key]) == set(cols):
            cols = order[key]
        known_order = isinstance(cols, (list, tuple)) or len(cols) == 1
        return Exports(tuple((c, types.get((key, label(c)))) for c in cols), known_order)

    outputs = {}
    for block, entries in sources.items():
        inputs = {}
        for alias, source in entries.items():
            src = physical(source) if isinstance(source, exp.Table) else outputs.get(source)
            if src is None or not alias or not src.columns:
                break
            inputs[alias] = src
        else:
            query = block.expression
            if query is tree:
                result = {}
                for alias, src in inputs.items():
                    names = [label(n) for n, _ in src.columns if n]
                    if len(set(names)) != len(src.columns):
                        return {}
                    original = entries[alias]
                    spelling = (
                        original.alias_or_name
                        if isinstance(original, exp.Table)
                        else next(
                            (key for key in block.selected_sources if role(key) == alias), alias
                        )
                    )
                    result[spelling] = tuple(
                        sorted(src.columns, key=lambda p: (p[0].casefold(), p[0]))
                    )
                return result
            if isinstance(query, exp.Select):
                out = _project(query, inputs, role, label)
            elif isinstance(query, exp.SetOperation) and len(block.union_scopes) == 2:
                left, right = (outputs.get(s) for s in block.union_scopes)
                if (
                    not left
                    or not right
                    or not left.ordered
                    or not right.ordered
                    or len(left.columns) != len(right.columns)
                ):
                    continue
                out = Exports(
                    tuple(
                        (name, a if a == b else None)
                        for (name, a), (_, b) in zip(left.columns, right.columns)
                    )
                )
            elif isinstance(query, exp.Lateral) and len(block.subquery_scopes) == 1:
                out = outputs.get(block.subquery_scopes[0])
            else:
                continue
            if out is None:
                continue
            if block.outer_columns:
                if not out.ordered or len(out.columns) != len(block.outer_columns):
                    continue
                out = Exports(
                    tuple((name, typ) for name, (_, typ) in zip(block.outer_columns, out.columns))
                )
            outputs[block] = out
    return {}
