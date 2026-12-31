"""Read-only relation interfaces. No edit permissions are derived here."""

from collections import Counter

from sqlglot import exp

from postsqlfix.diagnostics.dialect.loader import native_rules
from postsqlfix.diagnostics.error_model import ValidationError


def resolve_outputs(
    scopes,
    schema,
    dialect,
    *,
    normalize=str,
    builtin=None,
    rename=list,
    inspect_block=None,
    block_order=None,
):
    """Compute exposed names and widths bottom-up. Unknown widths stay unknown."""
    prefix = native_rules(schema, dialect).get("values_prefix")
    errors = []
    widths = {}
    for block in scopes if block_order is None else block_order:
        entries = scopes[block]
        query = block.expression
        cols = None
        if isinstance(query, exp.Values) and query.expressions:
            if prefix:
                cols = [f"{prefix}{i + 1}" for i in range(len(query.expressions[0].expressions))]
        elif isinstance(query, exp.Lateral) and len(block.subquery_scopes) == 1:
            cols = widths.get(block.subquery_scopes[0])
        elif isinstance(query, exp.SetOperation) and len(block.union_scopes) == 2:
            lhs, rhs = block.union_scopes
            cols = widths.get(lhs)
            right = widths.get(rhs)
            if (
                cols is not None
                and right is not None
                and len(cols) != len(right)
                and any(item.is_star for side in (query.left, query.right) for item in side.selects)
            ):
                errors.append(
                    ValidationError(
                        "beta",
                        "SET_ARITY_MISMATCH",
                        "SELECT",
                        f"Expanded branches return {len(cols)} and {len(right)} columns.",
                        target=query.sql(dialect=dialect),
                    )
                )
        elif isinstance(query, exp.Select):
            outputs = {}
            for role, child in entries.items():
                if isinstance(child, exp.Table):
                    key = schema.table_key(child.name)
                    # An offline set provides name membership, not the ordered
                    # export list required for star expansion.
                    outputs[role] = (
                        builtin(child, schema, star=True) if builtin else None
                    ) or schema.column_order.get(key)
                else:
                    outputs[role] = widths.get(child)
            first = query.args.get("from") or query.args.get("from_")
            joined = outputs.get(first.this.alias_or_name) if first else None
            for join in query.args.get("joins", ()):
                right = outputs.get(join.this.alias_or_name)
                if joined is None or right is None:
                    joined = None
                    continue
                shared = set(map(normalize, joined)) & set(map(normalize, right))
                keys = (
                    shared
                    if join.method == "NATURAL"
                    else {normalize(k.name) for k in join.args.get("using") or ()}
                )
                for name in sorted(keys - shared):
                    errors.append(
                        ValidationError(
                            "gamma",
                            "JOIN_COLUMN_NOT_FOUND",
                            "JOIN",
                            f"USING column {name!r} must exist on both sides of the join.",
                            target=name,
                        )
                    )
                joined = [*joined, *(name for name in right if normalize(name) not in keys)]
            if joined is not None:
                scopes.merged[block] = Counter(map(normalize, joined))
            cols = []
            for item in query.expressions:
                if item.is_star:
                    fields = outputs.get(item.table) if isinstance(item, exp.Column) else joined
                    if fields is None:
                        cols = None
                        break
                    cols.extend(fields)
                else:
                    cols.append(item.alias_or_name or item.sql(dialect=dialect))
        if inspect_block:
            errors.extend(inspect_block(block, cols, widths))
        if block.outer_columns:
            cols = [*block.outer_columns, *(cols or [])[len(block.outer_columns) :]]
        widths[block] = cols
        if cols is not None:
            scopes.exports[block] = rename(cols)
    return errors
