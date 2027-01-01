"""Lift an inner aggregate while keeping every group key and final output."""

from sqlglot import exp

from postsqlfix.repair.role_paths import column
from postsqlfix.repair.scoped_roles import owner, sources


def grouped_lift(tree, schema, operators):
    if not operators or not isinstance(tree, exp.Select):
        return None
    allowed = {
        "expressions",
        "from",
        "from_",
        "joins",
        "where",
        "group",
        "order",
        "limit",
        "offset",
    }
    if any(v for k, v in tree.args.items() if k not in allowed):
        return None
    group = tree.args.get("group")
    roles = sources(tree, schema)
    if not roles or not group or not group.expressions or tree.find(exp.Subquery, exp.Window):
        return None
    if any(v for k, v in group.args.items() if k != "expressions"):
        return None
    names = [p.output_name for p in tree.expressions]
    if not all(names) or len(set(names)) != len(names):
        return None
    if any(not isinstance(k, exp.Column) or not owner(roles, k) for k in group.expressions):
        return None
    keys = [k.name for k in group.expressions]
    if len(set(keys)) != len(keys) or not set(keys) < set(names) or len(keys) + 1 != len(names):
        return None
    order = tree.args.get("order")
    if order and any(
        not isinstance(t.this, exp.Column) or t.this.table or t.this.name not in names
        for t in order.expressions
    ):
        return None
    inner = tree.copy()
    out = tree.copy()
    label = "_grouped"
    for item, outer in zip(inner.expressions, out.expressions):
        value = item.unalias()
        if item.output_name in keys:
            key = group.expressions[keys.index(item.output_name)]
            if (
                not isinstance(value, exp.Column)
                or value.name != key.name
                or owner(roles, value) != owner(roles, key)
            ):
                return None
            outer.replace(column(label, key.name))
        else:
            if (
                not item.alias
                or value.key not in operators
                or not isinstance(value, exp.AggFunc)
                or not isinstance(value.this, exp.AggFunc)
                or value.this.key not in operators
                or any(v for k, v in value.args.items() if k != "this")
                or any(a is not value.this for a in value.this.find_all(exp.AggFunc))
            ):
                return None
            value.replace(value.this.copy())
            outer.unalias().set("this", column(label, item.alias))
    for key in ("order", "limit", "offset"):
        inner.set(key, None)
    for key in ("joins", "where", "from", "from_"):
        out.set(key, None)
    out.from_(inner.subquery(label), copy=False)
    out.set("group", exp.Group(expressions=[column(label, k) for k in keys]))
    return out
