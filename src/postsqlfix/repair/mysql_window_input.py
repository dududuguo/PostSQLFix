"""Materialize complete row windows consumed by a later aggregate or window.

The plan is decoded
back into the original reads before the terminal offer can leave this module.
"""

from sqlglot import exp

from postsqlfix.repair.mysql_window import _label, _nested, _outputs_match
from postsqlfix.validation.bindings import block_path, exported_names, scope_sources


def _local_names(block, sources, schema):
    names = {}
    for role, src in sources[block].items():
        if isinstance(src, exp.Table):
            if src.db or src.catalog:
                return None
        elif not src.is_cte or any(i.is_star for i in src.expression.expressions):
            return None
        labels = exported_names(src, schema, sources)
        names[role] = {s.casefold() for s in labels}
        if not labels or len(names[role]) != len(labels):
            return None
    return names


def _consumer(q):
    """All inner windows observe the same filtered rows. Never move a
    grouped result below its GROUP BY or an ordinary analytic above it."""
    windows = list(q.find_all(exp.Window))
    if not windows or any(w.args.get("alias") or w.find(exp.Distinct) for w in windows):
        return None
    # An aggregate that is the function head of OVER is not a reduction.
    reductions = [
        a
        for a in q.find_all(exp.AggFunc)
        if not (isinstance(a.parent, exp.Window) and a.parent.this is a)
    ]
    if any(a.find_ancestor(exp.Window, exp.AggFunc) for a in reductions):
        return None
    if reductions:
        if any(not w.find_ancestor(exp.AggFunc) or _nested(w) for w in windows):
            return None
        return "aggregate"
    if q.args.get("group") or q.args.get("having") or not any(map(_nested, windows)):
        return None
    if any(_nested(w) and w.find_ancestor(exp.Window) for w in windows):
        return None
    return "analytic"


def _clauses_match(before, outer):
    """Decode each reference in GROUP, HAVING and ORDER, just as in SELECT."""
    src = outer.args.get("from") or outer.args.get("from_")
    if (
        not src
        or not isinstance(src.this, exp.Subquery)
        or not isinstance(src.this.this, exp.Select)
        or any(
            v
            for k, v in outer.args.items()
            if k
            not in {
                "from",
                "from_",
                "expressions",
                "group",
                "having",
                "order",
                "limit",
                "offset",
                "with",
                "with_",
            }
        )
    ):
        return False
    inner = src.this.this
    if any(
        v
        for k, v in inner.args.items()
        if k not in {"from", "from_", "joins", "where", "expressions"}
    ):
        return False
    exports = {x.alias: x.this for x in inner.expressions}

    def restore(x):
        if isinstance(x, exp.Column) and x.table == "_psf":
            if x.name not in exports or x.catalog or x.db:
                raise ValueError("unknown window slot")
            return exports[x.name].copy()
        return x

    for clause in ("from", "from_", "joins", "where"):
        if before.args.get(clause) != inner.args.get(clause):
            return False
    for clause in ("group", "having", "order", "limit", "offset"):
        old, new = before.args.get(clause), outer.args.get(clause)
        if new is None:
            if old is not None:
                return False
        elif not old or new.transform(restore).sql("mysql") != old.sql("mysql"):
            return False
    return _outputs_match(before, outer)


def window_input(tree, errors, schema):
    if not errors or any(
        e.component != "SELECT"
        or e.error_type != "MYSQL_WINDOW_NESTED"
        or not e.context.get("diagnostic_only")
        for e in errors
    ):
        return None
    paths = {e.context.get("scope_path") for e in errors}
    if len(paths) != 1 or None in paths:
        return None
    result = tree.copy()
    sources, bad = scope_sources(result, schema.lower_case_table_names)
    blocks = [b for b in sources if block_path(b) in paths]
    if bad or len(blocks) != 1:
        return None
    block = blocks[0]
    target = block.expression
    if not isinstance(target, exp.Select) or not (target is result or block.is_cte):
        return None
    names = _local_names(block, sources, schema)
    if not names:
        return None
    q = target.copy()
    # An enclosing WITH remains attached to the outer consumer.
    for clause in ("with", "with_"):
        q.set(clause, None)
    if (
        any(
            v
            for k, v in q.args.items()
            if k
            not in {
                "from",
                "from_",
                "joins",
                "where",
                "expressions",
                "group",
                "having",
                "order",
                "limit",
                "offset",
            }
        )
        or any(x is not q for x in q.find_all(exp.Query))
        or any(j.method or j.args.get("using") for j in q.args.get("joins", ()))
        or q.find(exp.Anonymous, exp.Var, exp.Rand, exp.Placeholder, exp.Parameter)
        or any(not isinstance(s.parent, exp.Count) for s in q.find_all(exp.Star))
        or any(
            not isinstance(x, (exp.Column, exp.Alias)) or not x.output_name for x in q.expressions
        )
        or not _consumer(q)
    ):
        return None
    group = q.args.get("group")
    order = q.args.get("order")
    if group and (
        any(v for k, v in group.args.items() if k != "expressions")
        or any(not isinstance(c, exp.Column) for c in group.expressions)
    ):
        return None
    if order and any(not isinstance(x.this, exp.Column) for x in order.expressions):
        return None
    labels = {x.output_name.casefold(): x.unalias() for x in q.expressions}
    if len(labels) != len(q.expressions):
        return None
    projected = {id(w) for i in q.expressions for w in i.find_all(exp.Window)}
    if any(id(w) not in projected for w in q.find_all(exp.Window)):
        return None
    for c in q.find_all(exp.Column):
        label = c.name.casefold()
        role = c.table.lower() if schema.lower_case_table_names else c.table
        if c.db or c.catalog or c.is_star:
            return None
        if not role and order and c.find_ancestor(exp.Order) is order and label in labels:
            continue  # Resolves to the same unique label on the outer SELECT.
        if sum(1 for k, cols in names.items() if (not role or role == k) and label in cols) != 1:
            return None
        if (
            not role
            and label in labels
            and (
                not isinstance(labels[label], exp.Column) or labels[label].name.casefold() != label
            )
        ):
            return None

    exports, slots = {}, {}

    def lower(node):
        if isinstance(node, exp.Window) and _nested(node):
            return node
        if not isinstance(node, (exp.Column, exp.Window)):
            return node
        text = node.sql("mysql")
        if text not in slots:
            name = f"_v{len(slots)}"
            slots[text] = name
            exports[name] = node.copy()
        return exp.column(slots[text], table="_psf", quoted=True)

    items = [_label(x.unalias().transform(lower), x.output_name) for x in q.expressions]
    tail = {}
    for clause in ("group", "having"):
        if q.args.get(clause):
            tail[clause] = q.args[clause].transform(lower)
    if order:
        tail["order"] = order.copy()
        for term in tail["order"].expressions:
            if term.this.table or term.this.name.casefold() not in labels:
                term.set("this", lower(term.this))
    inner = q.copy()
    for clause in ("group", "having", "order", "limit", "offset"):
        inner.set(clause, None)
    inner.set("expressions", [_label(node.copy(), k) for k, node in exports.items()])
    outer = exp.select(*items).from_(inner.subquery(alias="_psf"))
    for k, v in tail.items():
        outer.set(k, v)
    for clause in ("limit", "offset", "with", "with_"):
        if target.args.get(clause):
            outer.set(clause, target.args[clause].copy())
    if not _clauses_match(q, outer):
        return None
    if target is result:
        return outer
    target.replace(outer)
    return result
