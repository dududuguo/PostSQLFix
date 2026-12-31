"""MySQL phase separation for explicitly diagnosed window expressions.

The inner SELECT owns the original sources and row/group predicates. Each
outer reference is to a generated slot. The visible labels and ordinals,
ORDER BY and LIMIT belong to the outer SELECT. No wildcard expansion.
"""

from sqlglot import Dialect, exp
from sqlglot.optimizer.scope import traverse_scope

from postsqlfix.validation.bindings import block_path

_CMP = (exp.EQ, exp.NEQ, exp.LT, exp.LTE, exp.GT, exp.GTE)


def strip_rank_frame(sql, tree, errors):
    """Remove just the two reversed ROWS forms from eligible ranking calls."""
    from postsqlfix.core.sql_parser import parse_mysql_query
    from postsqlfix.repair.frame import _binding_match
    from postsqlfix.validation.mysql_blocks import reversed_rank_frame

    expected = tree.copy()
    hits = [w for w in expected.find_all(exp.Window) if reversed_rank_frame(w)]
    if (
        not hits
        or len(hits) != len(errors)
        or any(
            not isinstance(w.parent, exp.Alias) or not isinstance(w.parent.parent, exp.Select)
            for w in hits
        )
    ):
        return None
    for w in hits:
        w.set("spec", None)
    tokens = Dialect.get_or_raise("mysql").tokenize(sql)
    words = [sql[t.start : t.end + 1].upper() for t in tokens]
    edits = []
    for i, t in enumerate(tokens):
        if t.token_type.name != "ROWS" or i + 7 >= len(words) or words[i + 7] != ")":
            continue
        span = words[i : i + 7]
        if (
            span[:5] == ["ROWS", "BETWEEN", "CURRENT", "ROW", "AND"]
            and span[5].isdigit()
            and span[6] == "PRECEDING"
        ) or (
            span[:2] == ["ROWS", "BETWEEN"]
            and span[2].isdigit()
            and span[3:] == ["FOLLOWING", "AND", "CURRENT", "ROW"]
        ):
            edits.append((t.start, tokens[i + 6].end + 1))
    if len(edits) != len(hits):
        return None
    for start, end in reversed(edits):
        sql = sql[:start] + sql[end:]
    return sql if _binding_match(expected, parse_mysql_query(sql), {}) else None


def _qualify_condition(tree, q, schema):
    """A comparison of one local window with a literal, without grouping."""
    from postsqlfix.validation.bindings import exported_names, scope_sources

    qual = q.args.get("qualify")
    if (
        not qual
        or not schema
        or q.args.get("group")
        or q.args.get("having")
        or q.args.get("distinct")
        or q.find(exp.Subquery)
        or any(j.method or j.args.get("using") for j in q.args.get("joins", ()))
    ):
        return None
    test = qual.this.unnest()
    if (
        not isinstance(test, _CMP)
        or not isinstance(test.left, exp.Window)
        or not isinstance(test.right, exp.Literal)
        or test.right.is_string
        or _nested(test.left)
    ):
        return None
    registry, bad = scope_sources(tree, schema.lower_case_table_names)
    if bad:
        return None
    (block,) = [s for s in registry if s.expression is q]
    if not (q is tree or block.is_cte or block.is_derived_table):
        return None
    labels = {x.output_name.casefold() for x in q.expressions}
    if len(labels) != len(q.expressions):
        return None
    names = {}
    for role, t in registry[block].items():
        if isinstance(t, exp.Table) and (t.db or t.catalog):
            return None
        cols = exported_names(t, schema, registry)
        names[role] = {n.casefold() for n in cols}
        if not cols or len(names[role]) != len(cols):
            return None
    for c in q.find_all(exp.Column):
        if c.db or c.catalog or c.is_star:
            return None
        if (
            not c.table
            and q.args.get("order")
            and c.find_ancestor(exp.Order, exp.Window) is q.args["order"]
        ):
            if c.name.casefold() in labels:
                continue
        alias = c.table.lower() if schema.lower_case_table_names else c.table
        if (
            sum(
                1
                for a, cols in names.items()
                if (not alias or a == alias) and c.name.casefold() in cols
            )
            != 1
        ):
            return None
    return test


def _nested(win):
    return any(w is not win for w in win.find_all(exp.Window))


def _conjuncts(node):
    if isinstance(node, exp.And):
        yield from _conjuncts(node.left)
        yield from _conjuncts(node.right)
    else:
        yield node


def _label(expr, name):
    return exp.Alias(this=expr, alias=exp.to_identifier(name, quoted=True))


def _outputs_match(original, outer):
    """Invert the generated slots by position. Labels need not be unique."""
    from postsqlfix.repair.frame import _binding_match

    source = outer.args.get("from") or outer.args.get("from_")
    derived = source.this if source else None
    if (
        not isinstance(derived, exp.Subquery)
        or derived.alias != "_psf"
        or not isinstance(derived.this, exp.Select)
        or len(original.expressions) != len(outer.expressions)
    ):
        return False
    exports = {}
    for i, item in enumerate(derived.this.expressions):
        if not isinstance(item, exp.Alias) or item.alias != f"_v{i}":
            return False
        exports[item.alias] = item.this

    def restore(node):
        if not isinstance(node, exp.Column):
            return node
        if node.catalog or node.db or node.table != "_psf" or node.name not in exports:
            raise ValueError("unknown window export")
        return exports[node.name].copy()

    try:
        for old, new in zip(original.expressions, outer.expressions):
            if (
                not isinstance(new, exp.Alias)
                or old.output_name != new.alias
                or not _binding_match(old.unalias(), new.this.transform(restore), {})
            ):
                return False
    except ValueError:
        return False
    return True


def _closed_scalar(node, schema):
    """Single local aggregate. Moving it cannot capture a reference from the parent."""
    if (
        schema is None
        or not isinstance(node, exp.Subquery)
        or not isinstance(node.this, exp.Select)
        or not isinstance(node.parent, _CMP)
        or not isinstance(node.parent.parent, exp.Having)
        or node.root().find(exp.With)
    ):
        return False
    q = node.this
    if len(q.expressions) != 1 or any(
        v for k, v in q.args.items() if k not in {"from", "from_", "expressions", "where"}
    ):
        return False
    src = q.args.get("from") or q.args.get("from_")
    if not src or not isinstance(src.this, exp.Table) or src.this.db or src.this.catalog:
        return False
    table = src.this
    agg = q.expressions[0]
    if (
        not isinstance(agg, (exp.Avg, exp.Min, exp.Max, exp.Sum, exp.Count))
        or agg.expressions
        or not isinstance(agg.this, exp.Column)
    ):
        return False
    where = q.args.get("where")
    if where and (
        not isinstance(where.this, _CMP)
        or not isinstance(where.this.left, exp.Column)
        or not isinstance(where.this.right, exp.Literal)
    ):
        return False
    names = {n.casefold() for n in schema.columns.get(schema.table_key(table.name), ())}
    norm = str.lower if schema.lower_case_table_names else str
    return all(
        not c.db
        and not c.catalog
        and (not c.table or norm(c.table) == norm(table.alias_or_name))
        and c.name.casefold() in names
        for c in q.find_all(exp.Column)
    )


def stage_window(tree, errors, schema=None):
    """Split one block. Anything not handled by the local grammar is a veto."""
    if not errors or any(not e.context.get("diagnostic_only") for e in errors):
        return None
    paths = {e.context.get("scope_path") for e in errors}
    if len(paths) != 1 or None in paths:
        return None
    result = tree.copy()
    blocks = [s for s in traverse_scope(result) if block_path(s) in paths]
    if len(blocks) != 1:
        return None
    scope = blocks[0]
    q = scope.expression
    if not isinstance(q, exp.Select):
        return None
    kinds = {e.error_type for e in errors}
    qualify = kinds == {"MYSQL_QUALIFY"}
    clauses = {
        "from",
        "from_",
        "expressions",
        "joins",
        "where",
        "group",
        "having",
        "order",
        "limit",
        "offset",
    }
    if qualify:
        condition = _qualify_condition(result, q, schema)
        if condition is None:
            return None
        clauses.add("qualify")
    elif (q is not result and not isinstance(q.parent, exp.CTE)) or any(
        not isinstance(t, exp.Table) or t.catalog or t.db
        for _, t in scope.selected_sources.values()
    ):
        return None
    if (
        any(v for k, v in q.args.items() if k not in clauses)
        or any(
            node is not q
            and not _closed_scalar(node if isinstance(node, exp.Subquery) else node.parent, schema)
            for node in q.find_all(exp.Query)
        )
        or not scope.selected_sources
        or q.find(exp.Anonymous, exp.Var, exp.Rand)
        or any(not isinstance(s.parent, exp.Count) for s in q.find_all(exp.Star))
        or any(
            not isinstance(x, (exp.Column, exp.Alias)) or not x.output_name for x in q.expressions
        )
    ):
        return None
    if any(w.args.get("alias") or w.find(exp.Distinct) for w in q.find_all(exp.Window)):
        return None
    group = q.args.get("group")
    if group and (
        any(v for k, v in group.args.items() if k != "expressions")
        or any(not isinstance(c, exp.Column) or not c.table for c in group.expressions)
    ):
        return None  # A slot can change the meaning of an ordinal or unqualified alias.
    # Repeated expressions (including an ORDER BY read of a window) must
    # use a single evaluated slot, not a second invocation with tie drift.
    slots = {}
    exports = []
    labels = {}
    for item in q.expressions:
        key = item.output_name.casefold()
        labels[key] = item.unalias() if key not in labels else None

    def slot(node):
        text = node.sql(dialect="mysql")
        if text not in slots:
            name = f"_v{len(slots)}"
            slots[text] = name
            exports.append(_label(node.copy(), name))
        return exp.column(slots[text], table="_psf", quoted=True)

    def read(node, *, aliases=False):
        if isinstance(node, exp.Subquery):
            return slot(node)
        if isinstance(node, exp.Window) and not _nested(node):
            return slot(node)
        if isinstance(node, exp.Column):
            if node.catalog or node.db or node.is_star:
                raise ValueError("outside the local frame")
            if node.table:
                return slot(node)
            target = labels.get(node.name.casefold())
            if not aliases or target is None:
                raise ValueError("unresolved or ambiguous read")
            return slot(target)
        return node

    lift = kinds == {"MYSQL_WINDOW_NESTED"}
    if not lift and not qualify and not kinds <= {"MYSQL_WINDOW_LOCATION", "MYSQL_WINDOW_ALIAS"}:
        return None
    if lift and (q.args.get("group") or q.args.get("having")):
        return None
    inner = q.copy()
    projections = []
    changed = False
    for item in q.expressions:
        expr = item.unalias()
        if any(_nested(w) for w in expr.find_all(exp.Window)):
            if not lift or not isinstance(item, exp.Alias):
                return None
            # Only two levels. Inner windows are exported as scalar values.
            if any(w.find_ancestor(exp.Window) and _nested(w) for w in expr.find_all(exp.Window)):
                return None
            value = expr.transform(read)
            changed = True
        else:
            value = slot(expr)
        projections.append(_label(value, item.output_name))
    moved = []
    if qualify:
        # Only this predicate moves. Keep the input WHERE in the inner block.
        outer_test = condition.copy()
        outer_test.set("this", slot(condition.left))
        moved.append(outer_test)
        inner.set("qualify", None)
        changed = True
    elif not lift:
        alias_refs = {e.target.casefold() for e in errors if e.error_type == "MYSQL_WINDOW_ALIAS"}
        if any(not isinstance(labels.get(name), exp.Window) for name in alias_refs):
            return None
        for clause in ("where", "having"):
            source = q.args.get(clause)
            if not source:
                continue
            keep = []
            parts = list(_conjuncts(source.this))
            for test in parts:
                has_alias = clause == "having" and any(
                    not c.table and c.name.casefold() in alias_refs
                    for c in test.find_all(exp.Column)
                )
                if not has_alias and not test.find(exp.Window):
                    if clause == "having" and any(not c.table for c in test.find_all(exp.Column)):
                        return None
                    keep.append(test.copy())
                    continue
                if not isinstance(test.unnest(), _CMP) or (
                    clause == "where" and q.args.get("group")
                ):
                    return None
                if any(_nested(w) for w in test.find_all(exp.Window)):
                    return None
                if any(
                    not isinstance(side, (exp.Window, exp.Column, exp.Literal, exp.Subquery))
                    for side in (test.unnest().left, test.unnest().right)
                ):
                    return None
                moved.append(test.transform(lambda x: read(x, aliases=has_alias)))
                changed = True
            if len(keep) != len(parts):
                inner.set(clause, type(source)(this=exp.and_(*keep)) if keep else None)
    if not changed:
        return None
    order = q.args.get("order")
    if order:
        order = order.copy()
        for term in order.expressions:
            if not isinstance(term.this, exp.Column):
                return None
            if not term.this.table and lift:
                return None
            term.set("this", read(term.this, aliases=True))
    for key in ("order", "limit", "offset"):
        inner.set(key, None)
    inner.set("expressions", exports)
    outer = exp.select(*projections).from_(inner.subquery(alias="_psf"))
    if moved:
        outer.set("where", exp.Where(this=exp.and_(*moved)))
    outer.set("order", order)
    for key in ("limit", "offset"):
        if q.args.get(key):
            outer.set(key, q.args[key].copy())
    if not _outputs_match(q, outer):
        return None
    if q is result:
        return outer
    q.replace(outer)
    return result
