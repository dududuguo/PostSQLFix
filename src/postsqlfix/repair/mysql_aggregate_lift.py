"""Lift one aggregate per independent SELECT, without changing group grain.

Only the projection is rendered. Reuse each FROM/JOIN/WHERE/GROUP tail
verbatim and compare the entire output to an independently built AST.
"""

from sqlglot import exp

from postsqlfix.core.sql_parser import parse_mysql_query
from postsqlfix.diagnostics.error_model import NON_ACTIONABLE_TYPES
from postsqlfix.repair.mysql_metric_stage import KINDS, _local_only
from postsqlfix.repair.property_derivation import lift_names

_AGG = (exp.Avg, exp.Sum, exp.Count)
_ARITH = (exp.Paren, exp.Add, exp.Sub, exp.Mul, exp.Div, exp.Neg)
_SCALAR = (
    exp.Alias,
    exp.EQ,
    exp.NEQ,
    exp.GT,
    exp.GTE,
    exp.LT,
    exp.LTE,
    exp.Add,
    exp.Sub,
    exp.Mul,
    exp.Div,
)


def _slices(sql, tokens):
    """Whole SELECT and its first FROM at the same parentheses depth."""
    stack = [None]
    for t in tokens:
        kind = t.token_type.name
        if kind == "L_PAREN":
            stack.append(None)
        elif kind == "SELECT":
            stack[-1] = [t.start, None]
        elif kind == "FROM" and stack[-1] and stack[-1][1] is None:
            stack[-1][1] = t.start
        elif kind == "R_PAREN":
            pair = stack.pop()
            if pair and pair[1] is not None:
                yield (*pair, t.start)
    if len(stack) == 1 and stack[0] and stack[0][1] is not None:
        yield (*stack[0], tokens[-1].start if tokens[-1].text == ";" else len(sql))


def _interface(q, outer, occupied, schema):
    if (
        len(q.expressions) != 1
        or any(
            v
            for k, v in q.args.items()
            if k not in {"expressions", "from", "from_", "joins", "where", "group"}
        )
        or any(s is not q for s in q.find_all(exp.Query))
        or q.find(exp.Window, exp.Anonymous, exp.Rand, exp.Uuid, exp.Randn)
        or not _local_only(q, q, schema)
    ):
        return None
    item = q.expressions[0]
    if not any(a is outer for a in item.find_all(exp.AggFunc)):
        return None
    group = q.args.get("group")
    if q.parent is None:
        # A top-level report must retain its explicit output label and keys.
        if not item.alias or group is None:
            return None
    elif (
        not isinstance(q.parent, exp.Subquery)
        or not isinstance(q.parent.parent, _SCALAR)
        or q.parent.alias
        or item.alias
    ):
        return None
    if group and (
        not group.expressions
        or any(v for k, v in group.args.items() if k != "expressions")
        or any(not isinstance(c, exp.Column) for c in group.expressions)
    ):
        return None
    nested = [a for a in outer.find_all(exp.AggFunc) if a is not outer]
    if (
        not isinstance(outer, _AGG)
        or outer.expressions
        or len(nested) != 1
        or not isinstance(nested[0], _AGG)
        or nested[0].expressions
        or not isinstance(nested[0].this, (exp.Column, exp.Star))
        or isinstance(nested[0].this, exp.Star)
        and not isinstance(nested[0], exp.Count)
    ):
        return None
    (inner,) = nested
    # Partition the expression into scalar context, inner leaf and free reads.
    free = {}
    for node in item.unalias().walk(prune=lambda x: x is inner or isinstance(x, exp.Column)):
        if node is inner or node is outer or isinstance(node, _ARITH):
            continue
        if isinstance(node, exp.Literal) and node.is_number:
            continue
        if not isinstance(node, exp.Column) or node.find_ancestor(exp.AggFunc) is not outer:
            return None
        free.setdefault((node.table, node.name.casefold()), node)
    if len({name for _, name in free}) != len(free):
        return None
    keys = {(c.table, c.name.casefold()) for c in group.expressions} if group else set()
    pool = [("_pf_groups" + suffix, "_pf_group_value" + suffix) for suffix in ("", "_1", "_2")]
    pool = [(t, v) for t, v in pool if t not in occupied and v not in occupied]
    names = lift_names({s.name.casefold() for s in q.find_all(exp.Table)}, keys, free.keys(), pool)
    if not names:
        return None
    name, value = names[0]
    # Only a single export is needed for the aggregate. Repeated uses of
    # grouped columns read the same original key, never an arbitrary row.
    child = q.copy()
    child.set(
        "expressions",
        [exp.alias_(inner.copy(), value, quoted=True), *(c.copy() for c in free.values())],
    )
    result = item.copy()
    leaf = next(a for a in result.find_all(exp.AggFunc) if a.find_ancestor(exp.AggFunc))
    leaf.replace(exp.column(value, table=name, quoted=True))
    for c in list(result.find_all(exp.Column)):
        if c.table != name:
            c.replace(exp.column(c.name, table=name, quoted=True))
    alias = exp.TableAlias(this=exp.to_identifier(name, quoted=True))
    wrapper = exp.select(result).from_(exp.Subquery(this=child, alias=alias))
    return wrapper, name


def derived_metric(sql, tree, tokens, errors, schema):
    active = [e for e in errors if e.error_type not in NON_ACTIONABLE_TYPES]
    if (
        not active
        or any(
            e.error_type not in KINDS
            or e.component != "SELECT"
            or e.context.get("recursive_slot") is not None
            for e in active
        )
        or not isinstance(tree, exp.Select)
        or tree.find(exp.With)
    ):
        return None
    tree = tree.copy()
    blocks = {}
    for a in tree.find_all(exp.AggFunc):
        q = a.find_ancestor(exp.Select)
        if any(b is not a and b.find_ancestor(exp.Select) is q for b in a.find_all(exp.AggFunc)):
            if q is None or a.find_ancestor(exp.Select, exp.Window) is not q or id(q) in blocks:
                return None
            blocks[id(q)] = (q, a)
    if not blocks:
        return None
    occupied = {n.name.casefold() for n in tree.find_all(exp.Identifier)}
    spans = list(_slices(sql, tokens))
    edits = []
    expected = tree
    for q, outer in blocks.values():
        layout = _interface(q, outer, occupied, schema)
        if not layout:
            return None
        wrapper, name = layout
        # Pair the span with the actual source block. The final full-tree
        # comparison rejects misplaced rewrites, including identical siblings.
        for span in spans:
            lo, body, hi = span
            if parse_mysql_query(sql[lo:hi]) == q:
                spans.remove(span)
                break
        else:
            return None
        projection = wrapper.expressions[0].sql("mysql")
        exports = ", ".join(x.sql("mysql") for x in wrapper.find(exp.Subquery).this.expressions)
        replacement = (
            f"SELECT {projection} FROM (SELECT {exports} {sql[body:hi].rstrip()}) AS `{name}`"
        )
        edits.append((lo, hi, replacement))
        if expected is q:
            expected = wrapper
        else:
            q.replace(wrapper)
    from postsqlfix.repair.mysql_canonical import _splice

    out = _splice(sql, edits)
    if out and parse_mysql_query(out) == expected:
        return "derived_metric", out
