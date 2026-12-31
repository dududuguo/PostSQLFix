"""Separate a grouped aggregate and its outer aggregate in the projection."""

from sqlglot import Dialect, exp

from postsqlfix.core.sql_parser import parse_mysql_query
from postsqlfix.repair.frame import _binding_match

_INNER = (exp.Count, exp.Sum, exp.Avg, exp.Min, exp.Max)
_OUTER = _INNER + (exp.Stddev, exp.StddevPop, exp.StddevSamp, exp.Variance, exp.VariancePop)


def _eligible(agg):
    if not isinstance(agg, _OUTER) or not isinstance(agg.this, exp.Expression) or agg.expressions:
        return False
    # Scalar LN can wrap one aggregate. Mixing a row read with an aggregate
    # (for example x - AVG(x)) would require a different value for each row.
    value = agg.this.this if isinstance(agg.this, exp.Ln) else agg.this
    if (
        not isinstance(value, _INNER)
        or value.find(exp.Window, exp.Query, exp.Anonymous)
        or any(a is not value for a in value.find_all(exp.AggFunc))
    ):
        return False
    parent = agg.parent
    if isinstance(parent, exp.Exp):
        parent = parent.parent
    if not isinstance(parent, exp.Alias) or not isinstance(parent.parent, exp.Select):
        return False
    q = parent.parent
    group = q.args.get("group")
    return bool(
        len(q.expressions) > 1
        and group
        and group.expressions
        and all(isinstance(c, exp.Column) and not c.is_star for c in group.expressions)
        and not any(v for k, v in group.args.items() if k != "expressions")
    )


def grouped_window(tree):
    """Add OVER () only around outer aggregates in a single grouped block."""
    if tree.find(exp.Window) or not isinstance(tree, (exp.Select, exp.Union)):
        return None
    q = tree.copy()
    outer = [
        a
        for a in q.find_all(exp.AggFunc)
        if any(
            b is not a and b.find_ancestor(exp.Select) is a.find_ancestor(exp.Select)
            for b in a.find_all(exp.AggFunc)
        )
    ]
    if (
        not outer
        or len({id(a.find_ancestor(exp.Select)) for a in outer}) != 1
        or not all(_eligible(a) for a in outer)
    ):
        return None
    for a in outer:
        a.replace(exp.Window(this=a.copy(), over="OVER", partition_by=[]))
    restored = q.copy()
    for w in list(restored.find_all(exp.Window)):
        w.replace(w.this.copy())
    return q if _binding_match(tree, restored, {}) else None


def splice_windows(sql, changed):
    """Insert OVER () without regenerating other expressions such as VAR_POP."""
    tokens = Dialect.get_or_raise("mysql").tokenize(sql)
    by_start = {token.start: i for i, token in enumerate(tokens)}
    offsets = set()
    for window in changed.find_all(exp.Window):
        alias = window.find_ancestor(exp.Alias)
        if not alias or not alias.args.get("alias"):
            return None
        i = by_start.get(alias.args["alias"].meta.get("start"), 0) - 1
        if i >= 0 and tokens[i].token_type.name == "ALIAS":
            i -= 1
        if isinstance(window.parent, exp.Exp):
            i -= 1
        if i < 0 or tokens[i].token_type.name != "R_PAREN":
            return None
        offsets.add(tokens[i].end + 1)
    for offset in sorted(offsets, reverse=True):
        sql = sql[:offset] + " OVER ()" + sql[offset:]
    return sql if offsets and _binding_match(changed, parse_mysql_query(sql), {}) else None


def window_range(tree, config):
    """Apply the existing max_minus_min mapping to the same full partition."""
    if not isinstance(tree, exp.Select):
        return None
    q = tree.copy()
    hits = []
    for item in q.expressions:
        if not isinstance(item, exp.Alias) or not isinstance(item.this, exp.Window):
            continue
        w = item.this
        f = w.this
        if (
            not isinstance(f, exp.Anonymous)
            or isinstance(f.this, exp.Identifier)
            or len(f.expressions) != 1
            or config.function_rewrites.get(f.name.upper(), {}).get("operator") != "max_minus_min"
            or any(v for k, v in w.args.items() if k not in {"this", "partition_by", "over"})
            or not all(
                isinstance(c, exp.Column) and c.table and not c.is_star
                for c in [*f.expressions, *(w.args.get("partition_by") or [])]
            )
        ):
            continue
        hi, lo = w.copy(), w.copy()
        hi.set("this", exp.Max(this=f.expressions[0].copy(), expressions=[]))
        lo.set("this", exp.Min(this=f.expressions[0].copy(), expressions=[]))
        hits.append((w, exp.Sub(this=hi, expression=lo)))
    if len(hits) != 1:
        return None
    hits[0][0].replace(hits[0][1])
    return q


def peer_count(sql, errors, config):
    """A lone row COUNT in arithmetic with two identical whole partitions.

    This is a proposal, not an authorization to append arbitrary windows.
    The peer inputs must agree and the counted column must be a partition key.
    Rebind any still-unresolved partition reference on the next analysis.
    """
    import re

    from sqlglot.errors import SqlglotError

    from postsqlfix.core.sql_parser import parse_mysql_query

    rules = getattr(config, "structural_rules", {})
    if (
        not rules.get("peer_count_window")
        or not rules.get("only_full_group_by")
        or not any(
            e.error_type == "MYSQL_GROUP_INPUT" and e.context.get("scope_path") == ()
            for e in errors
        )
    ):
        return None
    try:
        tree = parse_mysql_query(sql)
        if (
            not isinstance(tree, exp.Select)
            or any(
                tree.args.get(k)
                for k in (
                    "with",
                    "with_",
                    "group",
                    "having",
                    "distinct",
                    "into",
                    "locks",
                    "windows",
                )
            )
            or any(n.comments for n in tree.walk())
            or tree.find(exp.Placeholder, exp.Parameter)
        ):
            return None
        bare = [
            a
            for a in tree.find_all(exp.AggFunc)
            if a.find_ancestor(exp.Select) is tree and not isinstance(a.parent, exp.Window)
        ]
        if len(bare) != 1 or not isinstance(bare[0], exp.Count):
            return None
        (c,) = bare
        if (
            not isinstance(c.this, exp.Column)
            or c.this.is_star
            or not c.this.table
            or c.expressions
            or c.find_ancestor(exp.Window)
        ):
            return None
        item = c.find_ancestor(exp.Alias)
        if (
            item is None
            or item.parent is not tree
            or not isinstance(item.this, (exp.Sub, exp.Add, exp.Mul, exp.Div))
            or item.find(exp.Query, exp.Anonymous)
        ):
            return None
        peers = list(item.find_all(exp.Window))
        if len(peers) < 2:
            return None
        p = peers[0]
        keys = p.args.get("partition_by") or []
        if not any(_binding_match(c.this, k, {}) for k in keys) or any(
            not isinstance(k, exp.Column) or not k.table or k.is_star for k in keys
        ):
            return None
        for window in peers:
            if (
                not isinstance(window.this, _INNER)
                or not isinstance(window.this.this, exp.Column)
                or window.this.expressions
                or window.find_ancestor(exp.Window)
                or any(
                    v for k, v in window.args.items() if k not in {"this", "over", "partition_by"}
                )
                or not _binding_match(keys, window.args.get("partition_by"), {})
                or not _binding_match(p.this.this, window.this.this, {})
            ):
                return None
        # Insert the spec after the original COUNT. All other tokens survive.
        pos = c.this.this.meta["end"] + 1
        match = re.match(r"\s*\)", sql[pos:])
        if not match:
            return None
        pos += match.end()
        spec = " OVER (PARTITION BY " + ", ".join(k.sql(dialect="mysql") for k in keys) + ")"
        candidate = sql[:pos] + spec + sql[pos:]
        expected = tree.copy()
        target = next(
            a
            for a in expected.find_all(exp.Count)
            if a.find_ancestor(exp.Select) is expected and not isinstance(a.parent, exp.Window)
        )
        window = p.copy()
        window.set("this", target.copy())
        target.replace(window)
        if _binding_match(expected, parse_mysql_query(candidate), {}):
            return candidate
    except (
        SqlglotError,
        ValueError,
        IndexError,
        TypeError,
        KeyError,
        RecursionError,
        StopIteration,
    ):
        return None
    return None
