"""Small MySQL lowerings. Reconstruct exactly, never trust a generated draft."""

from sqlglot import Dialect, exp, parse_one
from sqlglot.errors import SqlglotError

from postsqlfix.analysis.mysql_lookup import quote
from postsqlfix.core.sql_parser import parse_mysql_query
from postsqlfix.repair.frame import _binding_match

RULES = {
    "reserved_key": "PARSE_ERROR",
    "frame_following": "PARSE_ERROR",
    "centered_sum": "NESTED_AGGREGATE_FUNCTION",
    "full_bag": "MYSQL_FULL_JOIN",
    "partition_ranks": "MYSQL_WINDOW_DISTINCT",
    "limited_in": "MYSQL_LIMIT_MEMBERSHIP",
}


def _splice(sql, edits):
    end = len(sql)
    for start, stop, text in sorted(edits, reverse=True):
        if not 0 <= start < stop <= end:
            return None
        sql = sql[:start] + text + sql[stop:]
        end = start
    return sql


def _limited_in(sql, tree, tokens):
    """Wrap an ordered, single-column IN query without rewriting its body."""
    alias = "_pf_limit"
    if any(n.name.casefold() == alias for n in tree.find_all(exp.Identifier)):
        return None
    # Build the required AST independently of the token offsets. Work from
    # inner queries outward so nested predicates retain all earlier edits.
    expected = tree.copy()
    count = 0
    for node in reversed(list(expected.find_all(exp.In))):
        sub = node.args.get("query")
        inner = sub.this if isinstance(sub, exp.Subquery) else None
        if not isinstance(inner, exp.Select) or not inner.args.get("limit"):
            continue
        clause = node.find_ancestor(exp.Where, exp.Having, exp.Join, exp.Select)
        if (
            not isinstance(clause, (exp.Where, exp.Having, exp.Join))
            or len(inner.expressions) != 1
            or inner.expressions[0].is_star
            or not inner.args.get("order")
            or not inner.args["limit"].expression.is_int
            or inner.find(exp.Rand, exp.Randn, exp.Uuid, exp.Anonymous)
        ):
            return None
        sub.set("this", exp.select("*").from_(inner.copy().subquery(alias=alias)))
        count += 1
    if not count:
        return None
    # Only the two delimiters change. Do not serialize the rest of the query.
    stack, limited, edits = [], set(), []
    kinds = [t.token_type.name for t in tokens]
    for i, kind in enumerate(kinds):
        if kind == "L_PAREN":
            stack.append(i)
        elif kind == "LIMIT" and stack:
            limited.add(stack[-1])
        elif kind == "R_PAREN":
            j = stack.pop()
            if j and j in limited and kinds[j - 1] == "IN" and kinds[j + 1] == "SELECT":
                edits.extend(
                    [
                        (tokens[j].start, tokens[j].end + 1, "(SELECT * FROM ("),
                        (tokens[i].start, tokens[i].end + 1, f") AS {alias})"),
                    ]
                )
    if stack or len(edits) != 2 * count:
        return None
    out = _splice(sql, edits)
    if out and _binding_match(expected, parse_mysql_query(out), {}):
        return "limited_in", out
    return None


def _syntax(sql, tokens, config):
    # Validate the *result* of quoting at every byte offset. A keyword in a
    # comment, string, key hint or function call is not a column reference.
    words = [sql[t.start : t.end + 1].upper() for t in tokens]
    edits = []
    for i, t in enumerate(tokens):
        if words[i] == "KEY" and i and words[i - 1] != "." and config.is_reserved_keyword("KEY"):
            edits.append((t.start, t.end + 1, quote(sql[t.start : t.end + 1])))
    if edits:
        candidate = _splice(sql, edits)
        tree = parse_mysql_query(candidate)
        expected = {start + 2 * i for i, (start, _, _) in enumerate(edits)}
        refs = {
            n.meta.get("start")
            for n in tree.find_all(exp.Identifier)
            if n.quoted
            and isinstance(n.parent, exp.Column)
            and n.parent.this is n
            and not n.parent.table
            and n.name.upper() == "KEY"
        }
        if expected <= refs:
            # Only after KEY has been disambiguated can we distinguish a
            # reserved projection alias from the actual window function.
            if config.structural_rules.get("quote_reserved_identifiers"):
                aliases = []
                for item in tree.find_all(exp.Alias):
                    name = item.args.get("alias")
                    if (
                        isinstance(name, exp.Identifier)
                        and not name.quoted
                        and config.is_reserved_keyword(name.name)
                    ):
                        aliases.append((name.meta["start"], name.meta["end"] + 1, quote(name.name)))
                        name.set("quoted", True)
                if aliases:
                    updated = _splice(candidate, aliases)
                    if updated and _binding_match(tree, parse_mysql_query(updated), {}):
                        candidate = updated
            return "reserved_key", candidate
        return None
    for i in range(len(words) - 7):
        if (
            words[i : i + 6] == ["ROWS", "BETWEEN", "CURRENT", "ROW", "AND", "NEXT"]
            and words[i + 6].isascii()
            and words[i + 6].isdigit()
            and words[i + 7] == "ROWS"
        ):
            edits.append((tokens[i + 5].start, tokens[i + 7].end + 1, words[i + 6] + " FOLLOWING"))
    if not edits:
        return None
    candidate = _splice(sql, edits)
    tree = parse_mysql_query(candidate)
    frames = [w.args.get("spec") for w in tree.find_all(exp.Window)]
    if len(edits) == sum(
        bool(s and s.args.get("end_side") == "FOLLOWING" and s.args.get("start") == "CURRENT ROW")
        for s in frames
    ):
        return "frame_following", candidate


def _centered_sum(sql, tree, tokens):
    # Restore the numerator, never substitute COUNT(*) for COUNT(x).
    # A divisor, SQRT, rounding or other consumer stays outside this span.
    expected = tree.copy()
    edits = []
    positions = {t.start: i for i, t in enumerate(tokens)}
    for agg in list(expected.find_all(exp.Sum)):
        product = agg.this
        if (
            not isinstance(product, exp.Mul)
            or agg.find_ancestor(exp.Window)
            or not agg.find_ancestor(exp.Select)
        ):
            continue
        left, right = product.left.unnest(), product.right.unnest()
        if not isinstance(left, exp.Sub) or left.sql("mysql") != right.sql("mysql"):
            continue
        x, avg = left.left, left.right
        if (
            not isinstance(x, exp.Column)
            or x.is_star
            or x.db
            or x.catalog
            or not isinstance(avg, exp.Avg)
            or x.sql("mysql") != avg.this.sql("mysql")
        ):
            continue
        # Match the original tokens too. Reject qualified UDFs, DISTINCT,
        # window frames and anything other than the two exact differences.
        start = positions[(x.args.get("table") or x.this).meta["start"]] - 3
        end = positions[list(right.find_all(exp.Column))[-1].this.meta["start"]] + 4
        if (
            start < 0
            or end > len(tokens)
            or (start and tokens[start - 1].text == ".")
            or sql[tokens[start].start : tokens[start].end + 1].upper() != "SUM"
        ):
            continue
        a, b = tokens[start].start, tokens[end - 1].end + 1
        source = parse_one(sql[a:b], read="mysql")
        if source != agg:
            continue
        col = x.sql("mysql")
        replacement = f"(VAR_POP({col}) * COUNT({col}))"
        edits.append((a, b, replacement))
        agg.replace(parse_mysql_query("SELECT " + replacement).expressions[0])
    if edits:
        out = _splice(sql, edits)
        if out and _binding_match(expected, parse_mysql_query(out), {}):
            return "centered_sum", out


def _ranks(sql, tree, tokens):
    # DENSE_RANK ASC + DESC - 1 counts peer classes, including the NULL
    # class. COUNT(x) vs COUNT(*) detects that class even on all-NULL input.
    edits = []
    expected = tree.copy()
    by_start = {t.start: i for i, t in enumerate(tokens)}
    for win in list(expected.find_all(exp.Window)):
        agg = win.this
        if not isinstance(agg, exp.AggFunc) or not isinstance(agg.this, exp.Distinct):
            continue
        if (
            not isinstance(agg, exp.Count)
            or agg.expressions
            or len(agg.this.expressions) != 1
            or any(v for k, v in win.args.items() if k not in {"this", "partition_by", "over"})
            or not win.find_ancestor(exp.Alias)
        ):
            return None
        (col,) = agg.this.expressions
        keys = win.args.get("partition_by") or []
        if any(
            not isinstance(c, exp.Column) or c.db or c.catalog or c.is_star for c in [col, *keys]
        ):
            return None
        first = by_start[(col.args.get("table") or col.this).meta["start"]] - 3
        if first < 0 or [t.text.upper() for t in tokens[first : first + 3]] != [
            "COUNT",
            "(",
            "DISTINCT",
        ]:
            return None
        close = by_start[col.this.meta["start"]] + 1
        if [t.text.upper() for t in tokens[close : close + 3]] != [")", "OVER", "("]:
            return None
        last = by_start[keys[-1].this.meta["start"]] + 1 if keys else close + 3
        if tokens[last].text != ")":
            return None
        x = col.sql("mysql")
        part = "PARTITION BY " + ", ".join(c.sql("mysql") for c in keys) + " " if keys else ""
        text = (
            f"(DENSE_RANK() OVER ({part}ORDER BY {x} ASC) + "
            f"DENSE_RANK() OVER ({part}ORDER BY {x} DESC) - 1 - "
            f"IF(COUNT({x}) OVER ({part}) < COUNT(*) OVER ({part}), 1, 0))"
        )
        edits.append((tokens[first].start, tokens[last].end + 1, text))
        win.replace(parse_one(text, read="mysql"))
    if edits:
        out = _splice(sql, edits)
        if out and _binding_match(expected, parse_mysql_query(out), {}):
            return "partition_ranks", out


def _full(tree, sql, tokens):
    # A single binary FULL with a mandatory ordinary cross-role equality.
    # Project only the consumed columns, leaving outer filters, expressions,
    # ordering and limits above the bag union.
    if "_pf_" in sql.lower() or tree.find(exp.Rand, exp.Anonymous, exp.TableSample):
        return None
    result = tree.copy()
    (j,) = [x for x in result.find_all(exp.Join) if x.side == "FULL"]
    q = j.parent
    if (
        not isinstance(q, exp.Select)
        or len(q.args["joins"]) != 1
        or j.method
        or not j.args.get("on")
        or j.args.get("using")
        or any(x.is_star or not isinstance(x, (exp.Column, exp.Alias)) for x in q.expressions)
    ):
        return None
    base = (q.args.get("from") or q.args.get("from_")).this
    if not all(
        isinstance(t, exp.Table)
        and isinstance(t.this, exp.Identifier)
        and not t.db
        and not t.catalog
        and not t.args.get("hints")
        for t in (base, j.this)
    ):
        return None
    left, right = base.alias_or_name, j.this.alias_or_name
    if left.casefold() == right.casefold():
        return None

    def guard(expr):
        node = expr.unnest()
        if isinstance(node, exp.And):
            return guard(node.left) or guard(node.right)
        if isinstance(node, exp.EQ):
            for x, y in ((node.left, node.right), (node.right, node.left)):
                if (
                    all(isinstance(c, exp.Column) and len(c.parts) == 2 for c in (x, y))
                    and x.table == left
                    and y.table == right
                ):
                    return x
        return None

    key = guard(j.args["on"])
    if key is None:
        return None
    labels = {item.alias_or_name.casefold() for item in q.expressions if item.alias_or_name}
    exports, edits = {}, []
    for col in list(q.find_all(exp.Column)):
        if col.find_ancestor(exp.Select) is not q:
            if not col.find_ancestor(exp.CTE) or col.find_ancestor(exp.CTE) is q.find_ancestor(
                exp.CTE
            ):
                return None
            continue
        if col.find_ancestor(exp.Join) is j:
            continue
        if (
            not col.table
            and col.name.casefold() in labels
            and col.find_ancestor(exp.Order) is q.args.get("order")
            and q.args.get("order")
        ):
            continue
        if col.table not in (left, right) or len(col.parts) != 2 or col.is_star:
            return None
        name = exports.setdefault((col.table, col.name), f"_pf_{len(exports)}")
        repl = exp.column(name, table="_pf_rows", quoted=True)
        if col.parent is q and col.arg_key == "expressions":
            repl = exp.alias_(repl, col.name, quoted=True)
        edits.append((col.args["table"].meta["start"], col.this.meta["end"] + 1, repl.sql("mysql")))
        col.replace(repl)
    if not exports:
        return None

    def arm(reverse):
        link = j.copy()
        link.set("side", "LEFT")
        if reverse:
            link.set("this", base.copy())
        stmt = exp.select(
            *(
                exp.alias_(exp.column(n, table=a, quoted=True), out, quoted=True)
                for (a, n), out in exports.items()
            )
        ).from_((j.this if reverse else base).copy())
        stmt.set("joins", [link])
        if reverse:
            stmt.set("where", exp.Where(this=exp.Is(this=key.copy(), expression=exp.Null())))
        return stmt

    union = exp.Union(this=arm(False), expression=arm(True), distinct=False)
    q.set("joins", None)
    derived = union.subquery(alias="_pf_rows")
    q.set("from" if "from" in q.args else "from_", exp.From(this=derived))
    # Splice just FROM and its consumers. Serializing the whole statement
    # can change native spellings (e.g. VAR_POP in an unrelated CTE).
    start = base.this.meta["start"]
    depth, end = 0, len(sql)
    for token in tokens:
        if token.start < start:
            continue
        kind = token.token_type.name
        if depth == 0 and kind in {
            "R_PAREN",
            "WHERE",
            "GROUP_BY",
            "HAVING",
            "ORDER_BY",
            "WINDOW",
            "LIMIT",
            "OFFSET",
            "UNION",
            "EXCEPT",
            "INTERSECT",
            "SEMICOLON",
        }:
            end = token.start
            break
        depth += (kind == "L_PAREN") - (kind == "R_PAREN")
    out = _splice(sql, [*edits, (start, end, derived.sql("mysql") + " ")])
    if out and _binding_match(result, parse_mysql_query(out), {}):
        return "full_bag", out


def canonical(sql, kind, config, *, errors=(), schema=None):
    if not getattr(config, "structural_rules", {}).get("canonical_mysql"):
        return None
    try:
        tokens = Dialect.get_or_raise("mysql").tokenize(sql)
        if (
            not tokens
            or tokens[0].text.upper() not in {"SELECT", "WITH"}
            or any(t.comments or t.text == ";" for t in tokens[:-1])
            or tokens[-1].comments
            or "@" in sql
        ):
            return None
        if kind == "PARSE_ERROR":
            return _syntax(sql, tokens, config)
        tree = parse_mysql_query(sql)
        if tree.find(exp.Into, exp.Lock, exp.Placeholder, exp.Parameter) or any(
            w.args.get("recursive") for w in tree.find_all(exp.With)
        ):
            return None
        if kind == "MYSQL_LIMIT_MEMBERSHIP" and config.structural_rules.get(
            "reject_limit_membership"
        ):
            return _limited_in(sql, tree, tokens)
        if kind == "MYSQL_WINDOW_DISTINCT":
            return _ranks(sql, tree, tokens)
        if kind in {"NESTED_AGGREGATE_FUNCTION", "MYSQL_NESTED_AGGREGATE"}:
            if kind == "NESTED_AGGREGATE_FUNCTION":
                centered = _centered_sum(sql, tree, tokens)
                if centered:
                    return centered
            if errors and schema is not None and config.structural_rules.get("close_group_metric"):
                from postsqlfix.repair.mysql_close import final_plans
                from postsqlfix.repair.mysql_metric_stage import plan

                # Leave the existing exact closing plan in its original slot.
                if not final_plans(sql, errors, schema, config):
                    previous = plan(sql, errors, schema, config)
                    if previous or not config.structural_rules.get("lift_grouped_metric"):
                        return previous
                    from postsqlfix.repair.mysql_aggregate_lift import derived_metric

                    return derived_metric(sql, tree, tokens, errors, schema)
        if kind == "MYSQL_FULL_JOIN":
            return _full(tree, sql, tokens)
    except (
        KeyError,
        IndexError,
        ValueError,
        TypeError,
        SqlglotError,
        RecursionError,
        AttributeError,
    ):
        return None
