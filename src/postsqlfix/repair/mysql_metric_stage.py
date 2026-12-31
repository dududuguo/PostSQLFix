"""Lower an explicit second aggregation over the groups of one MySQL block.

The per-group expression must be closed over aggregate leaves and constants.
A scalar consumer gets a single reduction. A grouped report keeps every group.
Original function spellings, including variance variants, stay in the SQL.
"""

from collections import Counter

from sqlglot import Dialect, exp
from sqlglot.errors import SqlglotError

from postsqlfix.core.sql_parser import parse_mysql_query
from postsqlfix.diagnostics.error_model import NON_ACTIONABLE_TYPES
from postsqlfix.repair.frame import _binding_match
from postsqlfix.validation.bindings import scope_sources

KINDS = frozenset({"MYSQL_NESTED_AGGREGATE", "NESTED_AGGREGATE_FUNCTION"})
RULES = frozenset({"metric_window", "metric_scalar", "derived_metric"})
_AGG = (
    exp.Count,
    exp.Avg,
    exp.Min,
    exp.Max,
    exp.Sum,
    exp.Stddev,
    exp.StddevPop,
    exp.StddevSamp,
    exp.Variance,
    exp.VariancePop,
)
_NAMES = frozenset(
    (
        "COUNT",
        "AVG",
        "MIN",
        "MAX",
        "SUM",
        "STD",
        "STDDEV",
        "STDDEV_POP",
        "STDDEV_SAMP",
        "VARIANCE",
        "VAR_POP",
        "VAR_SAMP",
    )
)
_SCALAR = (
    exp.Add,
    exp.Sub,
    exp.Mul,
    exp.Div,
    exp.Neg,
    exp.Ln,
    exp.Exp,
    exp.Pow,
    exp.Abs,
    exp.Round,
    exp.Paren,
    exp.Nullif,
    exp.Coalesce,
    exp.Cast,
    exp.DataType,
    exp.DataTypeParam,
    exp.Case,
    exp.If,
    exp.EQ,
    exp.GT,
    exp.GTE,
    exp.LT,
    exp.LTE,
    exp.NEQ,
    exp.Is,
    exp.Not,
    exp.And,
    exp.Or,
)
_FORBIDDEN = (exp.Window, exp.Query, exp.Parameter, exp.Placeholder, exp.Anonymous, exp.Rand)


def _closed(argument):
    """No row reads above an inner aggregate, and exactly two aggregate levels."""
    found = False
    pending = [argument]
    while pending:
        x = pending.pop()
        if isinstance(x, _AGG):
            if (
                x.find(*_FORBIDDEN)
                or x.expressions
                or any(a is not x for a in x.find_all(exp.AggFunc))
            ):
                return False
            found = True
        elif isinstance(x, _SCALAR):
            pending.extend(x.iter_expressions())
        elif not isinstance(x, (exp.Literal, exp.Null, exp.Boolean)):
            return False
    return found


def _spans(sql):
    """Locate balanced function calls. The typed reparse below is authoritative."""
    tokens = Dialect.get_or_raise("mysql").tokenize(sql)
    if not tokens or any(t.comments for t in tokens) or any(t.text == ";" for t in tokens[:-1]):
        return None
    names = [sql[t.start : t.end + 1].upper() for t in tokens]
    stack, result = [], []
    for i, t in enumerate(tokens):
        if t.token_type.name == "SELECT":
            if stack:
                stack[-1][2] = True
        elif t.token_type.name == "L_PAREN":
            stack.append([i, False, False])
        elif t.token_type.name == "R_PAREN":
            if not stack:
                return None
            start, nested, query = stack.pop()
            call = start > 0 and names[start - 1] in _NAMES
            if call and nested and not query and names[i + 1 : i + 2] != ["OVER"]:
                result.append((start, i))
            if stack and not query:
                stack[-1][1] |= call or nested
            if stack:
                stack[-1][2] |= query
    return (tokens, result) if result and not stack else None


def _local_only(tree, q, schema):
    # Moving a correlated read behind a new FROM boundary is out of scope.
    blocks, bad = scope_sources(tree, schema.lower_case_table_names)
    if bad:
        return False
    (block,) = [s for s in blocks if s.expression is q]
    sources = blocks[block]
    if not sources or any(
        not isinstance(t, exp.Table)
        or t.db
        or t.catalog
        or schema.table_key(t.name) not in schema.columns
        for t in sources.values()
    ):
        return False
    columns = {
        a: {c.casefold() for c in schema.columns[schema.table_key(t.name)]}
        for a, t in sources.items()
    }
    for c in q.find_all(exp.Column):
        alias = c.table.lower() if schema.lower_case_table_names else c.table
        if (
            c.db
            or c.catalog
            or c.is_star
            or sum(
                1
                for a, cols in columns.items()
                if (not alias or a == alias) and c.name.casefold() in cols
            )
            != 1
        ):
            return False
    return True


def _scalar(sql, tree, q, outer, schema, tokens, span):
    sub = q.parent
    if (
        not isinstance(sub, exp.Subquery)
        or not isinstance(
            sub.parent,
            (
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
            ),
        )
        or q.expressions[0] is not outer
        or any(
            v
            for k, v in q.args.items()
            if k not in {"expressions", "from", "from_", "joins", "where", "group"}
        )
        or any(s is not q for s in q.find_all(exp.Query))
        or not _local_only(tree, q, schema)
        or any(reserved in sql.casefold() for reserved in ("_pf_group_value", "_pf_groups"))
    ):
        return None
    lo, hi = span
    if (
        lo < 3
        or hi + 1 >= len(tokens)
        or tokens[lo - 2].token_type.name != "SELECT"
        or tokens[lo - 3].token_type.name != "L_PAREN"
        or tokens[hi + 1].token_type.name != "FROM"
    ):
        return None
    depth = 0
    for end in tokens[hi + 1 :]:
        if end.token_type.name == "R_PAREN":
            if not depth:
                break
            depth -= 1
        elif end.token_type.name == "L_PAREN":
            depth += 1
    else:
        return None
    # Use the original tokens on both sides of the new projection.
    name = sql[tokens[lo - 1].start : tokens[lo - 1].end + 1]
    arg = sql[tokens[lo].end + 1 : tokens[hi].start]
    rest = sql[tokens[hi + 1].start : end.start]
    replacement = (
        f"SELECT {name}(`_pf_groups`.`_pf_group_value`) FROM "
        f"(SELECT {arg} AS `_pf_group_value` {rest}) AS `_pf_groups`"
    )
    candidate = sql[: tokens[lo - 2].start] + replacement + sql[end.start :]
    # Independently build the expected AST from the old scope and operand.
    lifted = parse_mysql_query(
        "SELECT SUM(`_pf_groups`.`_pf_group_value`) FROM (SELECT 1) AS `_pf_groups`"
    )
    reduction = outer.copy()
    reduction.set("this", lifted.expressions[0].this.copy())
    lifted.set("expressions", [reduction])
    local = q.copy()
    local.set("expressions", [exp.alias_(outer.this.copy(), "_pf_group_value", quoted=True)])
    lifted.find(exp.Subquery).set("this", local)
    sub.set("this", lifted)
    if _binding_match(tree, parse_mysql_query(candidate), {}):
        return "metric_scalar", candidate


def plan(sql, errors, schema, config):
    rules = getattr(config, "structural_rules", {})
    active = [e for e in errors if e.error_type not in NON_ACTIONABLE_TYPES]
    if (
        not rules.get("close_group_metric")
        or not rules.get("canonical_mysql")
        or not active
        or schema is None
        or "@" in sql
        or any(
            e.error_type not in KINDS
            or e.component != "SELECT"
            or e.context.get("recursive_slot") is not None
            for e in active
        )
    ):
        return None
    try:
        tree = parse_mysql_query(sql).copy()
        if (
            not isinstance(tree, (exp.Select, exp.Union))
            or tree.find(exp.Lock, exp.Into, exp.Placeholder, exp.Parameter, exp.Rand)
            or any(w.args.get("recursive") for w in tree.find_all(exp.With))
        ):
            return None
        outer = [
            a
            for a in tree.find_all(exp.AggFunc)
            if not isinstance(a.parent, exp.Window)
            and any(
                b is not a and b.find_ancestor(exp.Select) is a.find_ancestor(exp.Select)
                for b in a.find_all(exp.AggFunc)
            )
        ]
        if not outer or any(
            not isinstance(a, _AGG) or a.expressions or not _closed(a.this) for a in outer
        ):
            return None
        q = outer[0].find_ancestor(exp.Select)
        if (
            q is None
            or q.args.get("distinct")
            or q.args.get("windows")
            or any(item.is_star for item in q.expressions)
            or any(a.find_ancestor(exp.Select, exp.AggFunc, exp.Window) is not q for a in outer)
        ):
            return None
        group = q.args.get("group")
        if group is None:
            # A scalar aggregate without GROUP BY consumes the entire input
            # as one group, even when empty. Preserve that group in _scalar.
            # Never broadcast its value or infer keys from an enclosing query.
            if (
                len(q.expressions) != 1
                or len(outer) != 1
                or q.expressions[0] is not outer[0]
                or not isinstance(outer[0].this, _AGG)
            ):
                return None
        elif (
            not group.expressions
            or any(not isinstance(c, exp.Column) or c.is_star for c in group.expressions)
            or any(v for k, v in group.args.items() if k != "expressions")
        ):
            return None
        located = _spans(sql)
        if not located or len(located[1]) != len(outer):
            return None
        tokens, spans = located
        if len(q.expressions) == 1:
            if len(outer) == 1:
                return _scalar(sql, tree, q, outer[0], schema, tokens, spans[0])
            return None
        # Require a visible, unchanged sibling. Never fix HAVING, ORDER BY,
        # nested window arguments or a lone scalar by broadcasting a result.
        changed = set()
        for a in outer:
            item = a
            while item.parent is not q:
                item = item.parent
                if not isinstance(item, (*_SCALAR, exp.Alias)):
                    return None
            if not isinstance(item, exp.Alias) or item.arg_key != "expressions":
                return None
            changed.add(id(item))
        if len(changed) == len(q.expressions):
            return None
        for a in outer:
            a.replace(exp.Window(this=a.copy(), over="OVER", partition_by=[]))
        candidate = sql
        for pos in sorted((tokens[j].end + 1 for _, j in spans), reverse=True):
            candidate = candidate[:pos] + " OVER ()" + candidate[pos:]
        if _binding_match(tree, parse_mysql_query(candidate), {}):
            return "metric_window", candidate
    except (
        AttributeError,
        IndexError,
        KeyError,
        TypeError,
        ValueError,
        RecursionError,
        SqlglotError,
    ):
        return None


def exact(sql, output, errors, schema, rule, config):
    """Re-check the original diagnostic sites before granting the terminal edit."""
    from postsqlfix.repair.mysql_canonical import canonical
    from postsqlfix.validation.validator import HierarchicalValidator

    def sites(issues):
        return Counter(
            (
                e.error_type,
                e.component,
                e.target,
                e.context.get("scope_path"),
                bool(e.context.get("diagnostic_only")),
            )
            for e in issues
            if e.error_type not in NON_ACTIONABLE_TYPES
        )

    if rule not in RULES:
        return False
    try:
        kind = (
            "MYSQL_NESTED_AGGREGATE"
            if any(e.error_type == "MYSQL_NESTED_AGGREGATE" for e in errors)
            else "NESTED_AGGREGATE_FUNCTION"
        )
        if canonical(sql, kind, config, errors=errors, schema=schema) != (rule, output):
            return False
        current = HierarchicalValidator(schema, "mysql", dialect_config=config)
        return sites(errors) == sites(current.validate_sql(sql).errors)
    except (
        AttributeError,
        IndexError,
        KeyError,
        TypeError,
        ValueError,
        RecursionError,
        SqlglotError,
    ):
        return False
