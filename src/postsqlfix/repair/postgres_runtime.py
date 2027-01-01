"""One typed, source-local PostgreSQL follow-up to a genuine engine failure."""

import re

from sqlglot import exp
from sqlglot.errors import SqlglotError

from postsqlfix.repair.postgres_operators import _type
from postsqlfix.repair.repair_executor import PostgreSQLExecutor, PostgreSQLFailure


def receipt(executor, sql, error, config):
    if not isinstance(executor, PostgreSQLExecutor) or not config:
        return None
    r = getattr(executor, "last_failure", None)
    if (
        type(r) is PostgreSQLFailure
        and r.connection is executor.conn
        and executor.conn is not None
        and not executor.conn.closed
        and r.statement == sql
        and r.message == error
        and r.code in config.native_rules.get("repair", {}).get("execution_errors", {})
    ):
        return r
    return None


def _guard(tree, schema, rules):
    divisions = list(tree.find_all(exp.Div))
    if len(divisions) != 1:
        return False
    div = divisions[0]
    denominator = div.expression
    value = denominator.unnest()
    if isinstance(value, exp.Filter):
        value = value.this
    if isinstance(value, (exp.Sum, exp.Avg)):
        value = value.this
    if (
        not isinstance(value, exp.Count)
        and _type(value, schema) not in rules["families"]["numeric"]
    ):
        return False
    # An unknown literal takes the denominator's type in the equality test.
    div.set("expression", exp.Nullif(this=denominator.copy(), expression=exp.Literal.string("0")))
    return True


def _membership(tree, schema):
    possible = []
    for sub in tree.find_all(exp.Subquery):
        q = sub.this
        if not isinstance(q, exp.Select) or len(q.expressions) != 1:
            return False
        value = q.expressions[0].unalias()
        if isinstance(value, (exp.Max, exp.Min, exp.Sum, exp.Avg, exp.Count)) and not q.args.get(
            "group"
        ):
            continue
        possible.append((sub, value))
    if len(possible) != 1:
        return False
    sub, value = possible[0]
    eq = sub.parent
    if not isinstance(eq, exp.EQ) or sub is not eq.expression:
        return False
    context = eq.parent
    while isinstance(context, (exp.And, exp.Paren)):
        context = context.parent
    if not isinstance(context, exp.Where):
        return False
    # Empty subquery: scalar equality yields unknown, IN yields false.
    # Only a positive filter treats those outcomes identically.
    typ = _type(eq.this, schema)
    if not typ or typ != _type(value, schema):
        return False
    eq.replace(exp.In(this=eq.this.copy(), query=sub.copy()))
    return True


def _duration(tree, schema, rules, error):
    # mm:ss.f or hh:mm:ss.f only. A syntactically numeric value always
    # keeps its original numeric conversion, including its precision.
    spec = rules["repair"]
    pattern = spec.get("duration_input")
    match = re.fullmatch(
        r'Error executing SQL: invalid input syntax for type numeric: "([^"]+)"',
        error.splitlines()[0],
    )
    if not (pattern and match and re.fullmatch(pattern, match[1])):
        return False
    casts = [c for c in tree.find_all(exp.Cast) if c.is_type("decimal")]
    if len(casts) != 1:
        return False
    cast = casts[0]
    agg = cast.parent
    if (
        not isinstance(agg, (exp.Avg, exp.Sum))
        or agg.this is not cast
        or agg.key not in spec.get("numeric_inputs", ())
        or cast.to.expressions
        or _type(cast.this, schema) not in rules["families"]["text"]
    ):
        return False
    test = exp.RegexpLike(this=cast.this.copy(), expression=exp.Literal.string(pattern))
    seconds = exp.Extract(
        this=exp.Var(this="EPOCH"), expression=exp.cast(cast.this.copy(), "interval")
    )
    agg.set("this", exp.Case(ifs=[exp.If(this=test, true=seconds)], default=cast.copy()))
    return True


def runtime_plan(failure, schema, config):
    from postsqlfix.repair.frame import _query
    from postsqlfix.repair.postgres_plan import render

    rules = config.native_rules
    op = rules.get("repair", {}).get("execution_errors", {}).get(failure.code)
    try:
        tree = _query(failure.statement, "postgres").copy()
        if tree.find(exp.With):
            return None
        if op == "guard_denominator" and _guard(tree, schema, rules):
            return render(tree)
        if op == "positive_membership" and _membership(tree, schema):
            return render(tree)
        if op == "duration_input" and _duration(tree, schema, rules, failure.message):
            return render(tree)
    except (ValueError, SqlglotError, RecursionError):
        return None
    return None
