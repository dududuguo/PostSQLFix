"""Whole-partition COUNT(DISTINCT column) on MySQL's window subset."""

from sqlglot import exp
from sqlglot.optimizer.scope import traverse_scope

from postsqlfix.validation.bindings import block_path


def _sources_ok(q, scope, schema):
    """The grouped copy must read the very same deterministic input."""
    if (
        not scope.selected_sources
        or any(
            not isinstance(t, exp.Table)
            or t.db
            or t.catalog
            or not isinstance(t.this, exp.Identifier)
            or t.args.get("sample")
            or t.args.get("pivots")
            for _, t in scope.selected_sources.values()
        )
        or any(j.method or j.args.get("using") for j in q.args.get("joins") or ())
    ):
        return False
    norm = str.lower if schema.lower_case_table_names else str
    roles = {norm(a): schema.table_key(t.name) for a, (_, t) in scope.selected_sources.items()}
    if len(roles) != len(scope.selected_sources) or "_psfd" in {a.casefold() for a in roles}:
        return False
    for c in q.find_all(exp.Column):
        if (
            not c.table
            or c.db
            or c.catalog
            or c.is_star
            or c.name.casefold()
            not in {x.casefold() for x in schema.columns.get(roles.get(norm(c.table)), ())}
        ):
            return False
    # Only duplicate unadorned base sources and row comparisons. In
    # particular no user functions, randomness or session variables.
    predicates = [j.args.get("on") for j in q.args.get("joins") or ()]
    if q.args.get("where"):
        predicates.append(q.args["where"].this)
    for test in predicates:
        if test is None or any(
            not isinstance(
                n,
                (
                    exp.And,
                    exp.Or,
                    exp.Not,
                    exp.Paren,
                    exp.EQ,
                    exp.NEQ,
                    exp.LT,
                    exp.LTE,
                    exp.GT,
                    exp.GTE,
                    exp.NullSafeEQ,
                    exp.Is,
                    exp.Null,
                    exp.Boolean,
                    exp.Column,
                    exp.Identifier,
                    exp.Literal,
                ),
            )
            for n in test.walk()
        ):
            return False
    return True


def partition_count(tree, errors, schema):
    """One count per key, joined back by <=>, including the NULL partition."""
    if (
        len(errors) != 1
        or tree.find(exp.With, exp.Star, exp.Parameter, exp.Var, exp.Placeholder)
        or not isinstance(tree, (exp.Select, exp.Union))
    ):
        return None
    result = tree.copy()
    scopes = [
        s for s in traverse_scope(result) if block_path(s) == errors[0].context.get("scope_path")
    ]
    if len(scopes) != 1:
        return None
    (scope,) = scopes
    q = scope.expression
    if (
        not isinstance(q, exp.Select)
        or (q is not result and not isinstance(q.parent, exp.Union))
        or any(
            v
            for k, v in q.args.items()
            if k
            not in {"from", "from_", "expressions", "joins", "where", "order", "limit", "offset"}
        )
        or any(n is not q for n in q.find_all(exp.Query))
        or not _sources_ok(q, scope, schema)
    ):
        return None
    windows = [w for w in q.find_all(exp.Window) if w.find(exp.Distinct)]
    if len(windows) != 1:
        return None
    (win,) = windows
    if (
        not isinstance(win.parent, exp.Alias)
        or win.parent.parent is not q
        or win.parent.this is not win
        or not isinstance(win.this, exp.Count)
        or win.this.expressions
        or not isinstance(win.this.this, exp.Distinct)
        or len(win.this.this.expressions) != 1
        or not isinstance(win.this.this.expressions[0], exp.Column)
        or len(win.args.get("partition_by") or []) != 1
        or any(v for k, v in win.args.items() if k not in {"this", "partition_by", "over"})
        or any(not isinstance(a.parent, exp.Window) for a in q.find_all(exp.AggFunc))
    ):
        return None
    key = win.args["partition_by"][0]
    if not isinstance(key, exp.Column):
        return None
    norm = str.lower if schema.lower_case_table_names else str
    source = next(t for a, (_, t) in scope.selected_sources.items() if norm(a) == norm(key.table))
    typ = schema.get_column_type(schema.table_key(source.name), key.name) or ""
    if typ.lower().partition("(")[0] not in {
        "char",
        "varchar",
        "tinyint",
        "smallint",
        "mediumint",
        "int",
        "integer",
        "bigint",
        "decimal",
        "date",
        "datetime",
        "timestamp",
        "year",
    }:
        return None  # No unbounded text, floating point or opaque partition keys.
    # The original row predicates are kept on both sides. The aggregate
    # input and DISTINCT survive literally. No global ORDER/LIMIT is copied.
    grouped = q.copy()
    for name in ("order", "limit", "offset"):
        grouped.set(name, None)
    grouped.set(
        "expressions",
        [
            exp.alias_(key.copy(), "_key", quoted=True),
            exp.alias_(win.this.copy(), "_count", quoted=True),
        ],
    )
    grouped.set("group", exp.Group(expressions=[key.copy()]))
    join = exp.Join(
        this=grouped.subquery(alias="_psfd"),
        side="LEFT",
        on=exp.NullSafeEQ(
            this=key.copy(), expression=exp.column("_key", table="_psfd", quoted=True)
        ),
    )
    q.append("joins", join)
    win.replace(exp.column("_count", table="_psfd", quoted=True))
    return result
