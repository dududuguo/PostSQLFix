"""Block-local grouping keys, dependencies and diagnostics for MySQL."""

from sqlglot import exp

from postsqlfix.diagnostics.error_model import ValidationError
from postsqlfix.validation.bindings import block_path


def _derived_key(source, schema):
    """Only direct, fully exported GROUP BY keys determine a grouped CTE row."""
    q = source.expression
    if not isinstance(q, exp.Select) or any(x.is_star for x in q.expressions):
        return None
    labels = source.outer_columns or [e.output_name for e in q.expressions]
    labels = [name.casefold() for name in labels]
    if not all(labels) or len(labels) != len(q.expressions) or len(set(labels)) != len(labels):
        return None
    group = q.args.get("group")
    if (
        not group
        or not group.expressions
        or any(value for key, value in group.args.items() if key != "expressions")
    ):
        return None
    norm = str.lower if schema.lower_case_table_names else str
    inputs = {}
    for alias, (_, table) in source.selected_sources.items():
        if not isinstance(table, exp.Table) or table.db or table.catalog:
            return None
        inputs[norm(alias)] = {
            c.casefold() for c in schema.columns.get(schema.table_key(table.name), ())
        }

    def direct(expr):
        if not isinstance(expr, exp.Column) or expr.db or expr.catalog:
            return None
        name = expr.name.casefold()
        owners = [
            a
            for a, ns in inputs.items()
            if name in ns and (not expr.table or norm(expr.table) == a)
        ]
        return (owners[0], name) if len(owners) == 1 else None

    projected = [direct(x.unalias()) for x in q.expressions]
    key = set()
    for item in group.expressions:
        name = direct(item)
        if not name or projected.count(name) != 1:
            return None
        key.add(labels[projected.index(name)])
    return set(labels), key


def _catalog_keys(table, schema):
    keys = list(schema.group_determinants.get(table, ()))
    # COLUMN_KEY=PRI does not distinguish a full key from PRIMARY KEY(name(3)).
    if "PRIMARY" not in schema.unused_indexes.get(table, ()):
        keys.append(schema.primary_keys.get(table))
    return [{n.casefold() for n in key} for key in keys if key]


def _nullable_keys(table, schema):
    """UNIQUE keys with their nullable parts, where NULL can repeat. Another
    key of the same table has none."""
    return [
        ({n.casefold() for n in key}, {n.casefold() for n in parts})
        for key, parts in schema.nullable_keys.get(table, ())
    ]


def _generated(table, schema):
    """Generated columns with the columns that their expressions read."""
    return {
        n.casefold(): {c.casefold() for c in reads}
        for n, reads in schema.generated.get(table, {}).items()
    }


def _may_fix(table, schema, fixed):
    """An upper bound of the columns that MySQL can derive from fixed ones."""
    fixed, size, made = set(fixed), -1, _generated(table, schema)
    while len(fixed) != size:
        size = len(fixed)
        fixed.update(n for n, reads in made.items() if reads <= fixed)
    keys = [*_catalog_keys(table, schema), *(key for key, _ in _nullable_keys(table, schema))]
    return (
        {c.casefold() for c in schema.columns[table]}
        if any(key <= fixed for key in keys)
        else fixed
    )


def _single_extreme(expr, schema):
    """A single local MIN/MAX without filters cannot depend on an outer row."""
    if not isinstance(expr, exp.Subquery) or not isinstance(expr.this, exp.Select):
        return False
    sub = expr.this
    if expr.find_ancestor(exp.CTE) or sub.root().find(exp.With):
        return False
    if len(sub.expressions) != 1 or any(
        v for k, v in sub.args.items() if k not in ("expressions", "from", "from_")
    ):
        return False
    source = sub.args.get("from") or sub.args.get("from_")
    table = source.this if source else None
    agg = sub.expressions[0]
    if (
        not isinstance(table, exp.Table)
        or table.db
        or table.catalog
        or not isinstance(agg, (exp.Min, exp.Max))
        or not isinstance(agg.this, exp.Column)
        or agg.this.db
        or agg.this.catalog
        or agg.this.is_star
        or agg.expressions
    ):
        return False
    norm = str.lower if schema.lower_case_table_names else str
    return (not agg.this.table or norm(agg.this.table) == norm(table.alias_or_name)) and any(
        c.casefold() == agg.this.name.casefold()
        for c in schema.columns.get(schema.table_key(table.name), ())
    )


def _pushed_not(pred):
    """Conjuncts of NOT pred that can fix a column, in the form MySQL gives them."""
    if isinstance(pred, exp.NEQ):
        return [exp.EQ(this=pred.left.copy(), expression=pred.right.copy())]
    if isinstance(pred, exp.Column):
        return [exp.EQ(this=pred.copy(), expression=exp.Literal.number(0))]
    if isinstance(pred, exp.Or):
        return [c for side in (pred.left, pred.right) for c in _pushed_not(side.unnest())]
    if isinstance(pred, exp.Not):
        inner = pred.this.unnest()
        if isinstance(inner, exp.Not):
            return _pushed_not(inner.this.unnest())
        if isinstance(inner, exp.And):
            return [
                c
                for side in (inner.left, inner.right)
                for c in _pushed_not(exp.Not(this=side.copy()))
            ]
    return []


def _rejected(pred, ref):
    """Columns that a condition tests directly and that make it not TRUE if
    they are NULL. MySQL needs this for a nullable UNIQUE key. See `rejects`
    for nullable unique keys.
    """
    found, pending = set(), [(pred, True)]
    while pending:
        term, truth = pending.pop()
        term, tested = term.unnest(), ()
        if isinstance(term, exp.Not):
            pending.append((term.this, not truth))
        elif isinstance(term, (exp.And, exp.Or)):
            if isinstance(term, exp.And) == truth:
                pending.extend(((term.left, truth), (term.right, truth)))
        elif isinstance(term, exp.Is):
            if isinstance(term.expression, exp.Null):
                tested = () if truth else (term.this,)
            elif truth and isinstance(term.expression, exp.Boolean):
                pending.append((term.this, bool(term.expression.this)))
        elif isinstance(
            term, (exp.EQ, exp.NEQ, exp.GT, exp.GTE, exp.LT, exp.LTE, exp.Like, exp.RegexpLike)
        ):
            if not isinstance(term.expression, (exp.All, exp.Any)):
                tested = (term.this, term.expression)
        elif isinstance(term, exp.Between):
            # a NOT BETWEEN NULL AND 3 is TRUE for a > 3.
            tested = (term.this, term.args["low"], term.args["high"]) if truth else (term.this,)
        elif isinstance(term, exp.In):
            # NOT IN of an empty subquery is TRUE for NULL.
            tested = (term.this,) if truth or term.expressions else ()
        else:
            tested = (term,)
        found.update(ref(e.unnest()) for e in tested)
    return found - {None}


def group_inputs(query, schema, *, sources=None, relax_outer=False, generated=True):
    """Return a resolver, determined columns and sources with complete metadata.

    None leaves ambiguous scope, expression grouping and outer joins to MySQL.
    Names in the closure use source roles, including for a self-join.
    With relax_outer, equality can propagate both ways even across a null
    extension. This upper bound may suppress a diagnostic. It cannot certify
    an edit or establish a functional dependency for a LEFT JOIN.
    """
    source = query.args.get("from") or query.args.get("from_")
    joins = query.args.get("joins") or ()
    if (
        not source
        or not schema
        or any(
            (j.side and not (relax_outer and j.side in {"LEFT", "RIGHT"}))
            or j.method
            or j.args.get("using")
            for j in joins
        )
    ):
        return None
    group = query.args.get("group")
    if group and any(group.args.get(k) for k in ("rollup", "cube", "grouping_sets")):
        return None
    names, keys, complete, maybe, made = {}, {}, set(), [], {}
    norm = str.lower if schema.lower_case_table_names else str
    for node in (source.this, *(j.this for j in joins)):
        if not isinstance(node, exp.Table) or node.db or node.catalog:
            return None
        table = schema.table_key(node.name)
        role = norm(node.alias_or_name)
        if role in names:
            return None
        if sources is not None and role in sources and not isinstance(sources[role], exp.Table):
            derived = _derived_key(sources[role], schema)
            if not derived:
                return None
            names[role], key = derived
            keys[role] = [key]
            continue
        if table not in schema.columns:
            return None
        names[role] = {n.casefold() for n in schema.columns[table]}
        keys[role] = _catalog_keys(table, schema)
        maybe.extend(
            (role, key, {(role, c) for c in parts}) for key, parts in _nullable_keys(table, schema)
        )
        if generated:
            made.update(
                {
                    (role, n): {(role, c) for c in reads}
                    for n, reads in _generated(table, schema).items()
                }
            )
        if table in schema.group_determinants:
            complete.add(role)

    def resolve(col, visible=None):
        if not isinstance(col, exp.Column) or col.db or col.catalog or col.is_star:
            return None
        name = col.name.casefold()
        if col.table:
            role = norm(col.table)
            if visible is not None and role not in visible:
                return None
            return (role, name) if name in names.get(role, ()) else None
        owners = [r for r in names if (visible is None or r in visible) and name in names[r]]
        return (owners[0], name) if len(owners) == 1 else None

    # Only strict_inputs opts in. Never broaden the grouping rewrite contract.
    implicit_single = (
        relax_outer
        and not group
        and not joins
        and sources is not None
        and len(sources) == 1
        and isinstance(next(iter(sources.values())), exp.Table)
    )
    known, pairs = set(), []
    for item in group.expressions if group else ():
        ref = resolve(item)
        if not ref:
            return None
        known.add(ref)
    filters = []
    visible = {norm(source.this.alias_or_name)}
    for j in joins:
        visible.add(norm(j.this.alias_or_name))
        condition = j.args.get("on")
        if condition:
            for col in condition.find_all(exp.Column):
                if not resolve(col, visible):
                    return None
        filters.append((condition, frozenset(visible)))
    if query.args.get("where"):
        filters.append((query.args["where"].this, None))
    solid = set().union(
        *(_rejected(c, lambda e, prefix=prefix: resolve(e, prefix)) for c, prefix in filters if c)
    )
    for role, key, parts in maybe:
        if relax_outer or parts <= solid:
            keys[role].append(key)
    while filters:
        condition, prefix = filters.pop()
        if condition is None:
            continue
        condition = condition.unnest()
        if isinstance(condition, exp.And):
            filters.extend(((condition.left, prefix), (condition.right, prefix)))
        elif isinstance(condition, exp.EQ):
            left, right = resolve(condition.left, prefix), resolve(condition.right, prefix)
            if left and right:
                pairs.append((left, right))
            elif left and isinstance(condition.right, exp.Literal):
                known.add(left)
            elif right and isinstance(condition.left, exp.Literal):
                known.add(right)
            elif implicit_single and left and _implicit_fixed(condition.right):
                known.add(left)
            elif implicit_single and right and _implicit_fixed(condition.left):
                known.add(right)
            elif relax_outer and left and _single_extreme(condition.right, schema):
                known.add(left)
            elif relax_outer and right and _single_extreme(condition.left, schema):
                known.add(right)
            else:
                complete.clear()
        elif (
            isinstance(condition, exp.In)
            and len(condition.expressions) == 1
            and isinstance(condition.expressions[0], exp.Literal)
            and resolve(condition.this, prefix)
        ):
            known.add(resolve(condition.this, prefix))
        elif (
            implicit_single
            and isinstance(condition, exp.Or)
            and all(
                isinstance(t.unnest(), (exp.GT, exp.GTE, exp.LT, exp.LTE, exp.NEQ))
                and all(resolve(e) or _fixed(e) for e in (t.unnest().left, t.unnest().right))
                for t in condition.flatten()
            )
        ):
            # A disjunction of inequalities supplies no equality dependency.
            continue
        elif isinstance(condition, exp.Exists) or (
            isinstance(condition, exp.Not) and isinstance(condition.this, exp.Exists)
        ):
            # The subquery filters rows, but supplies no equality between
            # columns of this block. Its bindings are checked separately.
            continue
        elif relax_outer and isinstance(condition, (exp.In, exp.Not, exp.Between, exp.Is)):
            # Only omit when the filter contains no additional equality
            # or singleton predicate from which a key could be inferred.
            if (
                isinstance(condition, exp.In)
                and len(condition.expressions) == 1
                or isinstance(condition, exp.Not)
                and condition.find(exp.EQ, exp.In)
            ):
                complete.clear()
            elif isinstance(condition, exp.Not):
                filters.extend((c, prefix) for c in _pushed_not(condition.this.unnest()))
        elif not isinstance(condition, (exp.GT, exp.GTE, exp.LT, exp.LTE, exp.NEQ, exp.Like)):
            # Do not infer new violations across unmodelled predicates.
            complete.clear()
    # MySQL reads a generated column that its inputs determine, but it does not
    # go on from there to a key. The upper bound does.
    late = known if relax_outer else set()
    while True:
        size = len(known) + len(late)
        late.update(c for c, reads in made.items() if reads <= known | late)
        for x, y in pairs:
            if x in known | late or y in known | late:
                known.update((x, y))
        for role, determinants in keys.items():
            if any(key and all((role, col) in known for col in key) for key in determinants):
                known.update((role, col) for col in names[role])
        if len(known) + len(late) == size:
            break
    known |= late
    # Missing unique-key metadata on another source can affect a join chain.
    return resolve, known, complete if len(complete) == len(names) else set()


def _constant_outputs(source, schema):
    """Direct columns and pure expressions fixed by local equality filters."""
    query = source.expression
    if (
        not isinstance(query, exp.Select)
        or query.args.get("group")
        or any(e.is_star for e in query.expressions)
    ):
        return set()
    if any(not isinstance(t, exp.Table) for _, t in source.selected_sources.values()):
        return set()
    deps = group_inputs(query, schema, generated=False)
    if not deps:
        return set()
    resolve, known, _ = deps
    labels = source.outer_columns or [e.output_name for e in query.expressions]
    result = set()
    for name, item in zip(labels, query.expressions):
        pending = [item.unalias()]
        while pending:
            node = pending.pop()
            if isinstance(node, exp.Column) and resolve(node) in known:
                continue
            if isinstance(node, exp.Literal):
                continue
            if isinstance(
                node, (exp.Add, exp.Sub, exp.Mul, exp.Div, exp.Paren, exp.Length, exp.Abs, exp.Neg)
            ):
                pending.extend(node.iter_expressions())
                continue
            break
        else:
            if name:
                result.add(name.casefold())
    return result


# Strength of a dependency (lhs, rhs, strength) below an outer join. A SAFE one
# also has rhs NULL whenever all of lhs is NULL, as in a row added by the join.
# CONSTANT comes from an equality with a constant among inner joined rows. MySQL
# does not use a LOOSE dependency on the nullable side of an outer join. MADE is
# a generated column. It is weaker, since MySQL also ignores there that the
# columns it reads are NOT NULL.
MADE, LOOSE, CONSTANT, SAFE = range(-1, 3)


def _fixed(expr):
    """A constant expression without functions, subqueries or variables."""
    if isinstance(expr, exp.Cast):
        return _fixed(expr.this)
    if isinstance(expr, (exp.Paren, exp.Neg, exp.Add, exp.Sub, exp.Mul, exp.Div)):
        return all(_fixed(e) for e in expr.iter_expressions())
    return isinstance(expr, (exp.Literal, exp.Boolean, exp.Null))


def _implicit_fixed(expr):
    """Diagnostic-only constant recognition, independent of edit grants."""
    expr = expr.unnest()
    return _fixed(expr) or (isinstance(expr, exp.Abs) and _fixed(expr.this))


def _condition(pred, ref):
    """Facts from one conjunction, the columns it reads, and those read by an
    equality. The columns are None when the condition may depend on more."""
    facts, equal, pending = [], set(), [pred]
    while pending:
        term = pending.pop().unnest()
        if isinstance(term, exp.And):
            pending.extend((term.left, term.right))
            continue
        if isinstance(term, exp.Not):
            pending.extend(_pushed_not(term.this.unnest()))
            continue
        if isinstance(term, exp.EQ):
            a, b = ref(term.left), ref(term.right)
            if {a, b} & ref.inert:
                continue
            if a and b:
                facts.extend(
                    ((frozenset((ref.seen(a),)), b, SAFE), (frozenset((ref.seen(b),)), a, SAFE))
                )
                equal.update((a, b))
                continue
            col = a if _fixed(term.right) else b if _fixed(term.left) else None
        elif (
            isinstance(term, exp.In)
            and len(term.expressions) == 1
            and _fixed(term.expressions[0])
            and not any(v for k, v in term.args.items() if k not in ("this", "expressions"))
        ):
            col = ref(term.this)
        else:
            continue
        if col:
            facts.append((frozenset(), col, CONSTANT))
            equal.add(col)
    reads = {ref(c) for c in pred.find_all(exp.Column)}
    if (
        None in reads
        or any(f.name.upper() != "NOW" for f in pred.find_all(exp.Anonymous))
        or pred.find(
            exp.Query, exp.Rand, exp.Uuid, exp.Parameter, exp.SessionParameter, exp.Placeholder
        )
    ):
        reads = None
    return facts, reads, equal


def _present(pred, ref):
    """Columns whose sources contribute a real row when the condition is TRUE."""

    def operands(expr):
        if isinstance(
            expr, (exp.Paren, exp.Neg, exp.Abs, exp.Add, exp.Sub, exp.Mul, exp.Div, exp.Mod)
        ):
            return set().union(*(operands(e) for e in expr.iter_expressions()))
        return {ref(expr)} - {None} - ref.soft

    found, pending = set(), [pred]
    while pending:
        term = pending.pop().unnest()
        if isinstance(term, exp.And):
            pending.extend((term.left, term.right))
            continue
        if isinstance(term, exp.Or):
            # Each side can reject another column. The row of the source exists.
            sides = _present(term.left, ref), _present(term.right, ref)
            both = {c[0] for c in sides[0]} & {c[0] for c in sides[1]}
            found |= {c for side in sides for c in side if c[0] in both}
            continue
        if isinstance(term, exp.Not):
            term = term.this.unnest()
            if isinstance(term, exp.In) and not term.expressions:
                continue  # NOT IN of an empty subquery is TRUE for NULL.
            if isinstance(term, exp.Is) and isinstance(term.expression, exp.Null):
                found |= operands(term.this)
                continue
            if isinstance(term, exp.Between):
                found |= operands(term.this)
                continue
        if isinstance(term, (exp.EQ, exp.NEQ, exp.GT, exp.GTE, exp.LT, exp.LTE, exp.Like)):
            found |= operands(term.this) | operands(term.expression)
        elif isinstance(term, (exp.In, exp.Between)):
            found |= operands(term.this)
    return found


def _closure(facts, known):
    known, size = set(known), -1
    while len(known) != size:
        size = len(known)
        known.update(rhs for lhs, rhs, _ in facts if lhs <= known)
    return known


def _never_null(source, schema, filled=False):
    """Outputs of a derived table that are known not to be NULL. MySQL does not
    see it for COALESCE(b, 0) and RANK(). Ask for these by filled."""
    query = source.expression
    if not isinstance(query, exp.Select):
        return set()
    labels = [c.casefold() for c in source.outer_columns or query.named_selects]
    if len(labels) != len(query.expressions):
        return set()
    joins = query.args.get("joins") or ()
    plain = not any(j.method or j.side not in ("", "LEFT") for j in joins)
    norm = str.lower if schema.lower_case_table_names else str
    nullable = {norm(j.this.alias_or_name) for j in joins if j.side}
    inputs, solid = {}, {}

    def column(item):
        if not inputs:
            for alias, (_, inner) in source.selected_sources.items():
                names = (
                    schema.columns.get(schema.table_key(inner.name), ())
                    if isinstance(inner, exp.Table)
                    else inner.outer_columns or inner.expression.named_selects
                )
                inputs[norm(alias)] = {c.casefold() for c in names}, inner
        name = item.name.casefold()
        owners = [
            a for a, (names, _) in inputs.items() if name in names and norm(item.table) in ("", a)
        ]
        if len(owners) != 1 or owners[0] in nullable:
            return False
        if owners[0] not in solid:
            inner = inputs[owners[0]][1]
            if isinstance(inner, exp.Table):
                table = schema.table_key(inner.name)
                keys = [
                    *_catalog_keys(table, schema),
                    *(key - parts for key, parts in _nullable_keys(table, schema)),
                ]
                solid[owners[0]] = set().union(*keys)
            else:
                solid[owners[0]] = _never_null(inner, schema, filled)
        return name in solid[owners[0]]

    result = set()
    for label, item in zip(labels, query.expressions):
        item = item.unalias()
        if isinstance(item, exp.Window):
            item = item.this
        if (
            isinstance(item, (exp.Literal, exp.Boolean, exp.Count, exp.RowNumber))
            or filled
            and (
                isinstance(item, _RANKS)
                or isinstance(item, exp.Coalesce)
                and any(isinstance(e, exp.Literal) for e in item.expressions)
            )
            or plain
            and isinstance(item, exp.Column)
            and column(item)
        ):
            result.add(label)
    return result


_RANKS = (exp.Rank, exp.DenseRank, exp.PercentRank, exp.CumeDist)
# These return NULL if one of their arguments is NULL.
_STRICT = (
    exp.Paren,
    exp.Neg,
    exp.Add,
    exp.Sub,
    exp.Mul,
    exp.Div,
    exp.IntDiv,
    exp.Mod,
    exp.Abs,
    exp.Round,
    exp.Floor,
    exp.Ceil,
    exp.Concat,
    exp.Left,
    exp.Right,
    exp.Substring,
    exp.Trim,
    exp.Upper,
    exp.Lower,
    exp.Length,
    exp.Replace,
    exp.Year,
    exp.Month,
    exp.Day,
    exp.Cast,
    exp.TimeToStr,
    exp.TsOrDsToDate,
    exp.DateAdd,
    exp.DateSub,
    exp.DateDiff,
    exp.Extract,
    exp.Sqrt,
    exp.Exp,
    exp.Ln,
    exp.Pow,
    exp.Greatest,
    exp.Least,
    exp.Like,
    exp.Not,
    exp.EQ,
    exp.NEQ,
    exp.GT,
    exp.GTE,
    exp.LT,
    exp.LTE,
)


def _unstable(expr):
    """Whether the value may change between two evaluations on the same row."""
    return bool(
        expr.find(exp.Rand, exp.Uuid, exp.Parameter, exp.SessionParameter, exp.Placeholder)
    ) or any(f.name.upper() != "NOW" for f in expr.find_all(exp.Anonymous))


def _strict(expr, column=lambda c: True):
    if isinstance(expr, exp.Column):
        return column(expr)
    return (
        isinstance(expr, _STRICT)
        and not isinstance(expr, exp.ConcatWs)
        and any(_strict(e, column) for e in expr.iter_expressions())
    )


def _own_columns(expr, ref):
    """Columns of this block that the expression certainly reads."""
    direct = {id(n) for n in expr.walk(prune=lambda n: isinstance(n, exp.Query))}
    inner = {t.alias_or_name.casefold() for t in expr.find_all(exp.Table, exp.Subquery)}
    return {
        ref(c)
        for c in expr.find_all(exp.Column)
        if id(c) in direct or c.table and c.table.casefold() not in inner
    } - {None}


def _subqueries(expr):
    """The outermost SELECTs and set operations inside an expression."""
    for node in expr.walk(prune=lambda n: isinstance(n, (exp.Select, exp.SetOperation))):
        if isinstance(node, (exp.Select, exp.SetOperation)):
            yield node


def _outside(query, ref, schema):
    """Columns of this block that a subquery reads, or None if not certain."""
    norm, found = str.lower if schema.lower_case_table_names else str, set()

    def owns(block, col):
        start = block.args.get("from") or block.args.get("from_")
        for item in [start.this, *(j.this for j in block.args.get("joins") or ())] if start else ():
            if col.table:
                if norm(col.table) == norm(item.alias_or_name):
                    return True
                continue
            names = (
                schema.columns.get(schema.table_key(item.name))
                if isinstance(item, exp.Table) and not item.db
                else item.named_selects
                if isinstance(item, exp.Subquery) and item.alias
                else None
            )
            if not names or "*" in names:
                return None
            if col.name.casefold() in {n.casefold() for n in names}:
                return True
        return False

    outer = query.parent_select
    for col in query.find_all(exp.Column):
        block, inner = col.parent_select, False
        while block is not outer and inner is False:
            inner = owns(block, col)
            block = block.parent_select
        if inner is None:
            return None
        if not inner:
            found.add(ref(col))
    return None if None in found else found


def _inputs(expr, ref, schema):
    """Columns that determine the value of a repeatable expression, or None.

    A window function over the default frame is determined by PARTITION BY and
    ORDER BY. MySQL also asks for its arguments. ROW_NUMBER() and ROWS frames
    can differ between peers.
    """
    inner, cols = set(), set()
    for query in _subqueries(expr):
        reads = (
            _outside(query, ref, schema)
            if isinstance(query, exp.Select) and not query.args.get("limit")
            else None
        )
        if reads is None:
            return None
        cols |= reads
        inner.update(id(n) for n in query.walk())
    for node in expr.find_all(exp.AggFunc, exp.Window):
        if id(node) in inner:
            continue
        if isinstance(node, exp.AggFunc):
            if not (isinstance(node.parent, exp.Window) and node.parent.this is node):
                return None
        elif not isinstance(
            node.this, (exp.Count, exp.Sum, exp.Avg, exp.Min, exp.Max, *_RANKS)
        ) or any(
            v for k, v in node.args.items() if k not in ("this", "partition_by", "order", "over")
        ):
            return None
    cols.update(ref(c) for c in expr.find_all(exp.Column) if id(c) not in inner)
    return None if None in cols else frozenset(cols)


def _stores(items, ref, schema):
    """Whether these outputs make MySQL store the table, or None if not certain.

    A window function does. So does an item that has a subquery with FROM and
    is not constant.
    """
    result = False
    for item in items:
        if item.find(exp.Window):
            return True
        queries = [
            q
            for q in _subqueries(item)
            if any(s.args.get("from") or s.args.get("from_") for s in q.find_all(exp.Select))
        ]
        if not queries:
            continue
        inside = {id(n) for q in _subqueries(item) for n in q.walk()}
        reads = [
            {ref(c) for c in item.find_all(exp.Column) if id(c) not in inside},
            *(_outside(q, ref, schema) for q in queries),
        ]
        if _unstable(item) or any(cols and cols - ref.inert - ref.free for cols in reads):
            return True
        if any(cols is None or cols for cols in reads):
            result = None
    return result


def _weak_outputs(items, ref):
    """Positions of the outputs of a merged derived table that MySQL uses less.

    A condition on a soft output does not reject NULL. COALESCE(b, 0) = 1 keeps
    an outer join. An inert one reads no column, like NOW() or an uncorrelated
    subquery. MySQL draws nothing from an equality with it.
    """
    soft, inert = set(), set()
    for n, item in enumerate(items):
        solid = _own_columns(item, ref) - ref.inert
        if not solid and not _fixed(item):
            inert.add(n)
        if not (
            solid
            if item.find(exp.Query)
            else _strict(item, lambda c: ref(c) and ref(c) not in ref.soft)
        ):
            soft.add(n)
    return soft, inert


# Hidden columns. They have no name in SQL, so no reference can resolve to them.
ROW = None  # (role, ROW) identifies the row that a source contributes.
LIVE = ""  # (role, LIVE) is NULL on the rows that an outer join adds.
WHOLE, GROUP = (None, "row"), (None, "group")
# (role, (name,)) is a generated column as it is read. MySQL derives this from
# the inputs. Only the column itself can be part of a key or a grouping.


def _output_nodes(query, labels, ref, roles, schema):
    """One inner column for each output, the facts that define them, and the
    grouping expressions that an output stands for.

    Rows equal on the row identity of every source are the same row, so they
    agree on window functions and subqueries too. Groups work the same way.
    """
    facts, nodes, shown = [(frozenset((r, ROW) for r in roles), WHOLE, SAFE)], [], {}
    items = [e.unalias() for e in query.expressions]
    group = query.args.get("group")
    if group and (
        not group.expressions or any(v for k, v in group.args.items() if k != "expressions")
    ):
        return None

    for label, item in zip(labels, items):
        node = ref(item) or (None, "out", label)
        nodes.append(node)
        if ref(item) or _unstable(item):
            continue
        cols = _inputs(item, ref, schema)
        if cols is not None:
            facts.append(
                (
                    frozenset(map(ref.seen, cols)),
                    node,
                    CONSTANT if not cols else SAFE if _strict(item) else LOOSE,
                )
            )
        if cols is None or item.find(exp.Query, exp.Window):
            facts.append((frozenset((GROUP if group else WHOLE,)), node, SAFE))
    if group:
        keys = set()
        for n, key in enumerate(group.expressions):
            key, place = key.unnest(), None
            if isinstance(key, exp.Literal) and key.is_int:
                if not 1 <= int(key.name) <= len(nodes):
                    return None
                place = int(key.name) - 1
            elif col := ref(key):
                keys.add(col)
                continue
            elif (
                isinstance(key, exp.Column)
                and not key.table
                and labels.count(key.name.casefold()) == 1
            ):
                place = labels.index(key.name.casefold())
            elif key in items:
                place = items.index(key)
            if place is not None and ref(items[place]):
                keys.add(nodes[place])
                continue
            # MySQL does not derive a grouping expression from its inputs here.
            keys.add((None, "key", n))
            if place is not None:
                shown.setdefault(labels[place], set()).add((None, "key", n))
        facts.append((frozenset(keys), GROUP, SAFE))
    # MySQL does not carry a dependency through a grouping expression.
    hidden = {nodes[labels.index(c)] for c in shown}
    return nodes, [f for f in facts if f[1] not in hidden or f[0] == {GROUP}], shown


def _source_facts(role, source, schema, memo):
    """Columns of one FROM item, the dependencies inside its rows, those that
    need a filter, and its soft, inert, free and generated outputs."""
    if isinstance(source, exp.Table):
        table = schema.table_key(source.name)
        names = {c.casefold() for c in schema.columns.get(table, ())}
        if source.db or source.catalog:
            return names, [], [], (), (), (), ()
        every, made = (*names, ROW), _generated(table, schema)
        facts = [(key, n, SAFE) for key in _catalog_keys(table, schema) for n in every]
        facts += [
            (((c,) if c in made else c for c in reads), (n,), MADE) for n, reads in made.items()
        ]
        later = [
            (key, parts, [(n, SAFE) for n in every]) for key, parts in _nullable_keys(table, schema)
        ]
        weak = (), (), (), made
    else:
        query = source.expression
        labels = [c.casefold() for c in source.outer_columns or query.named_selects]
        names = set(labels)
        if (
            not isinstance(query, exp.Select)
            or len(labels) != len(query.expressions)
            or len(names) != len(labels)
            or any(e.is_star for e in query.expressions)
        ):
            return names, [], [], (), (), (), ()
        norm = str.lower if schema.lower_case_table_names else str
        # Cache only the producer's internal facts. Re-export them separately for
        # each consuming alias, before applying its outer JOIN's nullability.
        if source not in memo:
            inputs = {norm(a): s for a, (_, s) in source.selected_sources.items()}
            ref, inner = _row_facts(query, inputs, schema, memo)
            memo[source] = _outputs(source, labels, ref, inner, inputs, schema)
        facts, later, *weak = memo[source]
    facts = [*facts, *((((n,), (n,), SAFE)) for n in weak[-1])]

    def mine(cols):
        return frozenset((role, c) for c in cols)

    return (
        names,
        [(mine(lhs), (role, rhs), grade) for lhs, rhs, grade in facts],
        [
            (mine(key), mine(parts), [((role, n), grade) for n, grade in found])
            for key, parts, found in later
        ],
        *weak,
    )


def is_group_aggregate(node):
    """ANY_VALUE is scalar in MySQL. A window also preserves input rows."""
    return (
        isinstance(node, exp.AggFunc)
        and not isinstance(node, exp.AnyValue)
        and not (isinstance(node.parent, exp.Window) and node.parent.this is node)
    )


def _outputs(source, labels, ref, inner, roles, schema):
    """Project the dependencies of a derived table onto its output columns."""
    query = source.expression
    if not (found := _output_nodes(query, labels, ref, roles, schema)):
        return [], [], (), (), (), ()
    nodes, extra, shown = found
    facts, columns, read = inner + extra, {}, {}
    for label, node in zip(labels, nodes):
        for n in (node, *shown.get(label, ())):
            columns.setdefault(n, []).append(label)
        if node in ref.made:
            read.setdefault(ref.seen(node), []).append(label)
    group, distinct = query.args.get("group"), query.args.get("distinct")
    if not group and any(
        a.parent_select is query and is_group_aggregate(a)
        for e in (*query.expressions, *filter(None, (query.args.get("having"),)))
        for a in e.find_all(exp.AggFunc)
    ):
        facts.extend((frozenset(), n, CONSTANT) for n in (WHOLE, *nodes))  # A single row.
        group = True
    # MySQL materialises these. It relates a constant to the other columns of a
    # row but does not treat it as fixed for the whole query.
    items = [e.unalias() for e in query.expressions]
    stored = bool(
        group
        or distinct
        or any(query.args.get(k) for k in ("limit", "having"))
        or not (query.args.get("from") or query.args.get("from_"))
    ) or _stores(items, ref, schema)
    if stored is None:  # Keep what holds in both cases.
        facts = [f for f in facts if f[2] != CONSTANT]
    identity = GROUP if query.args.get("group") else WHOLE
    fixed = _closure([f for f in facts if f[2] >= CONSTANT], ())

    place, graded = dict(zip(labels, nodes)), {}

    def determined(lhs, *grades, more=()):
        start = {n for c in lhs for n in (place[c], *shown.get(c, ()))}
        if grades not in graded:
            graded[grades] = [f for f in facts if f[2] in grades]
        known = _closure([*graded[grades], *(f for f in more if f[2] in grades)], start)
        found = {c for n in known & columns.keys() for c in columns[n]}
        whole = identity in known or distinct and len(found) == len(labels)
        found.update((c,) for n in known & read.keys() for c in read[n])
        return found | {ROW} if whole else found

    def weigh(lhs, safe, more=()):
        """Outputs that lhs determines in a merged table, with their grades."""
        found = {}
        for grades, grade in (
            (every, MADE),
            (every[1:], LOOSE),
            ((CONSTANT, SAFE), CONSTANT),
            ((LOOSE, SAFE), safe),
            ((SAFE,), SAFE),
        ):
            for c in determined(lhs, *grades, more=more):
                found[c] = max(grade, found.get(c, grade))
        return found

    # Left sides worth exporting: one output, the outputs that stand for the
    # left side of a known fact, and one minimal key of the whole row.
    # A key with a constant part is exported whole as well. Outside, below an
    # outer join, the constant is NULL on the added rows.
    sides, named = (
        {f[0] - fixed for f in facts} | {f[0] for f in facts if f[1][1] is ROW},
        {**read, **columns},
    )
    used = set().union(*sides)
    choices = {frozenset((named[n][0],)) for n in named.keys() & used}
    choices |= {frozenset(named[n][0] for n in lhs) for lhs in sides if lhs and lhs <= named.keys()}
    key = {c[0] for c in columns.values()}
    every = MADE, LOOSE, CONSTANT, SAFE
    if ROW in determined(key, *every):
        for c in sorted(key):
            if ROW in determined(key - {c}, *every):
                key.remove(c)
        choices.add(frozenset(key))
    result = {}
    constants = (
        determined((), CONSTANT, SAFE) | _constant_outputs(source, schema)
        if stored is not None
        else set()
    )
    free = (
        set()
        if stored is not False
        else {
            c
            for c, i in zip(labels, items)
            if c in constants
            and not _unstable(i)
            and (cols := _inputs(i, ref, schema)) is not None
            and cols <= ref.free
        }
    )
    live = (
        _never_null(source, schema, filled=stored is not None)
        if stored is not False or free
        else set()
    )
    present = _never_null(source, schema) if stored is False else set()
    # A generated constant is fixed for a merged table only.
    computed = determined((), *every) - constants - {ROW}
    if computed and stored is not False:
        choices.update(frozenset((c,)) for c in labels)
    if stored is not None:
        result.update(((frozenset((c,)), LIVE), SAFE) for c in live)
    if stored:
        # MySQL relates a constant to the other columns of the row only.
        if constants:
            result.update(((frozenset((c,)), LIVE), LOOSE) for c in labels if c not in live)
        result.update(((frozenset((LIVE,)), c), SAFE) for c in constants)
    else:
        result.update(((frozenset(), c), CONSTANT) for c in constants)
        if stored is False:
            result.update(((frozenset(), c), MADE) for c in computed)
        result.update(((frozenset((LIVE,)), c), SAFE) for c in free if live)
    for lhs in choices - {frozenset()}:
        if stored is not False:
            # NULL in lhs then comes only from an added row, where all are NULL.
            sure = determined(lhs, *every) if stored else determined(lhs, *every[1:])
            for c in determined(lhs, *every):
                result[lhs, c] = MADE if c not in sure else SAFE if lhs & live else LOOSE
                if stored and not lhs & live:
                    result[lhs | {LIVE}, c] = SAFE
        else:
            result.update(
                ((lhs, c), grade)
                for c, grade in weigh(lhs, SAFE if lhs & present else LOOSE).items()
            )
        # Another output of the same inner column can replace a single one.
        for c in lhs if len(lhs) == 1 else ():
            for twin in columns[place[c]][1:]:
                result.update(
                    {
                        (left - {c} | {twin}, right): g
                        for (left, right), g in list(result.items())
                        if left - {LIVE} == lhs
                    }
                )
    weak = (
        ((), ())
        if stored
        else (labels, labels)
        if stored is None
        else ([labels[n] for n in ns] for ns in _weak_outputs(items, ref))
    )
    # A key that needs a filter holds outside a merged table as well. The
    # filter can be there, and then lhs is NULL on the added rows only.
    later = []
    for key, parts, _ in ref.later if stored is False else ():
        lhs = key - fixed
        if parts <= lhs <= columns.keys():
            more = [(k, n, grade) for k, p, ns in ref.later if p <= parts for n, grade in ns]
            lhs = frozenset(columns[n][0] for n in lhs)
            later.append(
                (lhs, frozenset(columns[n][0] for n in parts), list(weigh(lhs, SAFE, more).items()))
            )
    return (
        [(lhs, rhs, grade) for (lhs, rhs), grade in result.items()],
        later,
        *weak,
        free,
        {c for c, n in place.items() if n in ref.made},
    )


def _row_facts(query, sources, schema, memo=None):
    """A resolver and the dependencies that hold in FROM and WHERE.

    A fact (lhs, rhs, strength) says that rows equal on lhs are equal on rhs.

    Unqualified names must have one visible owner.
    """
    norm = str.lower if schema.lower_case_table_names else str
    # Scope identity is meaningful only within this traversal and catalog.
    if memo is None:
        memo = {}
    names, base, merged, later, soft, inert, free, made = {}, {}, {}, [], set(), set(), set(), set()
    for role, source in sources.items():
        names[role], base[role], keyed, *weak = _source_facts(role, source, schema, memo)
        later.extend(keyed)
        for found, known in zip(weak, (soft, inert, free, made)):
            known.update((role, c) for c in found)

    def ref(expr):
        if not isinstance(expr, exp.Column) or expr.db or expr.catalog:
            return None
        name, role = expr.name.casefold(), norm(expr.table)
        if not role:
            if any("*" in ns for ns in names.values()):
                return None
            owners = [r for r, ns in names.items() if name in ns]
            role = (
                owners[0]
                if len(owners) == 1
                else merged[name][0]
                if name in merged and set(owners) == merged[name][1]
                else None
            )
        return (role, name) if name in names.get(role, ()) else None

    def activate(solid):
        """Use the keys whose nullable parts are not NULL on any row."""
        for key, parts, found in later:
            if parts <= solid:
                base[next(iter(key))[0]].extend((key, n, grade) for n, grade in found)
        ref.later = [
            (key, parts - solid, found) for key, parts, found in later if not parts <= solid
        ]

    ref.soft, ref.inert, ref.free, ref.made, ref.later = soft, inert, free, made, later
    ref.seen = lambda c: (c[0], (c[1],)) if c in made else c
    start = query.args.get("from") or query.args.get("from_")
    joins, where = query.args.get("joins") or (), query.args.get("where")
    first = start.this if start else None
    while (
        isinstance(first, exp.Subquery)
        and isinstance(first.this, (exp.Table, exp.Subquery))
        and not first.alias
    ):
        first = first.this  # (a JOIN b) JOIN c
        joins = [*(first.args.get("joins") or ()), *joins]
    items = [first, *(j.this for j in joins)] if start else []
    if {norm(i.alias_or_name) for i in items} != sources.keys() or any(
        i.args.get("joins") for i in items[1:]
    ):
        # Nested joins. Keys are safe on either side of any join.
        activate(_rejected(where.this, ref) if where else set())
        facts = [f for fs in base.values() for f in fs if f[2] == SAFE]
        return ref, facts + (_condition(where.this, ref)[0] if where else [])
    roles = {norm(i.alias_or_name) for i in items[:1]}
    # USING and NATURAL are equalities with the one earlier owner of the name.
    # An unqualified use of the name returns the column of the preserved side.
    linked, before = {}, set(roles)
    for j in joins:
        role = norm(j.this.alias_or_name)
        shared = [i.name.casefold() for i in j.args.get("using") or ()]
        if j.method == "NATURAL" and all("*" not in names[r] for r in (*before, role)):
            shared = sorted(names[role] & set().union(*(names[r] for r in before)))
        for name in shared:
            owners = {r for r in before if name in names[r]}
            old = (
                next(iter(owners))
                if len(owners) == 1
                else merged[name][0]
                if name in merged and owners == merged[name][1]
                else None
            )
            if name in names[role] and old:
                merged[name] = (role if j.side == "RIGHT" else old, owners | {role})
                linked.setdefault(id(j), []).append(((old, name), (role, name)))
            else:
                linked[id(j)] = None
                break
        before.add(role)

    def matches(j):
        """What one join condition gives, reads, compares and keeps from NULL,
        in any expression and as a direct operand."""
        pred = j.args.get("on")
        if pred is not None:
            return *_condition(pred, ref), _present(pred, ref), _rejected(pred, ref)
        pairs = linked.get(id(j)) or ()
        cols = {c for pair in pairs for c in pair}
        found = [
            (frozenset((ref.seen(a),)), b, SAFE) for x, y in pairs for a, b in ((x, y), (y, x))
        ]
        return found, cols if pairs else None, cols, cols, cols

    conditions = {id(j): matches(j) for j in joins}
    # A later condition that rejects NULL leaves only the matches of an outer
    # join. MySQL applies the same simplification before it checks grouping.
    present, sides = _present(where.this, ref) if where else set(), {}
    tested, solid = _rejected(where.this, ref) if where else set(), set()
    for j in reversed(joins):
        role, own, direct = norm(j.this.alias_or_name), *conditions[id(j)][3:]
        side = j.side
        if (
            side == "LEFT"
            and any(c[0] == role for c in present)
            or side == "RIGHT"
            and any(c[0] != role for c in present)
        ):
            side = ""
        sides[id(j)] = side
        present = {
            c
            for c in (own if side == "RIGHT" else present if side == "LEFT" else present | own)
            if c[0] != role
        }
        # The same for the operands: ON tests the rows of the side that it can drop.
        solid |= {c for c in (tested if side == "RIGHT" else tested | direct) if c[0] == role}
        tested = {
            c
            for c in (direct if side == "RIGHT" else tested if side == "LEFT" else tested | direct)
            if c[0] != role
        }
    activate(solid | tested)
    facts = [f for r in roles for f in base[r]]
    known_on = True  # MySQL checks a nullable group of inner joins as one condition.
    for j in joins:
        role, side = norm(j.this.alias_or_name), sides[id(j)]
        extra = base[role]
        found, reads, equal, *_ = conditions[id(j)]
        if side in ("LEFT", "RIGHT"):
            weak = {role} if side == "LEFT" else set(roles)
            preserved, nullable = (facts, extra) if side == "LEFT" else (extra, facts)
            matched = preserved + [f for f in nullable if f[2] > LOOSE] + found
            facts = preserved + [
                f
                for f in nullable + found
                if f[2] == SAFE and f[1][0] in weak and all(c[0] in weak for c in f[0])
            ]
            if reads is not None and (side == "LEFT" or known_on):
                # ON picks the matches by these columns of the preserved side.
                lhs = frozenset(ref.seen(c) for c in reads if c[0] not in weak)
                grade = SAFE if any(c[0] not in weak for c in equal) else LOOSE
                facts += [(lhs, c, grade) for c in _closure(matched, lhs) if c[0] in weak]
            known_on = known_on or side == "RIGHT"
        elif not side:
            facts = facts + extra + found
            known_on = known_on and (reads is not None or not j.args.get("on"))
        else:
            facts = []
        roles.add(role)
    if where:
        facts = facts + _condition(where.this, ref)[0]
    return ref, facts


def _local_facts(query, sources, schema, columns):
    """Columns determined by the given grouping columns."""
    ref, facts = _row_facts(query, sources, schema)
    keys = (ref(exp.column(name, table=table or None)) for table, name in columns)
    known = _closure(facts, [k for k in keys if k])
    return ref, known | {(role, name[0]) for role, name in known if isinstance(name, tuple)}


def implicit_unfixed(query, sources, schema):
    """Direct projections outside even an overestimate of fixed base columns.

    Count every WHERE/ON read as potentially fixed, regardless of operator.
    USING and unqualified names can belong to either side. Never infer a
    dependency or an edit grant from this diagnostic-only bound.
    """
    joins = query.args.get("joins") or ()
    if query.args.get("group") or not joins or any(j.method or j.args.get("joins") for j in joins):
        return set()
    first = query.args.get("from") or query.args.get("from_")
    if not first:
        return set()
    norm = str.lower if schema.lower_case_table_names else str
    items = [first.this, *(j.this for j in joins)]
    if {norm(t.alias_or_name) for t in items} != sources.keys() or any(
        t.args.get("joins")
        or not (
            isinstance(t, exp.Table)
            or isinstance(t, exp.Subquery)
            and isinstance(t.this, exp.Select)
        )
        for t in items
    ):
        return set()
    reads = {role: set() for role in sources}
    shared = {key.name.casefold() for j in joins for key in j.args.get("using") or ()}
    for condition in [query.args.get("where"), *(j.args.get("on") for j in joins)]:
        if condition is None:
            continue
        if condition.find(exp.Query, exp.Subquery):
            return set()
        for col in condition.find_all(exp.Column):
            if not col.table:
                shared.add(col.name.casefold())
            elif norm(col.table) in reads:
                reads[norm(col.table)].add(col.name.casefold())
    result = set()
    for item in query.expressions:
        col = item.unalias().unnest()
        if not isinstance(col, exp.Column) or not col.table or col.is_star or col.db or col.catalog:
            continue
        role, name = norm(col.table), col.name.casefold()
        source = sources.get(role)
        if not isinstance(source, exp.Table) or source.db or source.catalog:
            continue
        table = schema.table_key(source.name)
        if table not in schema.group_determinants or name not in {
            c.casefold() for c in schema.columns.get(table, ())
        }:
            continue
        if name not in _may_fix(table, schema, reads[role] | shared):
            result.add((role, name))
    return result


def strict_inputs(query, sources, schema):
    """An aggregate without GROUP BY has no initial key.

    A CTE can still expose a varying column, even when it returns a single
    row. For the fallback, only diagnose inputs when the outer filters cannot
    establish a constant via an unmodelled equality or a join chain.
    """
    deps = group_inputs(query, schema, sources=sources, relax_outer=True)
    if query.args.get("group") or (deps and deps[2]):
        return deps
    if deps:
        resolve, known, _ = deps
    else:
        resolve, known = _local_facts(query, sources, schema, ())
    complete = set()
    where = query.args.get("where")
    joins = query.args.get("joins") or ()
    pending = [where.this] if where else []
    pending.extend(j.args["on"] for j in joins if j.args.get("on"))
    while pending:
        cond = pending.pop().unnest()
        if isinstance(cond, exp.And):
            pending.extend((cond.left, cond.right))
        elif isinstance(cond, exp.EQ):
            if not (resolve(cond.left) and resolve(cond.right)):
                return deps
        elif not isinstance(
            cond, (exp.GT, exp.GTE, exp.LT, exp.LTE, exp.NEQ, exp.Like, exp.Exists)
        ):
            return deps
    for role, source in sources.items():
        if isinstance(source, exp.Table):
            if source.db or source.catalog:
                return deps
        else:
            # Consumers of simple merged derived tables may see constants
            # fixed in the producer, even with no local WHERE.
            q = source.expression
            if not isinstance(q, exp.Select) or not q.args.get("group"):
                if not isinstance(q, exp.Select) or not q.args.get("from", q.args.get("from_")):
                    return deps
                if any(
                    not isinstance(src, exp.Table) for _, src in source.selected_sources.values()
                ):
                    return deps
                if not group_inputs(q, schema):
                    return deps
                if _constant_outputs(source, schema):
                    return deps
        complete.add(role)
    return resolve, known, complete


_BOUND = {exp.GT: 1, exp.GTE: 1, exp.LT: -1, exp.LTE: -1, exp.NEQ: 0}


def _atom(cond, resolve):
    """(column, direction) for a comparison with a literal, or the columns that
    the condition reads. None if MySQL may derive a constant from it."""
    if type(cond) in _BOUND:
        left, right, sign = cond.left.unnest(), cond.right.unnest(), _BOUND[type(cond)]
        if isinstance(left, exp.Literal):
            left, right, sign = right, left, -sign
        if isinstance(left, exp.Column) and isinstance(right, exp.Literal):
            return resolve(left), sign
    elif isinstance(cond, exp.EQ):
        sides = [isinstance(e.unnest(), exp.Column) for e in (cond.left, cond.right)]
        if any(sides) and not all(sides):
            return None
    elif isinstance(cond, exp.Not):
        inner = cond.this.unnest()
        if not isinstance(inner, (exp.EQ, exp.In, exp.Between, exp.Like, exp.RegexpLike)) and not (
            isinstance(inner, exp.Is) and isinstance(inner.expression, exp.Null)
        ):
            return None
    elif isinstance(cond, exp.In):
        if len(cond.expressions) < 2:
            return None
    elif not isinstance(cond, (exp.Or, exp.Between, exp.Like, exp.RegexpLike)):
        return None
    return {resolve(c) for c in cond.find_all(exp.Column)}


def varying_columns(query, sources, schema):
    """A resolver and the columns that can differ within an implicit group.

    A legal table can contain two such rows. This check
    covers one base table with known keys. A condition that could fix a column
    leaves the verdict to MySQL, also through a nullable UNIQUE key or a
    generated column.
    """
    if len(sources) != 1 or any(query.args.get(k) for k in ("group", "joins", "laterals")):
        return None
    ((role, source),) = sources.items()
    if not isinstance(source, exp.Table) or source.db or source.catalog:
        return None
    table = schema.table_key(source.name)
    if not schema.columns.get(table) or table not in schema.group_determinants:
        return None
    names = {n.casefold() for n in schema.columns[table]}
    norm = str.lower if schema.lower_case_table_names else str

    def resolve(col):
        if col.db or col.catalog or col.is_star or (col.table and norm(col.table) != role):
            return None
        return col.name.casefold() if col.name.casefold() in names else None

    where = query.args.get("where")
    fixed, signs = set(), {}
    pending = [where.this] if where else []
    if where and where.find(
        exp.Query,
        exp.AggFunc,
        exp.Window,
        exp.Tuple,
        exp.Anonymous,
        exp.Rand,
        exp.Parameter,
        exp.SessionParameter,
        exp.Placeholder,
    ):
        return None
    while pending:
        cond = pending.pop().unnest()
        if isinstance(cond, exp.And):
            pending.extend((cond.left, cond.right))
            continue
        atom = _atom(cond, resolve)
        if atom is None or None in atom:
            return None
        if isinstance(atom, set):
            fixed |= atom
        else:
            signs.setdefault(atom[0], set()).add(atom[1])
    fixed.update(c for c, seen in signs.items() if {1, -1} <= seen)
    varying = names - _may_fix(table, schema, fixed)
    return (resolve, varying) if varying else None


def group_issues(scope, sources, schema):
    """Inspect one SELECT inside the complete statement, including UNION branches."""
    query = scope.expression
    if not isinstance(query, exp.Select) or not (group := query.args.get("group")):
        return
    keys = group.expressions
    norm = str.lower if schema.lower_case_table_names else str
    columns = [(norm(k.table), k.name.casefold()) for k in keys if isinstance(k, exp.Column)]
    aliases = {name for table, name in columns if not table}
    # GROUP BY resolves a real input before a SELECT alias of the same name.
    for entry in sources.values():
        if not aliases:
            break
        labels = (
            schema.columns.get(schema.table_key(entry.name), ())
            if isinstance(entry, exp.Table)
            else entry.outer_columns or entry.expression.named_selects
        )
        aliases.difference_update(c.casefold() for c in labels)
    positions = {k.name for k in keys if isinstance(k, exp.Literal) and k.is_int}
    deps = group_inputs(query, schema, sources=sources)
    plain = not any(value for k, value in group.args.items() if k != "expressions")
    local = _local_facts(query, sources, schema, columns) if plain else None
    constants, owner = set(), None
    if plain and len(sources) == 1:
        owner, source = next(iter(sources.items()))
        if not isinstance(source, exp.Table):
            constants = _constant_outputs(source, schema)
    seen = set()
    for pos, item in enumerate(query.expressions, 1):
        if str(pos) in positions or (item.alias and item.alias.casefold() in aliases):
            continue
        for node in item.unalias().walk(
            prune=lambda n: (
                isinstance(n, (exp.AggFunc, exp.Query, exp.Subquery, exp.AnyValue)) or n in keys
            )
        ):
            if not isinstance(node, exp.Column) or node.is_star:
                continue
            table, name = norm(node.table), node.name.casefold()
            if (table, name) in seen or (deps and deps[0](node) in deps[1]):
                continue
            if local and local[0](node) in local[1]:
                continue
            if any(name == c and (not table or not t or table == t) for t, c in columns):
                continue
            if name in constants and (not table or table == owner):
                continue
            seen.add((table, name))
            label = node.sql(dialect="mysql")
            yield ValidationError(
                layer="beta",
                error_type="GROUP_BY_INCONSISTENCY",
                component="SELECT",
                target="GROUP BY",
                replacement=node.name,
                fix_action="ADD",
                message=f"Non-aggregate input {label} is not covered by the grouping keys.",
                suggestion=f"Add {label} only if it fits the intended grouping level. Preserve all existing keys.",
                context={"table": node.table, "column": node.name, "scope_path": block_path(scope)},
            )
