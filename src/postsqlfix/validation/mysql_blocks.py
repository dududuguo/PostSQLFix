"""MySQL query-block checks. Diagnostics confer no rewrite permissions."""

import re

from sqlglot import exp
from sqlglot.errors import OptimizeError
from sqlglot.optimizer.scope import traverse_scope

from postsqlfix.diagnostics.error_model import ErrorLevel, ValidationError
from postsqlfix.validation.bindings import (
    block_path,
    exported_names,
    output_alias_visible,
    preceding_alias,
    scope_sources,
    unused_cte_scopes,
    visible_entries,
)
from postsqlfix.validation.mysql_grouping import implicit_unfixed, strict_inputs, varying_columns
from postsqlfix.validation.mysql_grouping import is_group_aggregate as _aggregate

_BASIC = (exp.Count, exp.Sum, exp.Min, exp.Max, exp.Avg)
_EXTENDED = (
    exp.Stddev,
    exp.StddevPop,
    exp.StddevSamp,
    exp.Variance,
    exp.VariancePop,
    exp.GroupConcat,
)
_SCALAR = (exp.Exp, exp.Sqrt, exp.Round, exp.Abs, exp.Coalesce)


def _local(root):
    # An inner SELECT has its own grouping and window evaluation phases.
    return root.walk(prune=lambda n: isinstance(n, (exp.Query, exp.Subquery)))


def _misplaced(node):
    """EXP(AVG(x)) OVER (...) is a syntax error. AVG belongs to the window, so
    it says nothing about grouping the other columns of the block."""
    parent = node.parent
    return (
        isinstance(parent, _SCALAR)
        and isinstance(parent.parent, exp.Window)
        and parent.parent.this is parent
    )


def _window(node):
    return isinstance(node, exp.Window) and node.arg_key != "windows"


def reversed_rank_frame(node):
    """These ranking functions read the partition, not a movable row frame."""
    if (
        not _window(node)
        or node.args.get("alias")
        or not isinstance(node.this, (exp.DenseRank, exp.Rank, exp.RowNumber))
    ):
        return False
    spec = node.args.get("spec")
    if not spec or spec.args.get("kind") != "ROWS" or spec.args.get("exclude"):
        return False
    a, b = spec.args.get("start"), spec.args.get("end")
    if a == "CURRENT ROW" and spec.args.get("end_side") == "PRECEDING":
        offset = b
    elif b == "CURRENT ROW" and spec.args.get("start_side") == "FOLLOWING":
        offset = a
    else:
        return False
    return (
        isinstance(offset, exp.Literal)
        and not offset.is_string
        and offset.name.isascii()
        and offset.name.isdigit()
    )


def _issue(scope, kind, component, target, message, hint):
    # Avoid MANUAL_FIX: its prompt is specific to missing schema columns.
    return ValidationError(
        layer="beta",
        error_type=kind,
        component=component,
        target=target,
        message=message,
        suggestion=hint,
        context={"scope_path": block_path(scope), "diagnostic_only": True},
    )


def _slot(node, query):
    path = []
    while node is not query:
        path.append(node.arg_key + (str(node.index) if node.index is not None else ""))
        node = node.parent
    return "/".join(reversed(path))


def _outer_read(col, reader, owner, registry, schema, role):
    """Does this reference cross the intervening scopes to reach owner?"""
    if reader is None:
        return False
    name = col.name.casefold()
    alias = col.table.lower() if schema.lower_case_table_names else col.table
    for block, entries in visible_entries(reader, col, registry, schema.lower_case_table_names):
        if block is owner:
            return role in entries
        if alias:
            if alias in entries:
                return False
        else:
            if any(
                name == n.casefold() or n == "*"
                for src in entries.values()
                for n in exported_names(src, schema, registry)
            ):
                return False
            if block is not reader and preceding_alias(block, col) is not None:
                return False
            if (
                block is reader
                and output_alias_visible(block, col, "mysql")
                and any(e.alias.casefold() == name for e in block.expression.selects)
            ):
                return False
    return False


def _strict_group(scope, registry, by_query, aggregates, schema):
    """Check reads of this grouped row, including inside observed subqueries."""
    query, sources = scope.expression, registry[scope]
    group = query.args.get("group")
    if not sources or (not group and not aggregates):
        return
    deps = strict_inputs(query, sources, schema)
    if not group and (not deps or not deps[2]):
        roles = {a: i for i, a in enumerate(sources)}
        for role, name in sorted(implicit_unfixed(query, sources, schema)):
            yield _issue(
                scope,
                "MYSQL_GROUP_INPUT",
                "GROUP BY",
                f"source{roles[role]}.{name}",
                f"ONLY_FULL_GROUP_BY: {role}.{name} is not fixed by the JOIN or WHERE "
                "in this aggregate query without GROUP BY.",
                "Check the grouping level and preserve the existing joins and filters.",
            )
    if not deps:
        return
    resolve, known, complete = deps
    roles = {a: i for i, a in enumerate(sources)}
    checked = set()
    # An implicit single group has no rows to order against each other.
    # MySQL drops its ORDER BY; the SELECT list is still checked.
    order = query.args.get("order") if group else None
    roots = [*query.expressions, *([order] if order else [])]
    for item in roots:
        if not group and item.is_star and len(sources) == 1:
            # A projection star reads the visible columns. COUNT(*) never enters
            # this branch. Report one site without granting a GROUP BY edit.
            role, table = next(iter(sources.items()))
            norm = str.lower if schema.lower_case_table_names else str
            if (
                role in complete
                and isinstance(table, exp.Table)
                and not table.db
                and not table.catalog
                and schema.table_key(table.name) in schema.group_determinants
                and (
                    isinstance(item, exp.Star)
                    or (
                        isinstance(item, exp.Column)
                        and not item.db
                        and not item.catalog
                        and norm(item.table) == role
                    )
                )
            ):
                names = schema.columns.get(schema.table_key(table.name), ())
                if any((role, name.casefold()) not in known for name in names):
                    yield _issue(
                        scope,
                        "MYSQL_GROUP_INPUT",
                        "GROUP BY",
                        f"source{roles[role]}.*",
                        "ONLY_FULL_GROUP_BY: the wildcard reads nonaggregated columns "
                        "in an aggregate query without GROUP BY.",
                        "Check the projected columns and the intended grouping level.",
                    )
            continue
        for col in item.walk(prune=lambda n: _aggregate(n) or isinstance(n, exp.AnyValue)):
            if not isinstance(col, exp.Column) or col.is_star:
                continue
            ref = resolve(col)
            if not ref or ref in known or ref in checked or ref[0] not in complete:
                continue
            reader = by_query.get(id(col.find_ancestor(exp.Select)))
            if reader is not scope:
                if not _outer_read(col, reader, scope, registry, schema, ref[0]):
                    continue
            elif item is order:
                if not col.table and any(x.alias.casefold() == ref[1] for x in query.expressions):
                    continue
            elif group:
                # Explicit GROUP BY projections already have one scoped beta
                # diagnostic. It prunes analytic AggFuncs along with aggregates.
                parent = col.find_ancestor(exp.AggFunc)
                if not parent or not isinstance(parent.parent, exp.Window):
                    continue
            checked.add(ref)
            role, name = ref
            issue = _issue(
                scope,
                "MYSQL_GROUP_INPUT",
                "GROUP BY",
                f"source{roles[role]}.{name}",
                f"ONLY_FULL_GROUP_BY: {col.sql(dialect='mysql')} is a row input "
                "in an aggregate query without a matching grouping key.",
                "Check the grouping level. Window inputs are evaluated after grouping. "
                "Keep the intended granularity and existing filters.",
            )
            if reader is scope and col.table and not col.db and not col.catalog:
                issue.context["group_site"] = (col.table, col.name)
            yield issue


def _implicit_group(scope, sources, schema):
    """Columns that MySQL must reject with 1140. A separate type, because
    MYSQL_GROUP_INPUT lets a plan add grouping keys and this one must not."""
    query = scope.expression
    # An arm of a set operation is repaired from the engine's own message.
    if isinstance(query.parent, exp.SetOperation) or not (
        found := varying_columns(query, sources, schema)
    ):
        return
    resolve, varying = found
    having = query.args.get("having")
    # An aggregate over outer columns belongs to an outer block.
    if not any(
        _aggregate(n)
        and not _misplaced(n)
        and not n.find(exp.Query)
        and all(c.is_star or resolve(c) for c in n.find_all(exp.Column))
        for root in (*query.expressions, *([having] if having else ()))
        for n in _local(root)
    ):
        return
    seen = set()
    for item in query.expressions:
        for col in item.walk(
            prune=lambda n: _aggregate(n) or isinstance(n, (exp.AnyValue, exp.Query, exp.Subquery))
        ):
            if (
                not isinstance(col, exp.Column)
                or col.is_star
                or (name := resolve(col)) not in varying
                or name in seen
            ):
                continue
            seen.add(name)
            yield _issue(
                scope,
                "MYSQL_IMPLICIT_GROUP",
                "SELECT",
                f"source0.{name}",
                f"ONLY_FULL_GROUP_BY: {col.sql(dialect='mysql')} can differ between the rows of "
                "an aggregate query without GROUP BY.",
                "Check the intended grouping level. Aggregate this column, group by it or remove it.",
            )


def _having_inputs(scope, sources, schema):
    """A row column must be exposed to HAVING at this query level."""
    q = scope.expression
    having = q.args.get("having")
    if not having or not sources or not schema:
        return
    norm = str.lower if schema.lower_case_table_names else str
    owners = {}
    for alias, (_, table) in sources.items():
        if not isinstance(table, exp.Table) or table.db or table.catalog:
            return
        cols = schema.columns.get(schema.table_key(table.name))
        if not cols:
            return
        owners[norm(alias)] = {name.casefold() for name in cols}

    def resolve(c):
        name = c.name.casefold()
        roles = [
            a for a, cols in owners.items() if name in cols and (not c.table or norm(c.table) == a)
        ]
        return (roles[0], name) if len(roles) == 1 else None

    group = q.args.get("group")
    slots = [e.unalias().unnest() for e in q.expressions]
    if any(item.is_star for item in slots):
        return
    if group:
        slots.extend(k.unnest() for k in group.expressions)
    visible = {resolve(c) for c in slots if isinstance(c, exp.Column)}
    aliases = {e.alias.casefold() for e in q.expressions if e.alias}
    roles = {alias: i for i, alias in enumerate(owners)}
    reported = set()
    for col in having.walk(
        prune=lambda n: isinstance(n, (exp.Query, exp.Subquery, exp.Window)) or _aggregate(n)
    ):
        if not isinstance(col, exp.Column) or col.is_star or col.db or col.catalog:
            continue
        if not col.table and col.name.casefold() in aliases:
            continue
        key = resolve(col)
        if not key or key in visible or key in reported:
            continue
        reported.add(key)
        role, name = key
        issue = _issue(
            scope,
            "MYSQL_HAVING_INPUT",
            "HAVING",
            f"source{roles[role]}.{name}",
            f"{col.sql(dialect='mysql')} is not visible to HAVING in this query block.",
            "Check the projected columns, grouping keys and aggregate inputs.",
        )
        if group and col.table:
            issue.context["group_site"] = (col.table, col.name)
        yield issue


def _alias_issues(scope, sources, aliases, schema, windows, aggregates):
    if not aliases or not schema:
        return
    q = scope.expression
    inputs = set()
    for _, source in sources.values():
        if not isinstance(source, exp.Table) or schema.table_key(source.name) not in schema.columns:
            return
        inputs.update(c.casefold() for c in schema.columns[schema.table_key(source.name)])
    for key, clause in (("having", "HAVING"), ("group", "GROUP BY")):
        if not q.args.get(key):
            continue
        for col in _local(q.args[key]):
            if not isinstance(col, exp.Column) or col.table:
                continue
            name = col.name.casefold()
            expr = aliases.get(name)
            if expr is None or name in inputs:
                continue
            if windows and any(_window(n) for n in _local(expr)):
                yield _issue(
                    scope,
                    "MYSQL_WINDOW_ALIAS",
                    clause,
                    name,
                    f"{clause} references window result {col.name} before window evaluation.",
                    "Consume the window result in a separate outer block.",
                )
            elif aggregates and key == "group" and any(_aggregate(n) for n in _local(expr)):
                yield _issue(
                    scope,
                    "MYSQL_GROUP_ALIAS",
                    clause,
                    name,
                    f"GROUP BY refers to aggregate alias {col.name}.",
                    "Use the underlying grouping keys, keeping the aggregate in the projection.",
                )


def _rollup_edit(group, sql):
    """Only GROUP BY ROLLUP(column, ...), anchored to this block's identifiers."""
    items = group.args["rollup"]
    if (
        not sql
        or len(items) != 1
        or group.expressions
        or any(value for k, value in group.args.items() if k not in ("expressions", "rollup"))
    ):
        return None
    keys = items[0].expressions
    if not keys or not all(isinstance(k, exp.Column) and not k.is_star for k in keys):
        return None
    start = keys[0].parts[0].meta.get("start")
    end = keys[-1].this.meta.get("end")
    if start is None or end is None:
        return None
    left = re.search(r"(?i)\bGROUP\s+BY\s+(ROLLUP\s*\(\s*)$", sql[:start])
    right = re.match(r"\s*\)", sql[end + 1 :])
    if left and right:
        return left.start(1), end + 1 + right.end(), sql[start : end + 1] + " WITH ROLLUP"
    return None


def block_issues(tree, rules, schema, sql=None):
    windows = rules.get("window_restrictions")
    aggregates = rules.get("aggregate_context")
    strict = rules.get("only_full_group_by")
    having = rules.get("check_having_inputs")
    arity = rules.get("scalar_projection_arity")
    if not (
        windows or aggregates or strict or arity or having or rules.get("reject_rollup_function")
    ):
        return
    registry, by_query, inactive = {}, {}, set()
    if strict and schema:
        registry, _ = scope_sources(tree, schema.lower_case_table_names)
        if rules.get("unused_cte_diagnostics_only"):
            inactive = unused_cte_scopes(registry)
        by_query = {id(s.expression): s for s in registry if s not in inactive}
    for scope in registry or traverse_scope(tree):
        q = scope.expression
        if not isinstance(q, exp.Select):
            continue
        try:
            sources = scope.selected_sources
        except OptimizeError:
            continue  # The binding layer reports duplicate source aliases.
        has_group_aggregate = False
        if (
            scope not in inactive
            and windows
            and rules.get("close_qualify")
            and q.args.get("qualify")
            and q.args["qualify"].find(exp.Window)
        ):
            yield _issue(
                scope,
                "MYSQL_QUALIFY",
                "QUALIFY",
                "qualify",
                "MySQL does not support this post-window filter.",
                "Compute the window in a derived table and filter its result before sorting or limiting.",
            )
        group = q.args.get("group")
        if (
            rules.get("reject_rollup_function")
            and group
            and any(x.expressions for x in group.args.get("rollup") or ())
        ):
            issue = _issue(
                scope,
                "MYSQL_ROLLUP_SYNTAX",
                "GROUP BY",
                "ROLLUP",
                "MySQL expects GROUP BY keys WITH ROLLUP.",
                "Keep the keys in their original order and preserve subtotal rows.",
            )
            if rules.get("rewrite_rollup_columns"):
                edit = _rollup_edit(group, sql)
                if edit:
                    issue.context["mysql_edit"] = edit
            yield issue
        aliases = {}
        for item in q.expressions:
            if item.alias:
                key = item.alias.casefold()
                aliases[key] = None if key in aliases else item.this
            if arity and isinstance(item.unalias(), exp.Subquery):
                sub = item.unalias().this
                if isinstance(sub, exp.Select) and len(sub.expressions) > 1:
                    yield _issue(
                        scope,
                        "MYSQL_SCALAR_ARITY",
                        "SELECT",
                        _slot(item, q),
                        "A scalar projection subquery exports multiple columns.",
                        "Return one expression from the scalar subquery. LIMIT only bounds rows.",
                    )
        roots = [("SELECT", item) for item in q.expressions]
        if rules.get("close_qualify") and q.args.get("qualify") and scope not in inactive:
            roots.append(("QUALIFY", q.args["qualify"]))
        for name, clause in (
            ("where", "WHERE"),
            ("group", "GROUP BY"),
            ("having", "HAVING"),
            ("order", "ORDER BY"),
        ):
            if q.args.get(name):
                roots.append((clause, q.args[name]))
        roots.extend(("JOIN ON", j.args["on"]) for j in q.args.get("joins", ()) if j.args.get("on"))
        roots.extend(("WINDOW", w) for w in q.args.get("windows", ()))
        for clause, root in roots:
            for node in _local(root):
                if windows and _window(node):
                    func = node.this
                    if (
                        scope not in inactive
                        and rules.get("close_rank_frame")
                        and reversed_rank_frame(node)
                    ):
                        yield _issue(
                            scope,
                            "MYSQL_RANK_FRAME",
                            clause,
                            _slot(node, q),
                            "The ROWS frame starts after its end.",
                            "Remove the invalid frame only on the ranking function. Keep its partition and order.",
                        )
                    if isinstance(func, _SCALAR):
                        yield _issue(
                            scope,
                            "MYSQL_SCALAR_OVER",
                            clause,
                            _slot(node, q),
                            f"OVER cannot be attached to scalar {func.key.upper()}.",
                            "Apply OVER to the intended window aggregate inside the scalar expression.",
                        )
                    if isinstance(func, (exp.Count, exp.Sum, exp.Avg)) and isinstance(
                        func.this, exp.Distinct
                    ):
                        yield _issue(
                            scope,
                            "MYSQL_WINDOW_DISTINCT",
                            clause,
                            _slot(node, q),
                            f"MySQL 8 does not support {func.key.upper()}(DISTINCT ...) OVER (...).",
                            "Preserve DISTINCT and the partition boundaries. Do not drop DISTINCT.",
                        )
                    parent = node.parent
                    while parent is not q and not isinstance(parent, (exp.Window, exp.AggFunc)):
                        parent = parent.parent
                    if isinstance(parent, exp.Window) or (
                        isinstance(parent, exp.AggFunc) and not isinstance(parent, exp.AnyValue)
                    ):
                        yield _issue(
                            scope,
                            "MYSQL_WINDOW_NESTED",
                            clause,
                            _slot(node, q),
                            "A window result is used inside an aggregate or another window in this block.",
                            "Compute the inner window in a separate block before consuming its result.",
                        )
                    elif clause not in ("SELECT", "ORDER BY", "QUALIFY"):
                        yield _issue(
                            scope,
                            "MYSQL_WINDOW_LOCATION",
                            clause,
                            _slot(node, q),
                            f"Window functions cannot be evaluated in {clause}.",
                            "Evaluate the window first, then apply the condition in an outer query.",
                        )
                if _aggregate(node):
                    if clause in ("SELECT", "HAVING") and not _misplaced(node):
                        has_group_aggregate = True
                    if aggregates and clause in ("WHERE", "JOIN ON", "GROUP BY"):
                        # Outer references may cause MySQL to assign an aggregate
                        # to another query block. Do not guess that ownership.
                        if scope.parent and scope.external_columns:
                            continue
                        yield _issue(
                            scope,
                            "MYSQL_AGGREGATE_LOCATION",
                            clause,
                            _slot(node, q),
                            f"{node.key.upper()} is a group aggregate in {clause}.",
                            "Apply group filters in HAVING. Keep row filters in WHERE and joins intact.",
                        )
                if (
                    aggregates
                    and isinstance(node, _BASIC + _EXTENDED)
                    and _aggregate(node)
                    and any(
                        c is not node
                        and _aggregate(c)
                        and (isinstance(c, _EXTENDED) or isinstance(node, _EXTENDED))
                        for c in _local(node)
                    )
                ):
                    yield _issue(
                        scope,
                        "MYSQL_NESTED_AGGREGATE",
                        clause,
                        _slot(node, q),
                        f"{node.key.upper()} contains another group aggregate in the same block.",
                        "Compute the inner aggregate at its own grouping level before the outer one.",
                    )
        yield from _alias_issues(scope, sources, aliases, schema, windows, aggregates)
        if having:
            for issue in _having_inputs(scope, sources, schema):
                if scope in inactive:
                    issue.level = ErrorLevel.WARNING
                    issue.context["unused_cte"] = True
                yield issue
        if registry:
            found = list(_strict_group(scope, registry, by_query, has_group_aggregate, schema))
            if not found and has_group_aggregate:
                found = _implicit_group(scope, registry[scope], schema)
            for issue in found:
                if scope in inactive:
                    issue.level = ErrorLevel.WARNING
                    issue.context["unused_cte"] = True
                yield issue
