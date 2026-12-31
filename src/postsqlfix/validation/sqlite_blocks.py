"""SQLite diagnostics over resolved SELECT blocks, before CTE export renaming."""

from sqlglot import exp

from postsqlfix.core.cqs import sqlite_name
from postsqlfix.diagnostics.error_model import ValidationError


def issue(code, site, message):
    return ValidationError(
        "beta", code, "SELECT", message, target=site, context={"diagnostic_only": True}
    )


def _ordinal(expr):
    expr = expr.unnest()
    sign = 1
    if isinstance(expr, exp.Neg):
        sign = -1
        expr = expr.this.unnest()
    if isinstance(expr, exp.Literal) and expr.is_int and len(expr.name) < 11:
        return sign * int(expr.name)


def _expected(query):
    parent = query.parent
    if not isinstance(parent, exp.Subquery):
        return None
    owner = parent.parent
    if isinstance(owner, exp.In) and parent.arg_key == "query":
        return len(owner.this.expressions) if isinstance(owner.this, exp.Tuple) else 1
    if isinstance(owner, (exp.EQ, exp.NEQ, exp.LT, exp.GT, exp.LTE, exp.GTE)):
        other = owner.expression if owner.this is parent else owner.this
        if isinstance(other, exp.Tuple):
            return len(other.expressions)
        if isinstance(other, exp.Subquery):
            return None
        return 1
    if isinstance(
        owner, (exp.Select, exp.Alias, exp.Func, exp.Add, exp.Sub, exp.Mul, exp.Div)
    ) and not isinstance(owner, exp.Exists):
        return 1


def _recursive(block, scopes, policy, schema):
    from .sqlite_functions import grouping_roles

    query = block.expression
    cte = query.find_ancestor(exp.CTE)
    if not cte or not isinstance(cte.this, exp.Union) or not policy:
        return
    # SQLGlot resolves the self-reference to the anchor, or a UNION prefix.
    refs = []
    for src in scopes[block].values():
        if isinstance(src, exp.Table):
            continue
        anchor = src.expression
        if isinstance(anchor.parent, exp.Union) and anchor.find_ancestor(exp.CTE) is cte:
            refs.append(src)
    if not refs:
        return
    roles = dict(grouping_roles(query, schema))
    if len(refs) != policy["direct_sources"] or not isinstance(query.parent, exp.Union):
        yield issue(
            "RECURSIVE_SOURCE",
            cte.alias,
            "A recursive member must read its CTE exactly once, directly.",
        )
    for node in query.walk(prune=lambda n: n is not query and isinstance(n, exp.Query)):
        if (
            isinstance(node, exp.Window)
            and node.arg_key != "windows"
            and not policy["allow_windows"]
        ):
            yield issue(
                "RECURSIVE_WINDOW", cte.alias, "Window calls are not allowed in a recursive member."
            )
            break
        if roles.get(id(node), isinstance(node, exp.AggFunc)) and not policy["allow_aggregates"]:
            yield issue(
                "RECURSIVE_AGGREGATE",
                cte.alias,
                "Aggregates are not allowed in a recursive member.",
            )
            break


def _frame_error(spec, order, policy):
    def rank(bound):
        side = (spec.args.get(bound + "_side") or "").upper()
        if side == "PRECEDING":
            return 0 if spec.args.get(bound) == "UNBOUNDED" else 1
        if side == "FOLLOWING":
            return 4 if spec.args.get(bound) == "UNBOUNDED" else 3
        return 2

    start, end = rank("start"), rank("end")
    if start > end or start == 4 or end == 0:
        return "Invalid window frame boundary order."
    unit = spec.args["kind"].upper()
    if (
        unit in policy.get("single_key_offset_frames", ())
        and {start, end}.intersection({1, 3})
        and (not order or len(order.expressions) != 1)
    ):
        return f"{unit} offsets require exactly one ordering expression."


def _windows(query, policy):
    definitions = {sqlite_name(w.this.name): w for w in query.args.get("windows") or ()}
    for window in query.walk(prune=lambda n: n is not query and isinstance(n, exp.Query)):
        if not isinstance(window, exp.Window) or window.arg_key == "windows":
            continue
        current = window
        visited = set()
        order = None
        spec = None
        while current is not None:
            key = sqlite_name(current.alias)
            order = order or current.args.get("order")
            spec = spec or current.args.get("spec")
            if not key:
                break
            parent = definitions.get(key)
            if parent is None or key in visited:
                yield issue("WINDOW_REFERENCE", key, "Window name does not resolve in this SELECT.")
                break
            visited.add(key)
            if current.meta.get("window_copy") and (
                parent.args.get("spec")
                or current.args.get("partition_by")
                or (order and parent.args.get("order"))
            ):
                yield issue(
                    "WINDOW_OVERRIDE", key, "A derived window cannot override this definition."
                )
                break
            current = parent
        else:
            continue
        if spec and (message := _frame_error(spec, order, policy)):
            yield issue("WINDOW_FRAME", window.sql(dialect="sqlite"), message)


def alias_visible(block, col, policy):
    site = col
    while site.parent is not None and site.parent is not block.expression:
        site = site.parent
    limit = policy.get("alias_phase_limit", {}).get(site.arg_key)
    if limit is None:
        return False
    if col.find_ancestor(exp.Select) is block.expression:
        # A local alias that is evaluated too late already has a phase
        # diagnostic. It is not a missing input column.
        return True
    phases = block.expression.meta.get("alias_phases", {})
    return phases.get(sqlite_name(col.name), 0) <= limit


def alias_checks(block, scopes, schema, policy):
    from .sqlite_functions import grouping_roles

    query = block.expression
    if not any(item.alias for item in query.expressions):
        return
    # Unknown derived inputs may shadow the alias. Avoid inferring a conflict.
    inputs = set()
    for source in scopes[block].values():
        if not isinstance(source, exp.Table) or not schema.has_table(source.name):
            return
        inputs.update(map(sqlite_name, schema.columns[schema.table_key(source.name)]))
        if schema.table_key(source.name) in schema.dialect_metadata.get("rowid_tables", ()):
            inputs.update(policy.get("rowid_names", ()))
    phases = {}
    grouped = {key for key, is_group in grouping_roles(query, schema) if is_group}
    for item in query.expressions:
        name = sqlite_name(item.alias)
        if not name or name in inputs:
            continue
        nodes = item.walk(prune=lambda n: isinstance(n, exp.Query))
        phase = max(
            (2 if isinstance(n, exp.Window) else 1 if id(n) in grouped else 0 for n in nodes),
            default=0,
        )
        phases.setdefault(name, phase)
    query.meta["alias_phases"] = phases
    for site, limit in policy.get("alias_phase_limit", {}).items():
        clause = query.args.get(site)
        if clause and limit < 2:
            for part in clause if isinstance(clause, list) else [clause]:
                for col in part.walk(prune=lambda n: isinstance(n, exp.Query)):
                    if (
                        isinstance(col, exp.Column)
                        and not col.table
                        and phases.get(sqlite_name(col.name), 0) > limit
                    ):
                        yield issue(
                            "ALIAS_PHASE",
                            col.name,
                            f"The aliased value is unavailable in {site.upper()}.",
                        )


def block_checks(block, cols, widths, scopes, policy, schema):
    query = block.expression
    if isinstance(query, exp.Select):
        yield from _recursive(block, scopes, policy.get("recursive_member"), schema)
        yield from _windows(query, policy)
    if cols is None:
        return
    if (
        block.is_cte
        and block.outer_columns
        and len(cols) != len(block.outer_columns)
        and any(e.is_star for e in query.selects)
    ):
        yield issue(
            "CTE_COLUMN_ALIAS_MISMATCH",
            query.parent.alias,
            "CTE header and expanded projection widths differ.",
        )
    expected = _expected(query)
    if expected is not None and len(cols) != expected:
        yield issue(
            "SUBQUERY_ARITY_MISMATCH",
            query.key,
            f"Subquery returns {len(cols)} columns, expected {expected}.",
        )
    for key in policy.get("ordinal_clauses", ()):
        clause = query.args.get(key)
        if not clause:
            continue
        for item in clause.expressions:
            term = item.this if isinstance(item, exp.Ordered) else item
            i = _ordinal(term)
            if i is not None and not 1 <= i <= len(cols):
                yield issue(
                    "RESULT_POSITION",
                    key,
                    f"{key.upper()} BY position {i} is outside 1..{len(cols)}.",
                )
            if (
                isinstance(query, exp.SetOperation)
                and isinstance(term, exp.Column)
                and not term.table
            ):
                pending = [block]
                names = set()
                known = True
                while pending:
                    side = pending.pop()
                    if side.union_scopes:
                        pending.extend(side.union_scopes)
                    elif widths.get(side) is None:
                        known = False
                    else:
                        names.update(map(sqlite_name, widths[side]))
                        names.update(
                            sqlite_name(e.unalias().name)
                            for e in side.expression.selects
                            if isinstance(e.unalias(), exp.Column)
                        )
                if known and sqlite_name(term.name) not in names:
                    yield issue(
                        "COMPOUND_ORDER",
                        term.name,
                        "ORDER BY must refer to a result of the compound query.",
                    )
