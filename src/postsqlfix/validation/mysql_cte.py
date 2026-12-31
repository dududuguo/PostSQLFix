"""MySQL recursive interfaces and the qualified ScopeCTE.Recursive repair."""

from collections import defaultdict

from sqlglot import exp

from postsqlfix.diagnostics.error_model import ValidationError
from postsqlfix.validation.bindings import block_path


def _members(scope):
    """Left-associated UNION branches with the operator introducing each."""
    right = []
    while isinstance(scope.expression, exp.Union) and len(scope.union_scopes) == 2:
        left, member = scope.union_scopes
        if not isinstance(member.expression, exp.Select):
            return []  # A grouped right operand needs its own set semantics.
        right.append((member, bool(scope.expression.args.get("distinct"))))
        scope = left
    return [(scope, False), *reversed(right)] if isinstance(scope.expression, exp.Select) else []


def bind_single_member_ctes(scopes, fold):
    """Keep an invalid self-reference out of the catalog replacement plans.

    SQLGlot only creates an anchor scope for a UNION. In a recursive WITH,
    an unqualified read of a SELECT producer's own name is still a self-read.
    """
    norm = str.lower if fold else str
    for scope, entries in scopes.items():
        decl = scope.expression.parent
        if (
            scope.is_cte
            and isinstance(scope.expression, exp.Select)
            and isinstance(decl, exp.CTE)
            and isinstance(decl.parent, exp.With)
            and decl.parent.args.get("recursive")
        ):
            for alias, table in entries.items():
                if (
                    isinstance(table, exp.Table)
                    and not table.db
                    and not table.catalog
                    and norm(table.name) == norm(decl.alias)
                ):
                    entries[alias] = scope


def _nullable_self_read(block, entries, anchor, fold):
    """A bare two-source outer join with a recursive read on its nullable side.

    A null-rejecting WHERE may let MySQL simplify this to an inner join.
    Leave such plans, and more complex join trees, to the engine.
    """
    query = block.expression
    joins = query.args.get("joins") or ()
    if len(joins) != 1 or len(entries) != 2 or query.args.get("where") or query.args.get("having"):
        return False
    joining = joins[0]
    clause = query.args.get("from") or query.args.get("from_")
    if joining.side == "LEFT":
        source = joining.this
    elif joining.side == "RIGHT" and clause:
        source = clause.this
    else:
        return False
    if not isinstance(source, exp.Table):
        return False
    name = source.alias_or_name
    return entries.get(name.lower() if fold else name) is anchor


def recursive_issues(scopes, fold=False):
    """Check actual self references, preserving names shadowed in inner WITHs."""
    if not any(s.is_cte for s in scopes):
        return
    from postsqlfix.validation.mysql_blocks import _aggregate, _window

    readers = defaultdict(list)
    for block, entries in scopes.items():
        for src in entries.values():
            if not isinstance(src, exp.Table):
                readers[src].append(block)

    for cte in scopes:
        decl = cte.expression.parent
        if (
            not cte.is_cte
            or not isinstance(decl, exp.CTE)
            or not isinstance(decl.parent, exp.With)
            or not decl.parent.args.get("recursive")
        ):
            continue
        name = decl.alias

        def issue(block, kind, message):
            return ValidationError(
                layer="beta",
                error_type="MYSQL_RECURSIVE_" + kind,
                component="WITH",
                target=name,
                message=f"Recursive CTE {name!r}: {message}.",
                context={"scope_path": block_path(block), "diagnostic_only": True},
            )

        if not isinstance(cte.expression, exp.Union):
            if any(t is cte for t in scopes[cte].values()):
                yield issue(cte, "UNION", "a self-reference requires a UNION with an anchor")
            continue
        branches = _members(cte)
        if not branches:
            continue
        # SQLGlot binds recursive references to the outer UNION's left scope.
        # Looking up the resolved scope avoids treating a shadow as recursion.
        direct = {s: 0 for s, _ in branches}
        nested = set()
        for reader in readers[cte.union_scopes[0]]:
            parent = reader
            while parent is not None and parent not in direct:
                parent = parent.parent
            if parent is reader:
                direct[parent] += 1
            elif parent is not None:
                nested.add(parent)
        recursive = distinct = False
        for index, (block, dedup) in enumerate(branches):
            count = direct[block]
            if block in nested or count > 1:
                yield issue(
                    block,
                    "REFERENCE",
                    "use the recursive table once, directly in the recursive member",
                )
                continue
            if (not count and recursive) or (count and index == 0):
                yield issue(
                    block, "ANCHOR", "place all anchor members before the recursive members"
                )
                continue
            if not count:
                continue
            recursive = True
            if distinct and not dedup:
                yield issue(block, "MODE", "UNION ALL cannot follow a DISTINCT recursive member")
            distinct = distinct or dedup
            query = block.expression
            if query.args.get("distinct"):
                yield issue(
                    block, "DISTINCT", "SELECT DISTINCT is not supported in a recursive member"
                )
            if query.args.get("order"):
                yield issue(block, "ORDER", "ORDER BY is not supported inside a recursive member")
            elif query.args.get("limit"):
                yield issue(
                    block, "LIMIT", "put LIMIT on the UNION, not inside the recursive member"
                )
            if _nullable_self_read(block, scopes[block], cte.union_scopes[0], fold):
                yield issue(
                    block,
                    "OUTER",
                    "the recursive table cannot be the nullable side of an outer join",
                )
            if query.args.get("group") or any(
                (_aggregate(n) or _window(n))
                for n in query.walk(
                    prune=lambda n: n is not query and isinstance(n, (exp.Query, exp.Subquery))
                )
            ):
                yield issue(
                    block,
                    "AGGREGATE",
                    "grouping and window functions are not allowed in recursive members",
                )
        if recursive and cte.expression.args.get("order"):
            yield issue(cte, "ORDER", "MySQL does not support ORDER BY on the recursive UNION")


def header_candidate(sql, errors):
    """Drop an excess suffix in an explicit CTE column list. Do not invent labels."""
    for error in errors:
        if error.error_type != "CTE_COLUMN_ALIAS_MISMATCH":
            continue
        cut = error.context.get("header_cut")
        if cut and 0 < cut[0] < cut[1] <= len(sql):
            return sql[: cut[0]] + sql[cut[1] :]
    return None


def _only(node, *allowed):
    return all(not value or k in allowed for k, value in node.args.items())


def _nat(node):
    return isinstance(node, exp.Literal) and not node.is_string and node.this.isdecimal()


def _source(query):
    clause = query.args.get("from") or query.args.get("from_")
    if clause and isinstance(clause.this, exp.Table) and _only(clause.this, "this", "alias"):
        return clause.this
    return None


def linear_slots(tree, fold_tables):
    """Return the binder and ordered projection references for the supported shape."""
    clause = tree.args.get("with") or tree.args.get("with_")
    if not (
        clause
        and clause.args.get("recursive")
        and len(clause.expressions) == 1
        and isinstance(tree, exp.Select)
        and _only(tree, "expressions", "from", "from_", "with", "with_")
        and len(tree.expressions) == 1
        and isinstance(tree.expressions[0], exp.Star)
    ):
        return None
    cte = clause.expressions[0]
    cols = [x.casefold() for x in cte.alias_column_names]
    union = cte.this
    outer = _source(tree)
    norm = str.lower if fold_tables else str
    if (
        not cols
        or not all(cols)
        or len(set(cols)) != len(cols)
        or not cte.alias
        or not outer
        or norm(outer.name) != norm(cte.alias)
        or not isinstance(union, exp.Union)
        or not _only(union, "this", "expression", "distinct")
    ):
        return None
    anchor, step = union.left, union.right
    if not (
        isinstance(anchor, exp.Select)
        and _only(anchor, "expressions")
        and isinstance(step, exp.Select)
        and _only(step, "expressions", "from", "from_", "where")
        and len(anchor.expressions) == len(step.expressions) == len(cols)
        and all(_nat(n) for n in anchor.expressions)
    ):
        return None
    src = _source(step)
    if (
        not src
        or norm(src.name) != norm(cte.alias)
        or not src.alias_or_name
        or src.alias_column_names
    ):
        return None
    binder = src.alias_or_name
    identifier = src.args["alias"].this if src.alias else src.this
    guard = step.args.get("where")
    if not guard or not isinstance(guard.this, exp.LT) or not _nat(guard.this.right):
        return None
    col = guard.this.left
    if not (
        isinstance(col, exp.Column)
        and len(col.parts) == 2
        and col.name.casefold() in cols
        and (col.table.lower() == binder.lower() if fold_tables else col.table == binder)
    ):
        return None
    refs = []
    for term in step.expressions:
        if not (
            isinstance(term, exp.Add)
            and _nat(term.right)
            and isinstance(term.left, exp.Column)
            and len(term.left.parts) == 2
            and not term.left.is_star
        ):
            return None
        refs.append(term.left)
    return identifier, set(cols), refs


def slot_issues(tree, sql, fold_tables, enabled):
    """None delegates to ordinary binding analysis. An empty list is a clean fragment."""
    shape = linear_slots(tree, fold_tables)
    if not shape:
        return None
    identifier, exports, refs = shape
    binder = identifier.name
    errors = []
    for i, ref in enumerate(refs):
        missing = ref.name.casefold() not in exports
        same = ref.table.lower() == binder.lower() if fold_tables else ref.table == binder
        if same and not missing:
            continue
        info = {
            "recursive_slot": i,
            "diagnostic_only": True,
            "qualifier_allowed": enabled and not missing,
            "fold_aliases": bool(fold_tables),
        }
        if enabled and not missing:
            token = ref.args["table"]
            start, end = token.meta.get("start"), token.meta.get("end")
            if start is not None and end is not None and 0 <= start <= end < len(sql):
                replacement = identifier.sql(dialect="mysql")
                info["qualifier_edit"] = (start, end + 1, replacement)
        errors.append(
            ValidationError(
                layer="gamma",
                error_type="COLUMN_NOT_FOUND" if missing else "TABLE_NOT_IN_FROM",
                component="SELECT",
                target=f"{ref.table}.{ref.name}",
                message=f"Recursive projection {i + 1} cannot resolve {ref.table}.{ref.name}.",
                suggestion=(
                    "Column is absent from the recursive interface."
                    if missing
                    else f"Use {binder} as the qualifier of projection {i + 1}."
                ),
                context=info,
            )
        )
    return errors


def qualifier_candidate(sql, errors):
    for e in errors:
        edit = e.context.get("qualifier_edit")
        if edit:
            start, end, replacement = edit
            return sql[:start] + replacement + sql[end:]
    return None
