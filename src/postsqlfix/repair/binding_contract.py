"""Additional MySQL binding checks corresponding to Bridge.strict.

The caller has already verified the fixed AST shape and edit permissions.
Roles are local aliases, including distinct aliases of a self join.
"""

from sqlglot import exp
from sqlglot.optimizer.scope import traverse_scope

from postsqlfix.validation.bindings import block_path, join_chain, scope_sources


def _edge_error(old, new, visible, introduced, norm, authorize=None):
    if not isinstance(old, exp.EQ) or not isinstance(new, exp.EQ):
        return None
    a, b, c, d = (x.unnest() for x in (old.left, old.right, new.left, new.right))
    if not all(isinstance(x, exp.Column) and len(x.parts) == 2 for x in (a, b)):
        return None
    if not all(isinstance(x, exp.Column) and len(x.parts) == 2 for x in (c, d)):
        return "keep both JOIN operands qualified"
    if all((x.table, x.name) == (y.table, y.name) for x, y in ((a, c), (b, d))):
        return None
    lhs, rhs = norm(c.table), norm(d.table)
    if lhs == rhs:
        return "JOIN operands must refer to distinct roles"
    if lhs not in visible or rhs not in visible:
        return "JOIN operand not visible at this JOIN"
    if introduced not in (lhs, rhs):
        return "JOIN edit disconnected the introduced role"
    for x, y in ((a, c), (b, d)):
        if norm(x.table) in visible and norm(x.table) != norm(y.table):
            if authorize is not None and authorize():
                return None
            return f"keep visible JOIN role {x.table} on its original side"
    return None


def _atoms(condition):
    """Predicates of an ON condition below its AND, OR, NOT and parentheses."""
    pending = [condition]
    while pending:
        node = pending.pop()
        if isinstance(node, (exp.Connector, exp.Not, exp.Paren)):
            pending.extend(node.iter_expressions(reverse=True))
        else:
            yield node


def _link_error(old, new, visible, introduced, norm, authorize=None):
    """Any other predicate must keep relating the introduced role.

    old and new are the column references of one predicate, position by position.
    A condition
    on a single role is a filter and carries no obligation.
    """
    pairs = [(a, b) for a, b in zip(old, new) if a.table]
    roles = {norm(a.table) for a, _ in pairs}
    if len(roles) < 2 or all((a.table, a.name) == (b.table, b.name) for a, b in pairs):
        return None
    if not all(b.table for _, b in pairs):
        return "keep the JOIN predicate qualified"
    kept = {norm(b.table) for _, b in pairs}
    if not kept <= visible:
        return "JOIN predicate uses a role not visible at this JOIN"
    if len(kept) < 2 or introduced not in kept and (introduced in roles or not roles <= visible):
        return "JOIN edit disconnected the introduced role"
    for a, b in pairs:
        if norm(a.table) in visible and norm(a.table) != norm(b.table):
            if authorize is not None and authorize():
                return None
            return f"keep visible JOIN role {a.table} on its original side"
    return None


def _with_owner(col, visible, sources, schema):
    """Project a uniquely bound local column into a role, without editing the AST."""
    if col.table or col.is_star or schema is None:
        return col
    owner = None
    for role in visible:
        table = sources.get(role)
        if not isinstance(table, exp.Table) or table.db or table.catalog:
            return col
        columns = schema.columns.get(schema.table_key(table.name))
        if not columns:
            return col
        if any(name.casefold() == col.name.casefold() for name in columns):
            if owner is not None:
                return col
            owner = role
    return exp.column(col.name, table=owner) if owner else col


def _mandatory_link(condition, visible, introduced, norm, sources, schema):
    """Only a direct comparison under AND can independently witness a link."""
    pending = [condition]
    while pending:
        node = pending.pop().unnest()
        if isinstance(node, exp.And):
            pending.extend((node.left, node.right))
        elif isinstance(node, (exp.EQ, exp.NullSafeEQ, exp.LT, exp.GT, exp.LTE, exp.GTE, exp.NEQ)):
            sides = (node.left.unnest(), node.right.unnest())
            if all(isinstance(c, exp.Column) for c in sides):
                roles = {norm(_with_owner(c, visible, sources, schema).table) for c in sides}
                if len(roles) == 2 and introduced in roles and roles <= visible:
                    return True
    return False


def _condition_error(
    old, new, left, right, visible, introduced, norm, authorize=None, *, schema=None, sources=None
):
    """Check one ON condition. left and right are the blocks that own it."""

    def local(tree, kind, block):
        return [e for e in tree.find_all(kind) if e.find_ancestor(exp.Select) is block]

    before, after = local(old, exp.EQ, left), local(new, exp.EQ, right)
    if len(before) != len(after):
        return "unmatched JOIN equality"
    for x, y in zip(before, after):
        reason = _edge_error(x, y, visible, introduced, norm, authorize)
        if reason:
            return reason
        if getattr(schema, "endpoint_roles", ()):
            from postsqlfix.analysis.mysql_endpoints import conflict

            if conflict(x, y, sources, schema):
                return "JOIN identifier cannot be rebound to an incompatible field"
    before, after = list(_atoms(old)), list(_atoms(new))
    if len(before) != len(after):
        return "unmatched JOIN predicate"
    needs_witness = False
    for x, y in zip(before, after):
        if isinstance(x, exp.EQ) and all(
            isinstance(s.unnest(), exp.Column) and len(s.unnest().parts) == 2
            for s in (x.left, x.right)
        ):
            continue  # Covered above.
        xs, ys = local(x, exp.Column, left), local(y, exp.Column, right)
        if len(xs) != len(ys):
            return "unmatched JOIN reference"
        if sources and schema is not None:
            changed_unknown = False
            for i, col in enumerate(xs):
                if not col.table:
                    xs[i] = _with_owner(col, visible, sources, schema)
                    if not xs[i].table and (ys[i].table or col.name != ys[i].name):
                        changed_unknown = True
                    ys[i] = _with_owner(ys[i], visible, sources, schema)
            # BareJoinGuard.allow: never invent a prior owner for a missing name.
            if changed_unknown and len(xs) >= 2:
                roles = {norm(c.table) for c in ys if c.table} & visible
                if introduced not in roles or len(roles) < 2:
                    needs_witness = True
        reason = _link_error(xs, ys, visible, introduced, norm, authorize)
        if reason:
            return reason
    if needs_witness and not _mandatory_link(new, visible, introduced, norm, sources, schema):
        return "bare JOIN edit needs a link to the introduced role"
    return None


def nested_join_violation(before, after, errors, schema):
    """Check fixed-shape ON edits in their own SELECT, not in a flattened FROM.

    A correlated name or a sibling CTE does not add a local redirect grant.
    The snapshot provider supports single physical blocks only.
    """
    fold = (
        schema.lower_case_table_names
        if schema is not None
        else any(e.context.get("fold_aliases") for e in errors)
    )
    norm = str.lower if fold else str
    outputs = {block_path(s): s.expression for s in traverse_scope(after)}
    if schema is not None:
        catalogs, error = scope_sources(before, fold)
        if error:
            return "duplicate role in JOIN block"
        blocks = catalogs
    else:
        catalogs, blocks = {}, traverse_scope(before)
    for block in blocks:
        old = block.expression
        if not isinstance(old, exp.Select) or not old.args.get("joins"):
            continue
        new = outputs.get(block_path(block))
        if not isinstance(new, exp.Select) or len(old.args["joins"]) != len(
            new.args.get("joins") or ()
        ):
            return "unmatched JOIN block"
        for a, b in zip(old.args["joins"], new.args["joins"]):
            u, v = a.args.get("on"), b.args.get("on")
            if u is None or v is None:
                if u is not v:
                    return "unmatched JOIN condition"
                continue
            visible = join_chain(old, fold, a)
            introduced = norm(a.this.alias_or_name)
            reason = _condition_error(
                u,
                v,
                old,
                new,
                visible,
                introduced,
                norm,
                schema=schema,
                sources=catalogs.get(block),
            )
            if reason:
                return reason
    return None


def binding_violation(before, after, errors, schema, authorize=None):
    """Return a rejection reason, or None if this extra contract has no veto.

    JOIN roles are checked per block. The additional base-column check
    requires a single physical block.
    """
    if not isinstance(before, exp.Select) or not isinstance(after, exp.Select):
        return nested_join_violation(before, after, errors, schema)
    if any(node is not before for node in before.find_all(exp.Query)):
        return nested_join_violation(before, after, errors, schema)
    first = before.args.get("from") or before.args.get("from_")
    if not first:
        return None
    joins = before.args.get("joins") or []
    tables = [first.this] + [j.this for j in joins]
    if any(not isinstance(t, exp.Table) or t.db or t.catalog for t in tables):
        return nested_join_violation(before, after, errors, schema)
    fold = (
        schema.lower_case_table_names
        if schema is not None
        else any(e.context.get("fold_aliases") for e in errors)
    )
    norm = str.lower if fold else str
    sources = {norm(t.alias_or_name): t.name for t in tables}
    local_tables = {norm(t.alias_or_name): t for t in tables}
    if len(sources) != len(tables):
        return "duplicate role in binding frame"
    for old, new in zip(joins, after.args.get("joins") or [], strict=True):
        a, b = old.args.get("on"), new.args.get("on")
        if a is None or b is None:
            continue
        visible = join_chain(before, fold, old)
        introduced = norm(old.this.alias_or_name)
        reason = _condition_error(
            a,
            b,
            before,
            after,
            visible,
            introduced,
            norm,
            authorize,
            schema=schema,
            sources=local_tables,
        )
        if reason:
            return reason
    # Proposal builders can request only the structural precheck. The
    # orchestrator supplies the live catalog before any commit.
    if schema is None:
        return None
    columns = {a: schema.columns.get(schema.table_key(t)) for a, t in sources.items()}
    if any(names is None for names in columns.values()):
        return "unknown source in binding frame"

    def bound(c):
        return any(n.casefold() == c.name.casefold() for n in columns.get(norm(c.table), ()))

    for old, new in zip(before.find_all(exp.Column), after.find_all(exp.Column), strict=True):
        if not old.table or old.db or old.catalog or old.is_star:
            continue
        if (old.table, old.name) == (new.table, new.name):
            continue
        if bound(old):
            return f"binding edit changed an already bound reference {old.table}.{old.name}"
        if not bound(new):
            return f"binding edit did not resolve {old.table}.{old.name}"
    return None
