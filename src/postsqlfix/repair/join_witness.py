"""Proposal-only MySQL ON repairs. No witness is a schema-level declaration."""

from sqlglot import exp
from sqlglot.errors import SqlglotError

from postsqlfix.core.mysql_reference import column_key, reference_parts
from postsqlfix.core.sql_parser import parse_mysql_query
from postsqlfix.diagnostics.error_model import NON_ACTIONABLE_TYPES
from postsqlfix.repair.frame import _at_path, _binding_match, check_frame
from postsqlfix.repair.local_patch import LocalPatch, _substitute
from postsqlfix.repair.scope_owner import interface
from postsqlfix.validation.bindings import block_path, join_chain, scope_sources


def reusable(ready, published, same_task, same_frame, different):
    return ready and published and same_task and same_frame and different


def full_profile(safe, count, different, hits, total):
    return safe and count == 1 and different and 0 < total == hits


def _export(scope, blocks, schema, name):
    """Require a named output that directly projects the missing base field."""
    if isinstance(scope, exp.Table) or scope.outer_columns or scope.can_be_correlated:
        return None
    entries = blocks.get(scope, {})
    if len(entries) != 1 or interface(scope, schema) is None:
        return None
    alias, source = next(iter(entries.items()))
    if not isinstance(source, exp.Table) or name.casefold() not in (
        interface(source, schema) or ()
    ):
        return None
    matches = []
    norm = str.lower if schema.lower_case_table_names else str
    for item in scope.expression.expressions:
        if not isinstance(item, exp.Alias) or not isinstance(item.this, exp.Column):
            continue
        col = item.this
        if (
            not col.db
            and not col.catalog
            and (not col.table or norm(col.table) == alias)
            and col.name.casefold() == name.casefold()
        ):
            matches.append(item.alias)
    return matches[0] if len(matches) == 1 else None


def _history(context, tree, col, names):
    prior = context.previous_repair
    if not isinstance(prior, dict) or not isinstance(prior.get("repair_audit"), dict):
        return None
    same_task = (prior.get("db"), prior.get("question"), prior.get("base")) == (
        context.db_id,
        context.query,
        context.original_sql,
    )
    published = (prior.get("repair_audit") or {}).get("published") is True
    if not (published and same_task):
        return None
    if "postsqlfix_error" not in prior or prior["postsqlfix_error"] not in (
        None,
        "No result returned",
    ):
        return None
    sql = prior.get("postsqlfix")
    if not isinstance(sql, str) or sql == context.original_sql:
        return None
    old = parse_mysql_query(sql)
    path = []
    node = col
    while node is not tree:
        path.append((node.arg_key, node.index))
        node = node.parent
    witness = _at_path(old, reversed(path))
    if (
        not isinstance(witness, exp.Column)
        or witness.table != col.table
        or len(witness.parts) != 2
        or witness.name.casefold() not in names
    ):
        return None
    # Rebuild on the current text. Only identifier quoting can differ elsewhere.
    proposal = _substitute(context.current_sql, [col], col.table, witness.name, "mysql")
    if reusable(
        bool(proposal),
        published,
        same_task,
        bool(proposal) and _binding_match(parse_mysql_query(proposal), old, {}),
        col.name.casefold() != witness.name.casefold(),
    ):
        return witness.name
    return None


def join_witness(context):
    """One remaining bad operand. Require a fixed, valid local opposite endpoint."""
    if context.dialect != "mysql":
        return None
    errors = context.validation_errors
    real = [e for e in errors if e.error_type not in NON_ACTIONABLE_TYPES]
    if len(real) != 1 or real[0].error_type != "COLUMN_NOT_FOUND":
        return None
    ctx = real[0].context
    if any(
        ctx.get(k)
        for k in (
            "diagnostic_only",
            "qualifier_owners",
            "lookup_plans",
            "heuristic_join",
            "fk_paths",
        )
    ):
        return None
    ref, key, i = ctx.get("reference"), ctx.get("binding_key", ()), ctx.get("scope_index")
    if not ref or len(key) != 4 or key[0] != key[1] or type(i) is not int:
        return None
    if not context.previous_repair and (not key[2] or key[2][0] != "derived"):
        return None
    sql, schema = context.current_sql, context.schema
    try:
        tree = parse_mysql_query(sql)
        if any(w.args.get("recursive") for w in tree.find_all(exp.With)):
            return None
        blocks, bad = scope_sources(tree, schema.lower_case_table_names)
        if bad or not 0 <= i < len(blocks):
            return None
        scope = list(blocks)[i]
        if block_path(scope) != ctx.get("scope_path") or key[0] != block_path(scope):
            return None
        norm = str.lower if schema.lower_case_table_names else str
        role, name = reference_parts(ref)
        uses = [
            c
            for c in scope.find_all(exp.Column)
            if c.find_ancestor(exp.Select) is scope.expression
            and norm(c.table) == norm(role)
            and c.name.casefold() == name.casefold()
        ]
        if len(uses) != 1 or column_key(uses[0]) != ref:
            return None
        col = uses[0]
        eq = col.parent
        if not isinstance(eq, exp.EQ) or col.is_star:
            return None
        peer = eq.right if eq.left is col else eq.left
        if not isinstance(peer, exp.Column) or len(peer.parts) != 2 or peer.is_star:
            return None
        term = eq
        while isinstance(term.parent, (exp.And, exp.Paren)):
            term = term.parent
        join = term.parent
        if (
            not isinstance(join, exp.Join)
            or join.args.get("on") is not term
            or join.parent is not scope.expression
        ):
            return None
        left, right = norm(role), norm(peer.table)
        joined = norm(join.this.alias_or_name)
        if left == right or joined not in (left, right):
            return None
        if (right if joined == left else left) not in join_chain(
            scope.expression, schema.lower_case_table_names, join
        ):
            return None
        source, other = blocks[scope][left], blocks[scope][right]
        names = interface(source, schema)
        if (
            not names
            or name.casefold() in names
            or peer.name.casefold() not in (interface(other, schema) or ())
        ):
            return None
        replacement = _export(source, blocks, schema, name)
        action = "export_endpoint"
        if not replacement:
            replacement = _history(context, tree, col, names)
            action = "prior_endpoint"
        if not replacement:
            return None
        proposed = _substitute(sql, [col], role, replacement, "mysql")
        if proposed and not check_frame(
            sql, proposed, "mysql", errors, allow_restructure=False, certified_lift=False
        ):
            return LocalPatch(sql, proposed, action, i, ref, f"{role}.{replacement}")
    except (SqlglotError, ValueError, IndexError, KeyError, RecursionError):
        return None
    return None
