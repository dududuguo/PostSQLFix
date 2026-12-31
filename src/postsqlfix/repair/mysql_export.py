"""Keep the name of a broken direct export at its original projection slot."""

from sqlglot import exp
from sqlglot.errors import SqlglotError
from sqlglot.optimizer.scope import traverse_scope

from postsqlfix.analysis.mysql_lookup import RebindPlan, quote, render_plan
from postsqlfix.core.mysql_reference import column_key, reference_parts
from postsqlfix.core.sql_parser import parse_mysql_query
from postsqlfix.diagnostics.error_model import NON_ACTIONABLE_TYPES
from postsqlfix.repair.frame import _binding_match, check_frame
from postsqlfix.validation.bindings import binding_key, block_path, scope_sources


def _consumed(blocks, producer, name, norm):
    """Witness at least one direct reader. Reject ambiguous unqualified reads."""
    used = False
    for block, roles in blocks.items():
        if producer not in roles.values():
            continue
        for col in block.find_all(exp.Column):
            if col.find_ancestor(exp.Select) is not block.expression or col.name.casefold() != name:
                continue
            if col.table:
                reads = roles.get(norm(col.table)) is producer
            elif len(roles) == 1:
                reads = True
            else:
                return False
            if reads and isinstance(col.find_ancestor(exp.Join, exp.Select), exp.Join):
                return False  # Renaming an input cannot certify a consumer JOIN key.
            used |= reads
    return used


def _options(schema, i, ref, field, sources):
    # Recover the column chosen by a rejected draft, never a fresh guess.
    # The shorter name must be a meaningful whole-token suffix. Dropping
    # a prefix is only allowed on the same source role.
    proposed = []
    suffix = field.casefold().split("_")
    generic = {"id", "key", "name", "type", "code", "date", "count", "value", "number"}
    if len(suffix) >= 2 and set(suffix) - generic:
        for table in sources.values():
            if not isinstance(table, exp.Table) or table.db or table.catalog:
                continue
            t = schema.table_key(table.name)
            for name in sorted(schema.columns.get(t, ())):
                word = name.casefold()
                if word.endswith("_" + field.casefold()) or (
                    table.alias_or_name == reference_parts(ref)[0]
                    and field.casefold().endswith("_" + word)
                    and set(word.split("_")) - generic
                ):
                    proposed.append(RebindPlan(i, ref, table.alias_or_name, t, name))
    return list(dict.fromkeys(proposed))[:8]


def _with_label(plain, tree, plan, col):
    """Add AS only at the direct output slot. Preserve the original SQL spelling elsewhere."""
    expected = plan.materialize(tree)
    rendered = parse_mysql_query(plain)
    if not _binding_match(expected, rendered, {}):
        return None
    slot = list(traverse_scope(rendered))[plan.block].expression.expressions[col.index]
    end = slot.this.meta["end"] + 1
    candidate = plain[:end] + " AS " + quote(col.name) + plain[end:]
    base = list(traverse_scope(expected))[plan.block].expression.expressions[col.index]
    base.replace(exp.Alias(this=base.copy(), alias=exp.to_identifier(col.name, quoted=True)))
    if _binding_match(expected, parse_mysql_query(candidate), {}):
        return candidate
    return None


def _restricted(ctx):
    return any(
        ctx.get(k)
        for k in (
            "diagnostic_only",
            "lookup_plans",
            "keep_role",
            "qualifier_owners",
            "heuristic_join",
            "fk_paths",
        )
    )


def _export_slot(blocks, block, ref, schema):
    """Find a missing physical column exported once under its own name and read downstream."""
    q = block.expression
    roles = blocks[block]
    if (
        not isinstance(q, exp.Select)
        or not isinstance(q.parent, (exp.CTE, exp.Subquery))
        or not (block.is_cte or block.is_derived_table)
        or block.outer_columns
        or not roles
    ):
        return None
    refs = [
        c
        for c in block.find_all(exp.Column)
        if c.find_ancestor(exp.Select) is q and column_key(c) == ref
    ]
    direct = [c for c in refs if c.parent is q and c.arg_key == "expressions"]
    if len(direct) != 1 or any(not c.table or c.db or c.catalog or c.is_star for c in refs):
        return None
    (col,) = direct
    norm = str.lower if schema.lower_case_table_names else str
    source = roles.get(norm(col.table))
    if (
        not isinstance(source, exp.Table)
        or source.db
        or source.catalog
        or any(
            name.casefold() == col.name.casefold()
            for name in schema.columns.get(schema.table_key(source.name), ())
        )
    ):
        return None
    labels = [x.output_name.casefold() for x in q.expressions]
    if (
        not all(labels)
        or any(x.is_star for x in q.expressions)
        or len(set(labels)) != len(labels)
        or not _consumed(blocks, block, col.name.casefold(), norm)
    ):
        return None
    return col, refs, source


def export_repairs(sql, tree, errors, schema):
    """Return (binding, old label, exact replacement SQL) for one producer."""
    if not errors or any(
        e.error_type != "COLUMN_NOT_FOUND" or _restricted(e.context) for e in errors
    ):
        return ()
    ctx = errors[0].context
    i, ref, key = (ctx.get(k) for k in ("scope_index", "reference", "binding_key"))
    if (
        not ref
        or not key
        or type(i) is not int
        or any(
            e.context.get("binding_key") != key or e.context.get("reference") != ref for e in errors
        )
    ):
        return ()
    blocks, bad = scope_sources(tree, schema.lower_case_table_names)
    if bad or not 0 <= i < len(blocks):
        return ()
    block = list(blocks)[i]
    slot = _export_slot(blocks, block, ref, schema)
    if not slot or block_path(block) != ctx.get("scope_path"):
        return ()
    col, refs, _ = slot
    if any(
        binding_key(block, c, blocks, schema) != key
        or (c.parent is not block.expression and not isinstance(c.parent, exp.Group))
        for c in refs
    ):
        return ()
    roles = blocks[block]
    norm = str.lower if schema.lower_case_table_names else str
    result = []
    for plan in _options(schema, i, ref, col.name, roles):
        if (
            not isinstance(plan, RebindPlan)
            or plan.block != i
            or plan.extra
            or plan.reference != ref
            or plan.column.casefold() == col.name.casefold()
        ):
            continue
        target = roles.get(norm(plan.alias))
        if (
            not isinstance(target, exp.Table)
            or target.db
            or target.catalog
            or schema.table_key(target.name) != plan.table
            or plan.column not in schema.columns.get(plan.table, ())
        ):
            continue
        plain = render_plan(sql, plan)
        if check_frame(
            sql,
            plain,
            "mysql",
            errors,
            allow_restructure=False,
            certified_lift=False,
            schema=schema,
        ):
            continue
        candidate = _with_label(plain, tree, plan, col)
        if candidate:
            result.append((plan, col.name, candidate))
    return tuple(result)


def selected_export(sql, rejected, offers):
    """The model supplied the binding. The extra edit is the output AS only."""
    try:
        tree = parse_mysql_query(sql)
        draft = parse_mysql_query(rejected)
        matches = [
            p for p in offers if p.export and _binding_match(p.lookup.materialize(tree), draft, {})
        ]
        return matches[0] if len(matches) == 1 else None
    except (SqlglotError, ValueError, TypeError, IndexError, KeyError, RecursionError):
        return None


def _selected_slot(tree, plan, errors, schema):
    """Recover the original, uniquely named output for a single same-role menu edit."""
    if (
        type(plan) is not RebindPlan
        or plan.extra
        or type(plan.block) is not int
        or any(w.args.get("recursive") for w in tree.find_all(exp.With))
    ):
        return None
    active = [e for e in errors if e.error_type not in NON_ACTIONABLE_TYPES]
    if not active or any(e.error_type != "COLUMN_NOT_FOUND" for e in active):
        return None
    blocks, bad = scope_sources(tree, schema.lower_case_table_names)
    if bad or not 0 <= plan.block < len(blocks):
        return None
    block = list(blocks)[plan.block]
    slot = _export_slot(blocks, block, plan.reference, schema)
    if not slot:
        return None
    col, refs, source = slot
    norm = str.lower if schema.lower_case_table_names else str
    if (
        norm(col.table) != norm(plan.alias)
        or schema.table_key(source.name) != plan.table
        or plan.column not in schema.columns.get(plan.table, ())
        or any(isinstance(c.find_ancestor(exp.Join, exp.Select), exp.Join) for c in refs)
    ):
        return None
    # A plain edit elsewhere can still make progress. Do not preempt it.
    path = block_path(block)
    if any(
        e.context.get("scope_index") != plan.block or e.context.get("scope_path") != path
        for e in active
    ):
        return None
    others = {e.context.get("reference") for e in active} - {plan.reference}
    if any(not _export_slot(blocks, block, ref, schema) for ref in others):
        return None
    key = binding_key(block, col, blocks, schema)
    matching = [e.context for e in active if e.context.get("binding_key") == key]
    if not matching or any(
        ctx.get("reference") != plan.reference or "recursive_slot" in ctx or _restricted(ctx)
        for ctx in matching
    ):
        return None
    return col


def retry_export(sql, rejected, plan, errors, schema):
    """Only reuse the exact selected edit. Never choose a column from a free draft."""
    try:
        tree = parse_mysql_query(sql)
        col = _selected_slot(tree, plan, errors, schema)
        if col is None or render_plan(sql, plan) != rejected:
            return None
        return _with_label(rejected, tree, plan, col)
    except (
        SqlglotError,
        ValueError,
        TypeError,
        IndexError,
        KeyError,
        AttributeError,
        RecursionError,
    ):
        return None


def binding_view(sql, candidate, plan, errors, schema):
    """Independently erase exactly one AS and compare the entire body to the selected rebind."""
    try:
        tree = parse_mysql_query(sql)
        col = _selected_slot(tree, plan, errors, schema)
        if col is None:
            return None
        result = parse_mysql_query(candidate)
        producer = list(traverse_scope(result))[plan.block].expression
        slot = producer.expressions[col.index]
        if (
            not isinstance(slot, exp.Alias)
            or not isinstance(slot.this, exp.Column)
            or slot.alias != col.name
            or [e.output_name for e in producer.expressions]
            != [e.output_name for e in col.parent.expressions]
        ):
            return None
        end = slot.this.this.meta["end"] + 1
        plain = render_plan(sql, plan)
        if candidate != plain[:end] + " AS " + quote(col.name) + plain[end:]:
            return None
        slot.replace(slot.this.copy())
        return plain if _binding_match(plan.materialize(tree), result, {}) else None
    except (
        SqlglotError,
        ValueError,
        TypeError,
        IndexError,
        KeyError,
        AttributeError,
        RecursionError,
    ):
        return None


def derived_binding(error):
    key = error.context.get("binding_key")
    return (
        isinstance(key, tuple)
        and len(key) == 4
        and isinstance(key[2], tuple)
        and key[2][:1] == ("derived",)
    )


def expose_source(tree, sql, errors, schema):
    """Expose a unique hidden field of a private projection without moving any reader."""
    from postsqlfix.repair.mysql_projection_path import connected_read
    from postsqlfix.validation.bindings import visible_entries

    if (
        not errors
        or any(
            e.error_type != "COLUMN_NOT_FOUND"
            or e.context.get("diagnostic_only")
            or e.context.get("lookup_plans")
            for e in errors
        )
        or tree.find(exp.SetOperation)
        or any(j.method or j.args.get("using") for j in tree.find_all(exp.Join))
    ):
        return None
    fold = schema.lower_case_table_names
    norm = str.lower if fold else str
    blocks, bad = scope_sources(tree, fold)
    if bad:
        return None
    producer = name = None
    witnessed = set()
    for e in errors:
        ctx = e.context
        idx = ctx.get("scope_index")
        if type(idx) is not int or not 0 <= idx < len(blocks) or not ctx.get("reference"):
            return None
        parts = reference_parts(ctx["reference"])
        if len(parts) != 2:
            return None
        block = list(blocks)[idx]
        alias, field = parts
        src = blocks[block].get(norm(alias))
        if (
            src is None
            or isinstance(src, exp.Table)
            or not (src.is_cte or src.is_derived_table)
            or src.outer_columns
            or src.expression.parent is None
            or block_path(block) != ctx.get("scope_path")
            or (
                producer is not None
                and (producer is not src or name.casefold() != field.casefold())
            )
        ):
            return None
        producer, name = src, field
        witnessed.add((block, ctx["reference"], ctx.get("binding_key")))
    q = producer.expression
    if (
        not isinstance(q, exp.Select)
        or not isinstance(q.parent, (exp.CTE, exp.Subquery))
        or any(
            v
            for k, v in q.args.items()
            if k
            not in {"from", "from_", "expressions", "joins", "where", "order", "limit", "offset"}
        )
        or any(x is not q for x in q.find_all(exp.Query))
        or any(
            not isinstance(x, (exp.Column, exp.Alias)) or not x.output_name or x.is_star
            for x in q.expressions
        )
        or any(a.find_ancestor(exp.Window) is None for a in q.find_all(exp.AggFunc))
    ):
        return None
    labels = {x.output_name.casefold() for x in q.expressions}
    if len(labels) != len(q.expressions) or name.casefold() in labels:
        return None
    # Never change wildcard expansion or capture another read, including a
    # correlated read from a child of a consumer. Check the actual resolver.
    reads = set()
    for b in blocks:
        if producer in blocks[b].values() and (
            not isinstance(b.expression, exp.Select) or any(i.is_star for i in b.expression.selects)
        ):
            return None
        for c in b.find_all(exp.Column):
            if (
                c.find_ancestor(exp.Select) is not b.expression
                or c.name.casefold() != name.casefold()
            ):
                continue
            if b is producer and not c.table:
                return None
            for _, entries in visible_entries(b, c, blocks, fold):
                if not c.table:
                    if producer in entries.values():
                        return None
                elif norm(c.table) in entries:
                    if entries[norm(c.table)] is producer:
                        if not connected_read(c, b, blocks, schema):
                            return None
                        reads.add((b, column_key(c), binding_key(b, c, blocks, schema)))
                    break
    if not reads or reads != witnessed:
        return None
    owners = []
    for source in blocks[producer].values():
        if (
            not isinstance(source, exp.Table)
            or source.db
            or source.catalog
            or schema.table_key(source.name) not in schema.columns
        ):
            return None
        for field in schema.columns[schema.table_key(source.name)]:
            if field.casefold() == name.casefold():
                owners.append((source.alias_or_name, field))
    if len(owners) != 1:
        return None
    alias, field = owners[0]
    last = q.expressions[-1]
    end = last.args["alias"] if isinstance(last, exp.Alias) else last.this
    index = end.meta["end"] + 1
    addition = exp.alias_(exp.column(field, table=alias, quoted=True), name, quoted=True)
    output = sql[:index] + ", " + addition.sql(dialect="mysql") + sql[index:]
    expected = tree.copy()
    list(traverse_scope(expected))[list(blocks).index(producer)].expression.append(
        "expressions", addition
    )
    return output if _binding_match(expected, parse_mysql_query(output), {}) else None
