"""Bounded MySQL FK choices after an unsuccessful free-form proposal.

The model selects a listed edit. Only the original SQL and its catalog
diagnostics supply source spans. The ordinary monitor reanalyzes the result.
"""

from dataclasses import dataclass, field

from sqlglot import Dialect, exp
from sqlglot.errors import SqlglotError

from postsqlfix.analysis.mysql_lookup import _join_position, quote
from postsqlfix.core.mysql_reference import column_key
from postsqlfix.core.sql_parser import parse_mysql_query
from postsqlfix.repair.fk_frame import _on_endpoint, path_anchor
from postsqlfix.repair.property_derivation import domains
from postsqlfix.validation.bindings import block_path, join_chain, scope_sources


@dataclass(frozen=True)
class FKChoice:
    block: int
    reference: str
    column: str
    table: str
    description: str
    sql: str
    edits: tuple = field(default=(), compare=False, repr=False)
    mode: str = ""


def apply_spans(sql, edits):
    """Every offset belongs to the same committed text, including across blocks."""
    updated, limit = sql, len(sql)
    for start, end, text in sorted(edits, reverse=True):
        if not 0 <= start <= end <= limit:
            return None
        updated = updated[:start] + text + updated[end:]
        limit = start
    return updated


def _before_on(sql, join):
    """Find the JOIN token of this specific right operand, never a text match."""
    loc = join.this.this.meta["start"]
    tokens = [t for t in Dialect.get_or_raise("mysql").tokenize(sql) if t.start < loc]
    if not tokens or tokens[-1].token_type.name != "JOIN":
        return None
    if len(tokens) > 1 and tokens[-2].token_type.name == "INNER":
        return tokens[-2].start
    return tokens[-1].start


def _edit(sql, block, sources, schema, path, sites, ctx):
    folded = schema.lower_case_table_names
    norm = str.lower if folded else str
    anchor = path[0][0][0]
    owners = {
        s.alias_or_name: s
        for s in sources.values()
        if isinstance(s, exp.Table) and schema.table_key(s.name) == anchor
    }
    alias = path_anchor(list(owners), ctx["reference"], folded)
    if not alias or owners[alias].db or owners[alias].catalog:
        return None
    query = block.expression
    visible = join_chain(query, folded)
    target = path[-1][1][0]
    edits, used, dependent = [], set(), None
    for col in block.find_all(exp.Column):
        if col.find_ancestor(exp.Select) is not query:
            continue
        ref = column_key(col)
        if ref not in sites:
            continue
        if col.db or col.catalog or col.is_star or col.name.casefold() != sites[ref].casefold():
            return None
        join = col.find_ancestor(exp.Join, exp.Select)
        if isinstance(join, exp.Join):
            if (dependent is not None and join is not dependent) or not _on_endpoint(
                col, join, query, folded
            ):
                return None
            dependent = join
        if ctx.get("fk_named"):
            if not col.table or norm(col.table) != norm(target):
                return None
        elif col.table:
            token = col.args["table"].meta
            edits.append((token["start"], token["end"] + 1, quote(target)))
        else:
            start = col.this.meta["start"]
            edits.append((start, start, quote(target) + "."))
        used.add(ref)
    if used != sites.keys():
        return None
    if dependent is None:
        pos = _join_position(sql, owners[alias])
    else:
        pos = _before_on(sql, dependent)
        if pos is None:
            return None
        chain = query.args.get("joins") or []
        first = query.args.get("from") or query.args.get("from_")
        visible = (
            join_chain(query, folded, chain[dependent.index - 1])
            if dependent.index
            else {norm(first.this.alias_or_name)}
            if first
            else set()
        )
    if norm(alias) not in visible:
        return None
    fragments = []
    occupied = {norm(a) for a in block.sources}
    for left, right in path:
        table, key = right
        if norm(table) in occupied or not (
            schema.supports_fk((left, right)) or schema.supports_fk((right, left))
        ):
            return None
        fragments.append(
            f"INNER JOIN {quote(table)} ON {quote(alias)}.{quote(left[1])}"
            f" = {quote(table)}.{quote(key)}"
        )
        occupied.add(norm(table))
        alias = table
    bridge = " ".join(fragments)
    edits.append((pos, pos, " " + bridge + " "))
    updated = apply_spans(sql, edits)
    if updated is None:
        return None
    names = ", ".join(f"{k} -> {target}.{v}" for k, v in sites.items())
    return FKChoice(
        ctx["scope_index"],
        ctx["reference"],
        ctx["fk_target"][1],
        target,
        f"Block {ctx['scope_index'] + 1}: {bridge}. {names}",
        updated,
        tuple(edits),
    )


def fk_choices(sql, errors, schema, keep=None):
    """One path per choice. A role's repeated requests share a destination."""
    return _choices(sql, errors, schema, keep, None)


def review_choices(sql, errors, schema, on_site, clean):
    """A display-only second pass when a prefix ON edit has no ordinary menu."""
    ordinary = fk_choices(sql, errors, schema)
    if ordinary or not on_site:
        return ordinary
    return _choices(sql, errors, schema, None, clean)


def provider_groups(grants, blocks):
    """Each unresolved read needs a route exposing its original field.

    Intersect witnesses across repeated uses of a binding before grouping
    different bindings by route. Keep blocked keys in the joint requirements.
    """
    raw, required, facts = {}, {}, []
    for ctx in grants:
        idx, key = ctx.get("scope_index"), ctx.get("binding_key")
        if (
            type(idx) is not int
            or not 0 <= idx < len(blocks)
            or not isinstance(key, tuple)
            or len(key) != 4
            or ctx.get("scope_path") != block_path(blocks[idx])
        ):
            return {}, {}, False
        required.setdefault(idx, set()).add(key)
        field = ctx["fk_target"][1].casefold()
        offered = []
        for route in (*ctx["fk_paths"], *ctx.get("fk_direct", ())):
            if route:
                raw.setdefault((idx, key[:3], route), []).append(ctx)
                offered.append((route, field))
        facts.append(((idx, key), offered))

    # An FK can supply a missing source. It cannot spell-correct a column.
    def same_field(slot, provider):
        _, binding = slot
        _, field = provider
        return binding[3] == field

    available = domains(lambda _: None, facts, same_field)
    permitted = {slot: {path for path, _ in options} for slot, options in available.items()}
    groups, split = {}, False
    for (idx, role, path), uses in raw.items():
        # Preserve the retry trigger even if a sibling field has no provider.
        split |= any(g["binding_key"] != uses[0]["binding_key"] for g in uses)
        subset = [g for g in uses if path in permitted[idx, g["binding_key"]]]
        if subset:
            groups[idx, role, path] = subset
    return groups, required, split


def _choices(sql, errors, schema, keep, preview_clean):
    from postsqlfix.repair.frame import check_frame

    if not schema.foreign_keys or any(
        e.error_type in {"TABLE_NOT_FOUND", "SET_ARITY_MISMATCH", "CTE_COLUMN_ALIAS_MISMATCH"}
        or "recursive_slot" in e.context
        for e in errors
    ):
        return []
    grants = [
        e.context
        for e in errors
        if e.error_type == "COLUMN_NOT_FOUND_NEEDS_JOIN"
        and e.context.get("fk_paths")
        and not e.context.get("diagnostic_only")
    ]
    if not grants:
        return []
    try:
        scopes, duplicate = scope_sources(parse_mysql_query(sql), schema.lower_case_table_names)
    except (SqlglotError, ValueError, RecursionError):
        return []
    if duplicate:
        return []
    blocks = list(scopes)
    candidates, _, _ = provider_groups(grants, blocks)

    def rank(item):
        (index, _, path), uses = item
        table, name = path[-1][1]
        unique = schema.primary_keys.get(table) == {name} or {
            name.casefold()
        } in schema.grouping_keys.get(table, ())
        return index, len(path), not unique, path, uses[0]["reference"]

    plans = []
    for (index, _, path), uses in sorted(candidates.items(), key=rank)[:32]:
        block = blocks[index]
        sites = {g["reference"]: g["fk_target"][1] for g in uses}
        try:
            plan = _edit(sql, block, scopes[block], schema, path, sites, uses[0])
            # This is menu construction only. Never install a draft here.
            may_close = all(
                e.error_type == "COLUMN_NOT_FOUND_NEEDS_JOIN"
                and e.context.get("scope_index") == index
                and e.context.get("reference") in sites
                for e in errors
            )
            # One new binding can clear a dependent grouping diagnostic too.
            # Before shifting an ON role, reanalyze the whole concrete draft.
            if plan and preview_clean is not None:
                if not preview_clean(plan.sql):
                    continue
                may_close = True
            if plan and not check_frame(
                sql,
                plan.sql,
                "mysql",
                errors,
                allow_restructure=True,
                certified_lift=False,
                terminal=may_close,
            ):
                if keep is None or keep(plan.sql):
                    plans.append(plan)
        except (SqlglotError, KeyError, IndexError, ValueError, RecursionError):
            continue
        if len(plans) >= 8:
            break
    return plans


def fk_choice_prompt(sql, question, plans):
    options = "\n".join(f"{chr(65 + i)}. {plan.description}" for i, plan in enumerate(plans))
    if any(p.mode for p in plans):
        return (
            f"Question: {question}\nFailing MySQL query:\n{sql}\n"
            "Choose one complete option. Each letter applies ALL its listed JOINs and bindings. "
            "A partial option leaves other binding errors for a later round. "
            "Check the requested entity, the source of each column and the JOIN keys. "
            "An INNER JOIN can drop unmatched rows or repeat rows. "
            "Reply with one letter, or NONE if no option fits.\n" + options
        )
    return (
        f"Question: {question}\nFailing MySQL query:\n{sql}\n"
        "Choose one FK path that supplies the requested columns in the indicated block. "
        "An INNER JOIN may drop rows or repeat them. Check the relationship and the role "
        "of each column. Other errors can wait. Reply with one letter or NONE.\n" + options
    )


def retry_active(enabled, retry, current, committed, intact):
    """FKRetry.active. Never change the first request or use a stale snapshot."""
    return enabled and retry > 0 and current == committed and intact


def retry_examples(plans, route, blocked, fingerprint, clean):
    """Restrict existing choices to the exact site and paths shown to the model."""
    ctx = route.context
    site = (ctx["scope_index"], ctx["reference"], *ctx["fk_target"])
    paths = tuple(f"Block {site[0] + 1}: {p}. " for p in route.candidates[:3])
    result = []
    for plan in plans:
        if (
            (plan.block, plan.reference, plan.table, plan.column) == site
            and plan.description.startswith(paths)
            and fingerprint(plan.sql) not in blocked
            and clean(plan.sql)
        ):
            result.append(plan)
            if len(result) == 3:
                break
    return result


def review_prompt(examples):
    edits = "\n".join(f"{i}. {p.description}" for i, p in enumerate(examples, 1))
    listings = "\n".join(f"Draft {i}\n{p.sql.strip()}" for i, p in enumerate(examples, 1))
    return (
        "\nReview the complete FK drafts below against the question. "
        "The task is to bind the missing column in the current SQL. "
        "Each draft follows a declared key path and uses the column on its destination table. "
        "These drafts pass static checks and have not been executed.\n"
        + edits
        + "\nCheck the relationship. An INNER JOIN can omit unmatched rows or duplicate "
        "a source row with multiple matches. For an aggregate, check which entity the question "
        "asks to count or measure. Multiple matches can be correct when counting related items.\n"
        + listings
        + "\nIf a draft fits, return its full SQL verbatim. Do not copy the label "
        "or combine drafts. Return give up if no path fits the requested relationship."
    )
