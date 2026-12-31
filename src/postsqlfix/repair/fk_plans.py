"""Recover FK choices that were lost before a complete draft was available.

The only inputs are the committed SQL, its root grants and a read-only preview.
These drafts still go through the normal attempt, history and execution checks.
"""

from dataclasses import replace
from itertools import combinations, islice, product

from sqlglot.errors import SqlglotError

from postsqlfix.core.sql_parser import parse_mysql_query
from postsqlfix.repair.fk_choices import _edit, apply_spans, provider_groups
from postsqlfix.repair.frame import check_frame
from postsqlfix.validation.bindings import scope_sources
from postsqlfix.validation.fk_recovery import expanded

# Independent of the model-call budget. Bound pathological catalogs and
# products, never infer that there is no completion when this limit is hit.
MAX_DRAFTS = 256
MAX_OPTIONS = 8


def screen(fresh, frame, progress, history, joint, clean):
    return fresh and frame and progress and history and (not joint or clean)


def fallback(queued, terminal):
    return not (queued or terminal)


def selections(grants):
    """One decision per binding key, including every spelling of the same use."""
    keys = tuple(dict.fromkeys(g["binding_key"] for g in grants))
    yield grants
    for size in range(1, len(keys)):
        for picked in combinations(keys, size):
            yield [g for g in grants if g["binding_key"] in picked]


def _render(sql, scopes, block, schema, route, grants):
    sites = {g["reference"]: g["fk_target"][1] for g in grants}
    try:
        return _edit(sql, block, scopes[block], schema, route, sites, grants[0])
    except (SqlglotError, KeyError, IndexError, ValueError, RecursionError):
        return None


def _joint(sql, groups, scopes, blocks, schema, required):
    """One whole path per disjoint block. No re-analysis of singleton prefixes."""
    if len(required) < 2:
        return
    pools = {idx: [] for idx in sorted(required)}
    for (idx, _, route), grants in groups:
        if {g["binding_key"] for g in grants} != required[idx]:
            continue
        draft = _render(sql, scopes, blocks[idx], schema, route, grants)
        if draft:
            pools[idx].append(draft)
    if not all(pools.values()):
        return
    for batch in islice(product(*pools.values()), MAX_DRAFTS):
        edits = tuple(e for plan in batch for e in plan.edits)
        text = apply_spans(sql, edits)
        if text is not None:
            yield replace(
                batch[0],
                sql=text,
                edits=edits,
                mode="joint",
                description="Apply together: " + " | ".join(p.description for p in batch),
            )


def _single(sql, groups, scopes, blocks, schema):
    # Interleave the alternatives, so one large binding group cannot consume
    # the entire search before other paths have had a chance to render.
    streams = [(idx, route, selections(gs)) for (idx, _, route), gs in groups]
    while streams:
        more = []
        for idx, route, stream in streams:
            chosen = next(stream, None)
            if chosen:
                yield _render(sql, scopes, blocks[idx], schema, route, chosen)
                more.append((idx, route, stream))
        streams = more


def recover(sql, errors, schema, ordinary, keep, preview):
    """Return a screened fallback menu, or [] to preserve the normal path.

    preview returns (strict key subset, no recurrence, clean). It does not
    execute a candidate or install any history. Per-block permissions and
    protected fields are checked on the composed SQL with the real terminal bit.
    """
    if not schema.foreign_keys or any(
        e.error_type in {"TABLE_NOT_FOUND", "SET_ARITY_MISMATCH", "CTE_COLUMN_ALIAS_MISMATCH"}
        or "recursive_slot" in e.context
        for e in errors
    ):
        return []
    grants = [
        e.context
        for e in expanded(errors)
        if e.error_type == "COLUMN_NOT_FOUND_NEEDS_JOIN"
        and e.context.get("fk_paths")
        and not e.context.get("diagnostic_only")
    ]
    if not grants:
        return []
    try:
        scopes, bad = scope_sources(parse_mysql_query(sql), schema.lower_case_table_names)
    except (SqlglotError, RecursionError, ValueError):
        return []
    if bad:
        return []
    blocks = list(scopes)
    groups, required, split = provider_groups(grants, blocks)
    if not groups:
        return []
    if (
        len(groups) <= 32
        and len(ordinary) < MAX_OPTIONS
        and len(required) == 1
        and not split
        and not any(g.get("fk_extra") for g in grants)
    ):
        return []
    # Do not displace a working old ballot.
    try:
        if any(all(preview(p.sql)[:2]) for p in ordinary):
            return []
    except (KeyError, IndexError, SqlglotError, ValueError, RecursionError):
        return []
    ordered = sorted(groups.items(), key=lambda pair: (len(pair[0][2]), pair[0][0], pair[0][2]))
    full, partial, seen = [], [], set()
    for stream in (
        _joint(sql, ordered, scopes, blocks, schema, required),
        _single(sql, ordered, scopes, blocks, schema),
    ):
        for draft in islice(stream, MAX_DRAFTS):
            if not draft or draft.sql in seen or not keep(draft.sql):
                continue
            seen.add(draft.sql)
            try:
                progress, history, clean = preview(draft.sql)
                if not progress or not history:
                    continue
                allowed = not check_frame(
                    sql,
                    draft.sql,
                    "mysql",
                    errors,
                    allow_restructure=True,
                    certified_lift=False,
                    terminal=clean,
                    schema=schema,
                )
            except (KeyError, IndexError, SqlglotError, ValueError, RecursionError):
                continue
            if not screen(True, allowed, progress, history, draft.mode == "joint", clean):
                continue
            if clean:
                full.append(draft if draft.mode == "joint" else replace(draft, mode="complete"))
                if len(full) == MAX_OPTIONS:
                    return full
            elif len(partial) < MAX_OPTIONS:
                partial.append(
                    replace(draft, mode="partial", description="Partial: " + draft.description)
                )
    return (full + partial)[:MAX_OPTIONS]
