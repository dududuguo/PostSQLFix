"""Explicit terminal substitution of one misidentified physical role on a fixed snapshot."""

import re
from dataclasses import dataclass

from sqlglot import exp
from sqlglot.errors import SqlglotError

from postsqlfix.analysis.mysql_lookup import quote
from postsqlfix.core.sql_parser import parse_mysql_query
from postsqlfix.diagnostics.error_model import NON_ACTIONABLE_TYPES
from postsqlfix.validation.bindings import binding_key, block_path, scope_sources


@dataclass(frozen=True)
class Role:
    sources: tuple
    missing: tuple
    target: str
    description: str
    period: str
    rows: int
    pairs: int
    old_key: str
    new_key: str
    peer_key: str
    peers: tuple
    populated: tuple


def profile_roles(schema, cursor, rule):
    if not rule or schema.foreign_keys:
        return ()
    result = []
    old, other = rule["original_key"], rule["peer_key"]
    sources = tuple(t for t in rule["sources"] if old in schema.columns.get(t, ()))
    for target, key, period, label in rule["targets"]:
        attrs = schema.columns.get(target, ())
        if not sources or target in sources or not {key, period, "SUBJECT_ID"} <= set(attrs):
            continue
        values = [c for c in rule["missing"] if c in attrs]
        if not values:
            continue
        cursor.execute(
            f"SELECT COUNT(*), COUNT(DISTINCT SUBJECT_ID,{quote(period)}), "
            + ", ".join(f"COUNT({quote(c)})" for c in values)
            + f" FROM {quote(target)}"
        )
        rows, pairs, *counts = cursor.fetchone()
        if not (0 < pairs <= rows):
            continue
        populated = tuple(c for c, n in zip(values, counts) if 0 < n <= rows)
        peers = []
        for peer in rule["peers"]:
            if (
                peer == target
                or other not in schema.columns.get(peer, ())
                or not schema.get_column_type(target, key)
                or schema.get_column_type(target, key) != schema.get_column_type(peer, other)
            ):
                continue
            cursor.execute(
                f"SELECT COUNT(*), COUNT(d.{quote(other)}) FROM {quote(target)} t "
                f"LEFT JOIN {quote(peer)} d ON t.{quote(key)} = d.{quote(other)}"
            )
            joined, hits = cursor.fetchone()
            if joined == rows and 0 < hits <= rows:
                peers.append((peer, hits))
        result.append(
            Role(
                sources,
                tuple(rule["missing"]),
                target,
                label,
                period,
                rows,
                pairs,
                old,
                key,
                other,
                tuple(peers),
                populated,
            )
        )
    return tuple(result)


@dataclass(frozen=True)
class Offer:
    sql: str
    role: Role
    old: str
    alias: str
    missing: tuple
    peer: str

    rule = "source_role"
    export = ""


def confirms(error, offer):
    # A 1054 for another site is not a witness for this role.
    match = re.match(
        r"^(?:Error executing SQL: )?1054(?: \(42S22\))?:? Unknown column '([^']+)'",
        error or "",
        re.I,
    )
    return bool(match and match[1].casefold() in offer.missing)


def prompt(offers, sql, question):
    if offers[0].rule == "related_filter":
        from postsqlfix.repair.related_filter import prompt as filter_prompt

        return filter_prompt(offers, sql, question)
    if offers[0].rule == "joint_aggregate":
        from postsqlfix.repair.joint_aggregate import prompt as joint_prompt

        return joint_prompt(offers, sql, question)
    lines = []
    for i, p in enumerate(offers):
        r = p.role
        endpoint = ""
        if p.peer:
            endpoint = (
                f" Map {p.alias}.{r.old_key} to {p.alias}.{r.new_key} in ON. "
                f"{dict(r.peers)[p.peer]}/{r.rows} match {p.peer} before filtering."
            )
        lines.append(
            f"{chr(65 + i)}. {r.target}: {r.description}. {r.rows} rows, "
            f"{r.pairs} distinct (SUBJECT_ID, {r.period}) pairs.{endpoint}"
        )
    p = offers[0]
    return (
        f"Question: {question}\nFailed SQL:\n{sql}\n"
        f"{p.old} ({p.alias}) lacks {', '.join(p.missing)}. Replacing it changes which rows "
        "are counted. A subject may repeat across years or terms. "
        "Compare subject catalog, term summaries and actual offerings. "
        "Repeated subjects affect totals and averages. Choose only if the question requires "
        "the new population. If it asks about the original programs, or the grain is unclear, "
        "reply NONE. Reply with one letter or NONE.\n" + "\n".join(lines)
    )


def _span(token):
    return token.meta["start"], token.meta["end"] + 1


def terminal_offers(sql, errors, schema):
    from postsqlfix.repair.joint_aggregate import offers as joint_offers
    from postsqlfix.repair.related_filter import offers as filter_offers

    return (
        offers(sql, errors, schema)
        or joint_offers(sql, errors, schema)
        or filter_offers(sql, errors, schema)
    )


def offers(sql, errors, schema):
    roles = getattr(schema, "source_roles", ())
    active = [e for e in errors if e.error_type not in NON_ACTIONABLE_TYPES]
    if (
        not roles
        or schema.foreign_keys
        or not active
        or any(
            e.error_type != "COLUMN_NOT_FOUND"
            or "recursive_slot" in e.context
            or any(
                e.context.get(k)
                for k in (
                    "diagnostic_only",
                    "lookup_plans",
                    "fk_paths",
                    "heuristic_join",
                    "qualifier_owners",
                    "keep_role",
                )
            )
            for e in active
        )
    ):
        return ()
    try:
        tree = parse_mysql_query(sql)
        if (
            any(n.comments for n in tree.walk())
            or any(w.args.get("recursive") for w in tree.find_all(exp.With))
            or tree.find(exp.Placeholder, exp.Parameter, exp.Into, exp.Lock)
        ):
            return ()
        blocks, bad = scope_sources(tree, schema.lower_case_table_names)
        i = active[0].context.get("scope_index")
        if bad or type(i) is not int or not 0 <= i < len(blocks):
            return ()
        block = list(blocks)[i]
        entries = blocks[block]
        q = block.expression
        if (
            not isinstance(q, exp.Select)
            or any(x.is_star for x in q.selects)
            or any(j.method or j.args.get("using") or j.side for j in q.args.get("joins") or ())
            or any(not isinstance(t, exp.Table) or t.db or t.catalog for t in entries.values())
        ):
            return ()
        missing = {e.context["binding_key"] for e in active}
        if any(
            e.context.get("scope_index") != i or e.context.get("scope_path") != block_path(block)
            for e in active
        ):
            return ()
        norm = str.lower if schema.lower_case_table_names else str
        result = []
        for t in block.tables:
            name, alias = schema.table_key(t.name), norm(t.alias_or_name)
            if (
                entries.get(alias) is not t
                or not isinstance(t.this, exp.Identifier)
                or not any(name in r.sources for r in roles)
                or any(k not in ("this", "alias") and v for k, v in t.args.items())
                or any(
                    e.error_type == "COLUMN_NOT_FOUND" and not e.context.get("reference")
                    for e in active
                )
            ):
                continue
            if not t.alias and len(entries) > 1:
                continue
            # Reject uncertain ownership, including nested or correlated consumers.
            if any(
                c.find_ancestor(exp.Select) is not q and (not c.table or norm(c.table) == alias)
                for c in q.find_all(exp.Column)
            ):
                continue
            local = [c for c in block.find_all(exp.Column) if c.find_ancestor(exp.Select) is q]
            if any(not c.table for c in local) and len(entries) != 1:
                continue
            reads = [c for c in local if not c.table or norm(c.table) == alias]
            if not reads or any(c.is_star or c.db or c.catalog for c in reads):
                continue
            absent = [
                c for c in reads if c.name.lower() not in {k.lower() for k in schema.columns[name]}
            ]
            if not absent or {binding_key(block, c, blocks, schema) for c in absent} != missing:
                continue
            anchors = [
                c for c in reads if isinstance(c.find_ancestor(exp.Join, exp.Select), exp.Join)
            ]
            if len(anchors) != int(len(entries) > 1):
                continue
            peer = ""
            if anchors:
                (col,) = anchors
                eq = col.parent
                if not isinstance(eq, exp.EQ) or not isinstance(eq.parent, exp.Join):
                    continue
                other = eq.right if eq.left is col else eq.left
                if (
                    not isinstance(other, exp.Column)
                    or not other.table
                    or other.db
                    or other.catalog
                    or norm(other.table) == alias
                    or norm(other.table) not in entries
                ):
                    continue
                peer = schema.table_key(entries[norm(other.table)].name)
            for r in roles:
                if (
                    name not in r.sources
                    or r.target == name
                    or r.target.lower() in {x.lower() for x in block.cte_sources}
                    or any(x.name.lower() == r.target.lower() for x in entries.values())
                    or any(c.name.upper() not in r.populated for c in absent)
                ):
                    continue
                if anchors and (
                    peer not in dict(r.peers)
                    or other.name.upper() != r.peer_key
                    or col.name.upper() != r.old_key
                    or not col.table
                ):
                    continue
                attrs = {c.lower() for c in schema.columns[r.target]}
                if any(c.name.lower() not in attrs for c in reads if not anchors or c is not col):
                    continue
                # Substitute source tokens only; no SQL serializer round trip.
                start, end = _span(t.this)
                edits = [
                    (start, end, quote(r.target) + ("" if t.alias else " AS " + quote(t.name)))
                ]
                if anchors:
                    edits.append((*_span(col.this), quote(r.new_key)))
                candidate = sql
                for a, b, text in sorted(edits, reverse=True):
                    candidate = candidate[:a] + text + candidate[b:]
                if _exact(tree, candidate, t, anchors, r):
                    result.append(
                        Offer(
                            candidate,
                            r,
                            name,
                            t.alias_or_name,
                            tuple(sorted({e.context["reference"].casefold() for e in active})),
                            peer,
                        )
                    )
        return tuple(result)
    except (SqlglotError, IndexError, KeyError, ValueError, RecursionError):
        return ()


def _exact(tree, candidate, table, anchors, role):
    from postsqlfix.repair.frame import _binding_match

    expected = tree.copy()
    (t,) = [n for n in expected.find_all(exp.Table) if _span(n.this) == _span(table.this)]
    if not t.alias:
        t.set("alias", exp.TableAlias(this=exp.to_identifier(t.name, quoted=True)))
    t.set("this", exp.to_identifier(role.target, quoted=True))
    if anchors:
        (c,) = [n for n in expected.find_all(exp.Column) if _span(n.this) == _span(anchors[0].this)]
        c.set("this", exp.to_identifier(role.new_key, quoted=True))
    return _binding_match(expected, parse_mysql_query(candidate), {})
