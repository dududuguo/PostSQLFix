"""Opt-in, read-only lookup evidence for a fixed MySQL snapshot."""

from copy import copy

from sqlglot import exp
from sqlglot.errors import SqlglotError

from postsqlfix.analysis.mysql_lookup import (
    CompositeEdge,
    LookupPlan,
    _references,
    lookup_plans,
    plans_for,
    quote,
    render_plan,
)
from postsqlfix.core.mysql_reference import reference_parts
from postsqlfix.core.sql_parser import parse_mysql_query
from postsqlfix.validation.bindings import binding_key, block_path, scope_sources


def eligible(rows, joined, hits, conflicts):
    return (
        all(type(n) is int and n >= 0 for n in (rows, joined, hits, conflicts))
        and 0 < hits <= rows == joined
        and conflicts == 0
    )


def profile_pairs(schema, cursor, rules):
    """COUNT(*) on the actual LEFT JOIN counts fanout under MySQL coercion.
    The corroborating field is checked after joining, never used to hide matches.
    """
    if schema.foreign_keys:
        return ()
    edges = []
    for rule in rules:
        target = rule["target"]
        first, second = (tuple(pair) for pair in rule["keys"])
        check = rule.get("corroborate")
        if (
            first[0] == second[0]
            or first[1] == second[1]
            or set(rule) - {"sources", "target", "keys", "corroborate"}
        ):
            raise ValueError("Invalid composite lookup configuration")
        for source in rule["sources"]:
            if source == target or not {source, target} <= schema.tables:
                continue
            if any(e.source == source and e.target == target for e in schema.lookup_edges):
                continue
            pairs = (first, second)
            if not all(
                a in schema.columns[source]
                and b in schema.columns[target]
                and schema.get_column_type(source, a)
                and schema.get_column_type(source, a) == schema.get_column_type(target, b)
                for a, b in pairs + ((tuple(check),) if check else ())
            ):
                continue
            on = " AND ".join(f"l.{quote(a)} = r.{quote(b)}" for a, b in pairs)
            key = f"r.{quote(first[1])}"
            conflicts = "0"
            if check:
                a, b = check
                conflicts = (
                    f"COUNT(CASE WHEN {key} IS NOT NULL AND "
                    f"(l.{quote(a)} = r.{quote(b)}) IS NOT TRUE THEN 1 END)"
                )
            cursor.execute(
                f"SELECT (SELECT COUNT(*) FROM {quote(source)}), COUNT(*), "
                f"COUNT({key}), {conflicts} FROM {quote(source)} l "
                f"LEFT JOIN {quote(target)} r ON {on}"
            )
            rows, joined, hits, bad = cursor.fetchone()
            if eligible(rows, joined, hits, bad):
                edges.append(
                    CompositeEdge(
                        source, first[0], target, first[1], hits, rows, additional=(second,)
                    )
                )
    return tuple(dict.fromkeys(edges))


def paired_options(sql, errors, schema, keep=None):
    """Only a missing field on its named base role. No changes to old ONs."""
    edges = getattr(schema, "composite_lookups", ())
    if (
        not edges
        or schema.foreign_keys
        or not errors
        or any(
            e.error_type != "COLUMN_NOT_FOUND"
            or "recursive_slot" in e.context
            or any(
                e.context.get(k)
                for k in (
                    "lookup_plans",
                    "diagnostic_only",
                    "heuristic_join",
                    "keep_role",
                    "fk_paths",
                    "qualifier_owners",
                )
            )
            for e in errors
        )
    ):
        return []
    from postsqlfix.repair.frame import _binding_match

    try:
        tree = parse_mysql_query(sql)
        blocks, bad = scope_sources(tree, schema.lower_case_table_names)
        if bad:
            return []
        scopes = list(blocks)
        choices = []
        for e in errors:
            ctx = e.context
            i, ref = ctx.get("scope_index"), ctx.get("reference")
            if not ref or type(i) is not int or not 0 <= i < len(scopes):
                continue
            block = scopes[i]
            sources = blocks[block]
            parts = reference_parts(ref)
            if len(parts) != 2 or block_path(block) != ctx.get("scope_path"):
                continue
            alias = parts[0].lower() if schema.lower_case_table_names else parts[0]
            q = block.expression
            if (
                not isinstance(q, exp.Select)
                or alias not in sources
                or any(not isinstance(t, exp.Table) or t.db or t.catalog for t in sources.values())
                or any(j.method or j.args.get("using") for j in q.args.get("joins") or ())
            ):
                continue
            source = schema.table_key(sources[alias].name)
            relevant = tuple(
                edge
                for edge in edges
                if isinstance(edge, CompositeEdge)
                and edge.source == source
                and len(edge.additional) == 1
                and parts[1].casefold()
                not in {edge.target_key.casefold(), edge.additional[0][1].casefold()}
            )
            if not relevant or any(
                c.casefold() == parts[1].casefold() for c in schema.columns[source]
            ):
                continue
            refs = _references(block, ref)
            if not refs or any(
                isinstance(c.find_ancestor(exp.Join, exp.Select), exp.Join)
                or binding_key(block, c, blocks, schema) != ctx.get("binding_key")
                for c in refs
            ):
                continue
            view = copy(schema)
            view.lookup_edges = relevant
            options = tuple(
                p
                for p in plans_for(block, i, sources, view, e)
                if isinstance(p, LookupPlan) and p.alias == alias
            )
            if options:
                item = copy(e)
                item.context = dict(ctx, lookup_plans=options)
                choices.append(item)
        result = []
        for p in lookup_plans(choices):
            candidate = render_plan(sql, p)
            if _binding_match(p.materialize(tree), parse_mysql_query(candidate), {}) and (
                keep is None or keep(candidate)
            ):
                result.append(p)
        return result
    except (SqlglotError, IndexError, KeyError, StopIteration, ValueError, RecursionError):
        return []
