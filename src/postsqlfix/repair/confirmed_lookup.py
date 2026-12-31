"""Use a confirmed single lookup as-is. Never create or expand a lookup menu."""

from sqlglot import exp
from sqlglot.errors import SqlglotError

from postsqlfix.analysis.mysql_fields import Receipt
from postsqlfix.analysis.mysql_lookup import LookupEdge, LookupPlan, render_plan
from postsqlfix.core.sql_parser import parse_mysql_query
from postsqlfix.repair.frame import _binding_match, check_frame
from postsqlfix.repair.mysql_close import FinalPlan, _live_bindings


def choose(menu, live, receipts, safe):
    """ConfirmedLookup.choose. Every input list is inspected before taking a choice."""
    if not safe or len(menu) != 1 or tuple(menu) != tuple(live) or len(receipts) != 1:
        return None
    (plan,) = menu
    (proof,) = receipts
    if (
        type(plan) is not LookupPlan
        or type(proof) is not Receipt
        or proof.canonical is not True
        or plan.extra
        or plan.qualify
        or not plan.preserves_names()
        or plan.column != proof.field
        or type(plan.edge) is not LookupEdge
        or type(proof.edge) is not LookupEdge
    ):
        return None
    edge, attested = plan.edge, proof.edge

    def route(e):
        return e.source, e.key, e.target, e.target_key

    # profile_fields has already checked source count == LEFT JOIN count.
    counts = (
        edge.rows,
        edge.matched,
        edge.nonnull_rows,
        attested.rows,
        attested.matched,
        proof.populated,
    )
    if (
        route(edge) == route(attested)
        and all(type(x) is int and x > 0 for x in counts)
        and len(set(counts)) == 1
    ):
        return plan


def proposal(sql, errors, schema):
    confirmations = getattr(schema, "lookup_confirmations", ())
    if not confirmations or schema.foreign_keys or len(errors) != 1:
        return None
    (e,) = errors
    ctx = e.context
    menu = ctx.get("lookup_plans", ())
    if (
        e.error_type != "COLUMN_NOT_FOUND_NEEDS_JOIN"
        or not isinstance(menu, (list, tuple))
        or len(menu) != 1
        or type(menu[0]) is not LookupPlan
        or "recursive_slot" in ctx
        or any(
            ctx.get(k)
            for k in (
                "diagnostic_only",
                "keep_role",
                "heuristic_join",
                "fk_paths",
                "qualifier_owners",
            )
        )
    ):
        return None
    plan = menu[0]
    if type(plan.edge) is not LookupEdge or not isinstance(plan.column, str):
        return None
    field = plan.column.casefold()
    edge = plan.edge
    key = ctx.get("binding_key", ())
    if (
        not isinstance(key, tuple)
        or len(key) != 4
        or key[0] != key[1]
        or key[3] != field
        or not isinstance(key[2], tuple)
        or key[2][:2] != ("table", edge.source)
        or any(
            r.edge.source == edge.source and r.field.casefold() == field
            for r in schema.field_lookups
        )
        or any(
            r.dimension.source == edge.source and r.field.casefold() == field
            for r in schema.source_extensions
        )
    ):
        return None
    proofs = [
        r for r in confirmations if r.edge.source == edge.source and r.field.casefold() == field
    ]
    if not proofs:
        return None
    try:
        tree = parse_mysql_query(sql)
        if (
            tree.find(exp.Lock, exp.Into, exp.TableSample, exp.Parameter, exp.Placeholder)
            or any(w.args.get("recursive") for w in tree.find_all(exp.With))
            or any(t.comments for t in tree.walk())
        ):
            return None
        # Rebuild the ordinary menu from the committed block, not the
        # choices left after ranking, failed votes or retries.
        live = _live_bindings(tree, [e], schema, closing=False)
        if not choose(menu, live, proofs, True):
            return None
        query = render_plan(sql, plan)
        if (
            query != sql
            and _binding_match(plan.materialize(tree), parse_mysql_query(query), {})
            and not check_frame(
                sql,
                query,
                "mysql",
                errors,
                allow_restructure=True,
                certified_lift=False,
                terminal=True,
                schema=schema,
            )
        ):
            return FinalPlan("confirmed_lookup", query, plan)
    except (
        SqlglotError,
        TypeError,
        ValueError,
        KeyError,
        IndexError,
        RecursionError,
        StopIteration,
    ):
        return None
