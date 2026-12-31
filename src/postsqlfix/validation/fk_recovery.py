"""Supplementary MySQL grants. Derive them from the committed scope alone."""

from dataclasses import replace

from sqlglot import exp

from postsqlfix.core.mysql_reference import reference_parts


def eligible(exact, hops):
    """FKPlanRecovery.eligible. Uniqueness follows traversal direction."""
    return exact and bool(hops) and all(edge and unique for edge, unique in hops)


def _unique(schema, table, col):
    return schema.primary_keys.get(table) == {col} or {col.casefold()} in schema.grouping_keys.get(
        table, ()
    )


def _routes(schema, tables, excluded):
    # Same bound as ForeignKeyPathFinder.find_paths (four tables).
    # Keep distinct FK column pairs, including parallel edges.
    edges = {}
    for a, b in schema.foreign_keys:
        if schema.supports_fk((a, b)):
            for src, dst in ((a, b), (b, a)):
                if (
                    dst[0] not in tables
                    and dst[0].casefold() not in excluded
                    and _unique(schema, *dst)
                ):
                    edges.setdefault(src[0], set()).add((src, dst))

    def walk(table, path, seen):
        if len(path) == 3:
            return
        for edge in sorted(edges.get(table, ())):
            dest = edge[1][0]
            if dest in seen:
                continue
            route = (*path, edge)
            yield route
            yield from walk(dest, route, seen | {dest})

    for name in sorted(tables):
        yield from walk(name, (), {name})


def supplement(scope, sources, errors, schema, pinned):
    """Keep the primary diagnostic unchanged. Do not lend rights across roles."""
    if not schema.foreign_keys or not isinstance(scope.expression, exp.Select):
        return
    physical = {
        alias: schema.table_key(t.name)
        for alias, t in sources.items()
        if isinstance(t, exp.Table) and not t.db and not t.catalog
    }
    tables = set(physical.values())
    if not tables or any(e.is_star for e in scope.expression.expressions):
        return
    excluded = {a.casefold() for a in (*scope.sources, *scope.cte_sources)}
    routes = None
    for error in errors:
        ctx = error.context
        named = error.error_type == "TABLE_NOT_IN_FROM"
        if not named and error.error_type not in (
            "COLUMN_NOT_FOUND",
            "COLUMN_NOT_FOUND_NEEDS_JOIN",
        ):
            continue
        if any(
            ctx.get(k)
            for k in (
                "diagnostic_only",
                "keep_role",
                "qualifier_owners",
                "recursive_slot",
                "lookup_plans",
                "heuristic_join",
            )
        ):
            continue
        parts = reference_parts(ctx.get("reference", ""))
        key = ctx.get("binding_key", ())
        if not 1 <= len(parts) <= 2 or len(key) != 4 or key in pinned:
            continue
        field = parts[-1]
        if named:
            # Only a missing physical source in a single flat block. Never
            # reinterpret a hidden alias, correlated use or self-join role.
            if (
                len(parts) != 2
                or scope.parent
                or scope.expression.args.get("with_")
                or scope.expression.args.get("with")
                or len(sources) != 1
                or scope.expression.find(exp.Subquery)
                or key[1] != "unresolved"
            ):
                continue
            owner = schema.table_key(parts[0])
            if owner in tables or not schema.has_table(owner):
                continue
        else:
            if (
                key[0] != key[1]
                or ctx.get("fk_target", ("", field))[1].casefold() != field.casefold()
            ):
                continue
            if key[2][0] != "table" or key[2][1] not in tables:
                continue
            if any(
                field.casefold() in {c.casefold() for c in schema.columns.get(t, ())}
                for t in tables
            ):
                continue
        if routes is None:
            routes = tuple(_routes(schema, tables, excluded))
        prior = set(ctx.get("fk_paths", ())) | set(ctx.get("fk_direct", ()))
        extra = []
        for path in routes:
            target = path[-1][1][0]
            if path in prior or (named and target != owner):
                continue
            exact = any(c.casefold() == field.casefold() for c in schema.columns.get(target, ()))
            if exact and eligible(
                exact,
                [
                    (schema.supports_fk(e) or schema.supports_fk(e[::-1]), _unique(schema, *e[1]))
                    for e in path
                ],
            ):
                extra.append(path)
        if not extra:
            continue
        ctx["fk_extra"] = tuple(sorted(extra, key=lambda p: (len(p), p)))
        ctx["fk_named"] = named
        ctx.setdefault("fk_target", (ctx["fk_extra"][0][-1][1][0], field))
        ctx["fold_aliases"] = bool(schema.lower_case_table_names)
        cols = dict(ctx.get("fk_columns", ()))
        for path in extra:
            for _, (table, _) in path:
                if table not in cols:
                    cols[table] = frozenset(c.casefold() for c in schema.columns[table])
        ctx["fk_columns"] = tuple(sorted(cols.items()))


def expanded(errors):
    """Private FK-only view. Existing diagnostics and ledger keys stay intact."""
    result = []
    for error in errors:
        ctx = error.context
        if ctx.get("fk_extra") and not ctx.get("diagnostic_only"):
            paths = (*ctx.get("fk_paths", ()), *ctx["fk_extra"])
            error = replace(
                error, error_type="COLUMN_NOT_FOUND_NEEDS_JOIN", context=dict(ctx, fk_paths=paths)
            )
        result.append(error)
    return result
