"""Model-only physical source choices. Never substitute an existing relation."""

from dataclasses import dataclass

from sqlglot import exp
from sqlglot.errors import SqlglotError

from postsqlfix.analysis.mysql_lookup import LookupEdge, quote
from postsqlfix.core.sql_parser import parse_mysql_query
from postsqlfix.repair.frame import check_frame
from postsqlfix.validation.bindings import scope_sources


def table_projection(sql, schema):
    """Expose table names and the fields a source-only repair can read."""
    try:
        tree = parse_mysql_query(sql)
    except (SqlglotError, ValueError, RecursionError):
        return None
    # Collect over all blocks, including outer references in a correlated query.
    # Do not guess an owner. Keep the same name in every table that supplies it.
    names = {c.name.casefold() for c in tree.find_all(exp.Column)}
    wide = any(not isinstance(s.parent, exp.Count) for s in tree.find_all(exp.Star))
    for join in tree.find_all(exp.Join):
        wide |= join.method == "NATURAL"
        names.update(c.name.casefold() for c in join.args.get("using") or ())
    return {
        t: sorted(c for c in schema.columns.get(t, ()) if wide or c.casefold() in names)
        for t in sorted(schema.tables)
    }


@dataclass(frozen=True)
class TableChoice:
    block: int
    reference: str
    column: str  # audit replacement field
    fields: tuple
    sql: str
    covered: tuple = ()


def _covered_site(scope, entries, table, target, schema, norm):
    """One local, positive equality to an earlier physical source. Never infer a key from names."""
    q = scope.expression
    source = q.args.get("from") or q.args.get("from_")
    if not isinstance(q, exp.Select) or not source:
        return None
    earlier = [source.this]
    for join in q.args.get("joins") or ():
        if join.this is not table:
            earlier.append(join.this)
            continue
        on = join.args.get("on")
        if (
            join.side not in ("", "LEFT")
            or join.kind not in ("", "INNER", "OUTER")
            or not isinstance(on, exp.EQ)
        ):
            return None
        left, right = on.left, on.right
        if any(
            not isinstance(c, exp.Column) or not c.table or c.db or c.catalog or c.is_star
            for c in (left, right)
        ):
            return None
        if norm(left.table) == norm(table.alias_or_name):
            left, right = right, left
        fact = entries.get(norm(left.table))
        if (
            norm(right.table) != norm(table.alias_or_name)
            or left.name.casefold() != right.name.casefold()
            or not isinstance(fact, exp.Table)
            or fact.db
            or fact.catalog
            or not any(fact is t for t in earlier)
        ):
            return None
        src = schema.table_key(fact.name)
        matches = [
            e
            for e in schema.lookup_edges
            if type(e) is LookupEdge
            and (e.source, e.target) == (src, target)
            and e.key.casefold() == left.name.casefold()
            and e.target_key.casefold() == right.name.casefold()
        ]
        if len(matches) != 1:
            return None
        edge = matches[0]
        # profile_lookups already excludes fan-out on the snapshot, including
        # the case where missing and duplicated keys would cancel out.
        if (
            any(type(n) is not int for n in (edge.rows, edge.nonnull_rows, edge.matched))
            or not 0 < edge.rows == edge.matched == edge.nonnull_rows
            or edge.key not in schema.columns.get(src, ())
            or edge.target_key not in schema.columns.get(target, ())
        ):
            return None
        return src, edge.key, edge.rows
    return None


def table_choices(sql, errors, schema, keep=None, *, profiled=False):
    missing = [e for e in errors if e.error_type == "TABLE_NOT_FOUND" and e.target]
    if not missing or not schema or any(e.context.get("heuristic_join") for e in errors):
        return []
    try:
        fold = missing[0].context.get("fold_aliases", False)
        norm = str.lower if fold else str
        tree = parse_mysql_query(sql)
        scopes, bad = scope_sources(tree, fold)
        if bad:
            return []
        catalog = {norm(t) for t in missing[0].context.get("catalog_tables", ())}
        used = {norm(t.name) for t in tree.find_all(exp.Table)}
        result, extra, ordered, ordered_extra = [], [], [], []
        profiled = profiled and not schema.foreign_keys and bool(schema.lookup_edges)
        for name in dict.fromkeys(e.target for e in missing):
            if norm(name) in catalog:
                continue
            sites = [
                (i, scope, t)
                for i, (scope, entries) in enumerate(scopes.items())
                for t in scope.tables
                if norm(t.name) == norm(name) and entries.get(norm(t.alias_or_name)) is t
            ]
            if not sites:
                continue
            spans, fields = [], set()
            uses_order_alias = False
            for _, scope, t in sites:
                site = _site(sql, scope, t, norm, schema if profiled else None, scopes[scope])
                if not site:
                    break
                span, reads, sort_alias = site
                uses_order_alias |= sort_alias
                spans.append(span)
                fields.update(reads)
            else:
                # MissingTableMenu.offers: intersect requirements across all sites.
                tokens = set(name.lower().split("_")) - {"", "sis", "dw", "all", "hist", "data"}
                for target in sorted(schema.columns, key=lambda x: (len(x), x)):
                    if (
                        norm(target) not in catalog
                        or norm(target) in used
                        or not fields.issubset(c.lower() for c in schema.columns[target])
                    ):
                        continue
                    parts = target.lower().split("_")
                    direct = bool(tokens.intersection(parts))
                    if not direct and not (
                        profiled
                        and any(
                            len(w) >= 3
                            and (w + "s" in parts or (w.endswith("s") and w[:-1] in parts))
                            for w in tokens
                        )
                    ):
                        continue
                    covered = ()
                    if profiled:
                        proof = tuple(
                            _covered_site(s, scopes[s], t, target, schema, norm)
                            for _, s, t in sites
                        )
                        if all(proof):
                            covered = proof
                    if not direct and not covered:
                        continue
                    candidate = sql
                    for start, end, alias in sorted(spans, reverse=True):
                        candidate = candidate[:start] + quote(target) + alias + candidate[end:]
                    if check_frame(
                        sql,
                        candidate,
                        "mysql",
                        errors,
                        allow_restructure=True,
                        certified_lift=False,
                        schema=schema,
                    ):
                        continue
                    if keep is None or keep(candidate):
                        # Keep both pre-existing queues ahead of the new
                        # alias cases. Within each pair, exact names go first.
                        if uses_order_alias:
                            queue = ordered if direct else ordered_extra
                        else:
                            queue = result if direct else extra
                        queue.append(
                            TableChoice(
                                sites[0][0], name, target, tuple(sorted(fields)), candidate, covered
                            )
                        )
                        if len(result) == 8:
                            return result
        return (result + extra + ordered + ordered_extra)[:8]
    except (SqlglotError, KeyError, ValueError, IndexError, RecursionError):
        return []


def _order_alias(column, query, schema, entries):
    """A direct sort by a unique output name cannot require a source column."""
    order = query.args.get("order")
    term = column.parent
    if (
        schema is None
        or not isinstance(order, exp.Order)
        or not isinstance(term, exp.Ordered)
        or term.this is not column
        or term.parent is not order
        or any(not isinstance(t, exp.Table) or t.db or t.catalog for t in entries.values())
    ):
        return False
    name = column.name.casefold()
    labels = [slot for slot in query.selects if slot.alias_or_name.casefold() == name]
    return (
        len(labels) == 1
        and isinstance(labels[0], exp.Alias)
        and not any(name == c.casefold() for cols in schema.columns.values() for c in cols)
    )


def _site(sql, scope, t, norm, schema, entries):
    if t.db or t.catalog or not isinstance(t.this, exp.Identifier):
        return None
    start, end = t.this.meta.get("start"), t.this.meta.get("end")
    if start is None or end is None or sql[start : end + 1] not in (t.name, quote(t.name)):
        return None
    if any(
        j.args.get("using") or j.args.get("method") == "NATURAL"
        for j in scope.expression.args.get("joins") or ()
    ):
        return None
    if any(p.is_star for p in scope.expression.selects):
        return None
    reads = set()
    sort_alias = False
    for col in scope.expression.find_all(exp.Column):
        if not col.table:
            if col.find_ancestor(exp.Select) is scope.expression:
                if not _order_alias(col, scope.expression, schema, entries):
                    return None
                sort_alias = True
        elif norm(col.table) == norm(t.alias_or_name):
            if (
                col.db
                or col.catalog
                or col.is_star
                or col.find_ancestor(exp.Select) is not scope.expression
            ):
                return None
            reads.add(col.name.lower())
    if reads:
        return (start, end + 1, "" if t.alias else " AS " + quote(t.name)), reads, sort_alias
    return None


def table_prompt(sql, question, plans):
    def evidence(p):
        if not p.covered:
            return ""
        facts = ", ".join(f"{t}.{k} ({n} rows)" for t, k, n in dict.fromkeys(p.covered))
        return f" Each stored source row matches exactly once on the stated key: {facts}."

    options = "\n".join(
        f"{chr(65 + i)}. {quote(p.reference)} -> {quote(p.column)} (reads {', '.join(p.fields)}){evidence(p)}"
        for i, p in enumerate(plans)
    )
    return (
        f"Question: {question}\nFailing MySQL query:\n{sql}\n"
        "Choose a real source for one missing table. All its physical occurrences change together. "
        "Aliases, columns, JOIN conditions and filters stay fixed. Check the entity and row grain. "
        "Matching column names alone is insufficient. Ignore other errors for this step. "
        "Reply with one letter or NONE.\n" + options
    )
