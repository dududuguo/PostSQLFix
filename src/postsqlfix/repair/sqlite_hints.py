"""Prompt evidence for one SQLite SELECT. Does not authorize or apply edits."""

from sqlglot import exp, parse
from sqlglot.errors import SqlglotError

from postsqlfix.validation.bindings import join_chain, scope_sources


def _quote(name):
    return '"' + name.replace('"', '""') + '"'


def _uses(tree, role, column=None):
    result = []
    for c in tree.find_all(exp.Column):
        if c.table.lower() != role.lower() or (column and c.name.lower() != column.lower()):
            continue
        if len(c.parts) != 2 or c.is_star or c.find_ancestor(exp.Join):
            return []
        node = c
        while node.parent is not tree:
            node = node.parent
        result.append(
            (
                c,
                {"expressions": "SELECT", "group": "GROUP BY", "order": "ORDER BY"}.get(
                    node.arg_key, node.arg_key.upper()
                ),
            )
        )
    return result


def reference_instruction(error):
    """FROM diagnostics store the anchor table in target, not the missing column."""
    paths = list(dict.fromkeys(p for p in (error.candidates or ()) if p))
    options = "\n".join(f"{i}. {path}" for i, path in enumerate(paths[:4], 1))
    return (
        f"Unresolved references: {error.message}\n"
        + (f"Candidate JOIN paths (catalog names):\n{options}\n" if options else "")
        + "Check the catalog and question. Use the matching path in the affected SELECT block. "
        "Replace table names in the path with their visible aliases. Reuse existing tables. "
        "Qualify the missing column with its actual source. If an ON condition uses a missing "
        "key, connect its two tables through the bridge using both keys. Keep valid JOINs, "
        "filters, aggregates and output columns. Return the complete corrected SQL or give up."
    )


def join_instruction(sql, errors, schema):
    """Describe exact same-name columns reachable via declared single-column FKs."""
    if (
        not errors
        or not schema.single_column_fks
        or any(
            e.error_type
            not in {"TABLE_NOT_IN_FROM", "COLUMN_NOT_FOUND_NEEDS_JOIN", "COLUMN_NOT_FOUND"}
            for e in errors
        )
    ):
        return ""
    try:
        trees = parse(sql, read="sqlite")
        if len(trees) != 1 or not isinstance(trees[0], exp.Select):
            return ""
        tree = trees[0]
        blocks, bad = scope_sources(tree, 1)
        if (
            bad
            or len(blocks) != 1
            or tree.ctes
            or any(x.is_star for x in tree.expressions)
            or any(
                j.args.get("using") or j.args.get("method") for j in tree.args.get("joins") or ()
            )
        ):
            return ""
        sources = next(iter(blocks.values()))
        if any(not isinstance(t, exp.Table) or t.db or t.catalog for t in sources.values()):
            return ""
        visible = join_chain(tree, True)
        names = {t.lower(): t for t in schema.columns}
        if len(names) != len(schema.columns):
            return ""
        local = {a: names.get(t.name.lower()) for a, t in sources.items()}
        if None in local.values():
            return ""
        candidates = {}
        for e in errors:
            if not e.target or e.context.get("diagnostic_only"):
                continue
            parts = e.target.split(".")
            absent = e.error_type == "TABLE_NOT_IN_FROM"
            if len(parts) != (1 if absent else 2):
                continue
            role = parts[0].lower()
            if absent == (role in local):
                continue
            uses = _uses(tree, role, None if absent else parts[1])
            if not uses:
                continue
            if not absent and any(
                c.lower() == parts[1].lower() for t in local.values() for c in schema.columns[t]
            ):
                continue
            for edge in schema.single_column_fks:
                if not schema.supports_fk(edge):
                    continue
                for (src, x), (dest, y) in (edge, edge[::-1]):
                    if (
                        dest in local.values()
                        or dest.lower() in local
                        or dest not in schema.columns
                    ):
                        continue
                    if absent and dest.lower() != role:
                        continue
                    attrs = {c.lower(): c for c in schema.columns[dest]}
                    if any(c.name.lower() not in attrs for c, _ in uses):
                        continue
                    # A new source must neither capture a bare name nor bind an
                    # unrelated unresolved qualifier elsewhere in this query.
                    if any(
                        (not c.table and c.name.lower() in attrs)
                        or (not absent and c.table.lower() == dest.lower())
                        for c in tree.find_all(exp.Column)
                    ):
                        continue
                    anchors = [a for a, t in local.items() if t == src and a in visible]
                    if len(anchors) != 1:
                        continue
                    a = sources[anchors[0]].alias_or_name
                    clause = (
                        f"INNER JOIN {_quote(dest)} ON {_quote(a)}.{_quote(x)}"
                        f" = {_quote(dest)}.{_quote(y)}"
                    )
                    steps = candidates.setdefault(clause, set())
                    for c, place in uses:
                        if absent:
                            steps.add(f"Keep {c.sql(dialect='sqlite')} in {place}")
                        else:
                            old = c.sql(dialect="sqlite")
                            new = f"{_quote(dest)}.{_quote(attrs[c.name.lower()])}"
                            instruction = f"In {place} replace {old} with {new}"
                            predicate = c.parent
                            if (
                                isinstance(predicate, exp.Binary)
                                and predicate.this is c
                                and isinstance(predicate.expression, exp.Literal)
                            ):
                                example = predicate.copy()
                                example.set(
                                    "this", exp.column(attrs[c.name.lower()], dest, quoted=True)
                                )
                                instruction += f". Use {example.sql(dialect='sqlite')}"
                            steps.add(instruction)
        if not candidates or len(candidates) > 4:
            return ""
        options = [
            f"{i}. {join}\n   " + ". ".join(sorted(steps)) + "."
            for i, (join, steps) in enumerate(sorted(candidates.items()), 1)
        ]
        return (
            "Choose one listed relationship only if it fits the question and the intended row counts. "
            "Insert the JOIN at the end of FROM, before any filtering or grouping. "
            "Use the aliases exactly as shown. Keep all existing JOINs and ON conditions. "
            "Apply only its listed edits at every matching occurrence. Preserve filters, literals, "
            "aggregates, output aliases and all other expressions. Other errors can wait.\n"
            + "\n".join(options)
        )
    except (SqlglotError, ValueError, KeyError, IndexError, RecursionError):
        return ""
