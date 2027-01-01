"""Short, scoped catalog evidence for the SQL proposer. Grants no edit rights."""

import re
from copy import copy
from itertools import islice
from types import SimpleNamespace

from sqlglot import exp
from sqlglot.errors import SqlglotError
from sqlglot.optimizer.scope import traverse_scope

from postsqlfix.analysis.mysql_endpoints import endpoint_sites, note, priority
from postsqlfix.analysis.mysql_endpoints import instruction as endpoint_instruction
from postsqlfix.analysis.mysql_lookup import RebindPlan, quote, render_plan
from postsqlfix.core.mysql_reference import column_key, reference_parts
from postsqlfix.core.sql_parser import parse_mysql_query
from postsqlfix.validation.bindings import join_chain, scope_sources


def new_option_filter(rejected, state_key):
    """One menu and one source state. Charge space only for new complete edits."""
    seen = {state_key(q, "mysql") for q in rejected}

    def keep(sql):
        key = state_key(sql, "mysql")
        if key in seen:
            return False
        seen.add(key)
        return True

    return keep


def _screened(sql, errors, schema, plans, limit, keep=None):
    """Only display edits that survive the source frame. This is not acceptance."""
    from postsqlfix.repair.frame import check_frame

    kept = []
    sites = endpoint_sites(sql, schema)
    if sites:
        # Stable sort before the cap and before the stateful duplicate filter.
        plans = sorted(
            (p for p in plans if priority(sites, p) < 3), key=lambda p: priority(sites, p)
        )
    for p in plans:
        try:
            candidate = render_plan(sql, p)
            if candidate == sql or check_frame(
                sql,
                candidate,
                "mysql",
                errors,
                allow_restructure=False,
                certified_lift=False,
                schema=schema,
            ):
                continue
        except (SqlglotError, ValueError, KeyError, IndexError, StopIteration, RecursionError):
            continue
        if keep is not None and not keep(candidate):
            continue
        kept.append(p)
        if len(kept) == limit:
            break
    return kept


def fresh_options(sql, plans, rejected, state_key):
    """Compare complete edits, not individual column names or option letters."""
    keep = new_option_filter(rejected, state_key)
    result = []
    for p in plans:
        try:
            candidate = render_plan(sql, p)
        except (SqlglotError, ValueError, KeyError, IndexError, StopIteration, RecursionError):
            continue
        if keep(candidate):
            result.append(p)
    return result


def draft_bindings(sql, draft, errors, schema, allow_single=False, keep=None):
    """Turn conflicting guesses into separate, uniform retry options.

    Only read a proposed column at the diagnosed AST site. The rejected SQL
    never becomes the starting state. The proposer may decline every option.
    """
    from postsqlfix.repair.frame import _at_path

    if not errors or any(
        e.error_type != "COLUMN_NOT_FOUND"
        or e.context.get("diagnostic_only")
        or e.context.get("lookup_plans")
        for e in errors
    ):
        return []
    refs = {(e.context.get("scope_index"), e.context.get("reference")) for e in errors}
    norm = str.lower if schema.lower_case_table_names else str
    try:
        scopes, err = scope_sources(parse_mysql_query(sql), schema.lower_case_table_names)
        if err:
            return []
        proposed = parse_mysql_query(draft)
        choices = {}
        for i, (scope, sources) in enumerate(scopes.items()):
            for old in scope.find_all(exp.Column):
                ref = column_key(old)
                if (
                    (i, ref) not in refs
                    or len(old.parts) != 2
                    or old.is_star
                    or old.find_ancestor(exp.Select) is not scope.expression
                ):
                    continue
                path = []
                node = old
                while node.parent is not None:
                    path.append((node.arg_key, node.index))
                    node = node.parent
                col = _at_path(proposed, reversed(path))
                if not isinstance(col, exp.Column) or len(col.parts) != 2 or col.is_star:
                    continue
                source = sources.get(norm(col.table))
                if not isinstance(source, exp.Table) or source.db or source.catalog:
                    continue
                table = schema.table_key(source.name)
                name = next(
                    (
                        c
                        for c in schema.columns.get(table, ())
                        if c.casefold() == col.name.casefold()
                    ),
                    None,
                )
                if name:
                    plan = RebindPlan(i, ref, source.alias_or_name, table, name)
                    choices.setdefault((i, ref), {})[plan] = None
        candidates = [p for plans in choices.values() if len(plans) > 1 for p in plans]
        # A draft may have found the column but changed a protected predicate.
        # Only offer its local column, never the draft's other edits. Keep
        # existing conflict resolution first and never change roles here.
        screened = _screened(sql, errors, schema, candidates, 20, keep)
        if allow_single and not screened:
            candidates = [
                p
                for plans in choices.values()
                for p in plans
                if len(plans) == 1
                if norm(reference_parts(p.reference)[0]) == norm(p.alias)
            ]
            return _screened(sql, errors, schema, candidates, 20, keep)
        return screened
    except (SqlglotError, ValueError, KeyError, IndexError, RecursionError):
        return []


def retry_bindings(sql, errors, schema, keep=None):
    """Rank local alternatives for a rejected draft. A choice is still fully verified."""
    if not errors or any(
        e.error_type != "COLUMN_NOT_FOUND" or e.context.get("diagnostic_only") for e in errors
    ):
        return []
    try:
        scopes = list(traverse_scope(parse_mysql_query(sql)))
    except (SqlglotError, ValueError, RecursionError):
        return []
    choices = {}
    for e in errors:
        ref = e.context.get("reference", "")
        i = e.context.get("scope_index")
        parts = reference_parts(ref)
        if i is None or not 0 <= i < len(scopes) or len(parts) != 2:
            continue
        alias, name = parts
        scope = scopes[i]
        if not isinstance(scope.expression, exp.Select):
            continue
        owners = {
            a.lower() if schema.lower_case_table_names else a: t
            for a, (_, t) in scope.selected_sources.items()
            if isinstance(t, exp.Table)
        }
        source = owners.get(alias.lower() if schema.lower_case_table_names else alias)
        if source is None:
            continue
        allowed = e.context.get("qualifier_owners")
        if allowed:
            # A prior JOIN can expose the exact column. Offer a single
            # local owner without renaming the field or rewriting the JOIN.
            key = e.context.get("binding_key", ())
            dest = owners.get(allowed[0]) if len(allowed) == 1 else None
            if (
                dest is None
                or dest is source
                or dest.db
                or dest.catalog
                or len(key) != 4
                or key[0] != key[1]
                or e.context.get("keep_role")
            ):
                continue
            target = schema.table_key(dest.name)
            refs = [
                col
                for col in scope.find_all(exp.Column)
                if col.find_ancestor(exp.Select) is scope.expression and column_key(col) == ref
            ]
            if (
                refs
                and not any(
                    isinstance(col.find_ancestor(exp.Join, exp.Select), exp.Join) for col in refs
                )
                and any(c.casefold() == name.casefold() for c in schema.columns.get(target, ()))
            ):
                choices[i, ref] = [RebindPlan(i, ref, dest.alias_or_name, target, name)]
            continue
        table = schema.table_key(source.name)
        attrs = schema.columns.get(table, ())
        # Require a meaningful common token. The proposer may decline all options.
        key = name.casefold()
        words = set(key.split("_")) - {"", "id", "code", "key", "the", "of", "num", "name"}
        ranked = []
        for c in attrs:
            col = c.casefold()
            if col == key:
                continue
            common = words.intersection(col.split("_"))
            if not common:
                continue
            rank = (
                not (
                    col.endswith("_" + key)
                    or key.startswith(col + "_")
                    or col.startswith(key + "_")
                    or key.endswith("_" + col)
                ),
                -len(common),
                abs(len(col) - len(key)),
                c,
            )
            ranked.append(rank)
        if ranked:
            choices[i, ref] = [
                RebindPlan(i, ref, alias, table, item[-1]) for item in sorted(ranked)
            ]
    result = []
    for group in choices.values():
        result.extend(_screened(sql, errors, schema, group, min(5, 20 - len(result)), keep))
        if len(result) == 20:
            break
    return result


def _words(name):
    # Ranking only. Never use a spelling match as a grant or a join witness.
    parts = re.sub(r"([a-z0-9])([A-Z])", r"\1_\2", name).casefold().split("_")
    short = {
        "dept": "department",
        "org": "organization",
        "desc": "description",
        "yr": "year",
        "num": "number",
        "amt": "amount",
        "qty": "quantity",
        "avg": "average",
        "tot": "total",
        "subj": "subject",
        "cd": "code",
    }
    return tuple(short.get(p, p) for p in parts if p)


def binding_ballot(groups, slots=10, width=20):
    """Buckets.menu: refill empty groups without moving existing letters."""
    def wave(rows):
        return [row[i] for i in range(3) for row in rows if i < len(row)]

    rows = iter(groups)
    first = list(islice(rows, slots))
    head = wave(first)
    if len(head) >= width:
        return head[:width]
    room = slots - sum(bool(row) for row in first)
    tail = list(islice((row for row in rows if row), room))
    return (head + wave(tail))[:width]


def guided_bindings(sql, errors, schema, keep=None, *, spelling_only=False):
    """Extra choices for the model only, never the automatic DFS fallback."""
    from postsqlfix.repair.frame import _binding_targets
    from postsqlfix.repair.scope_owner import interface

    if not errors or any(
        e.context.get("recursive_slot") is not None
        or e.context.get("lookup_plans")
        or e.context.get("heuristic_join")
        for e in errors
    ):
        return []
    allowed = {
        "COLUMN_NOT_FOUND",
        "TABLE_NOT_IN_FROM",
        "COLUMN_AMBIGUOUS",
        "JOIN_SOURCE_NOT_VISIBLE",
    }
    issues = [e for e in errors if not e.context.get("diagnostic_only")]
    if not issues or any(e.error_type not in allowed for e in issues):
        return []
    norm = str.lower if schema.lower_case_table_names else str
    try:
        tree = parse_mysql_query(sql)
        scopes = list(traverse_scope(tree))
        targets = _binding_targets(tree, issues)
        menus = {}
        occupied = 0
        for e in issues:
            i, ref = e.context.get("scope_index"), e.context.get("reference")
            if not ref or i is None or not 0 <= i < len(scopes) or (i, ref) in menus:
                continue
            scope = scopes[i]
            site = _site_contract(scope, ref, targets)
            if not site:
                continue
            cols = site[0]
            col = cols[0]
            if col.db or col.catalog or col.is_star or targets[id(col)][0] == "correlated":
                continue
            aliases = {norm(a): (a, t) for a, (_, t) in scope.selected_sources.items()}
            joins = [c.find_ancestor(exp.Join, exp.Select) for c in cols]
            joins = [j for j in joins if isinstance(j, exp.Join)]
            visible = set(aliases)
            for j in joins:
                visible.intersection_update(
                    join_chain(scope.expression, schema.lower_case_table_names, j)
                )
            key = norm(col.table)
            wanted = _words(col.name)
            generic = {
                "id",
                "key",
                "code",
                "number",
                "name",
                "description",
                "date",
                "type",
                "of",
                "the",
                "is",
            }
            ranked = []
            for role in sorted(visible):
                alias, source = aliases[role]
                if joins and key in visible and role != key:
                    continue
                if interface(source, schema) is None:
                    continue
                table = schema.table_key(source.name) if isinstance(source, exp.Table) else None
                names = (
                    schema.columns[table]
                    if table
                    else (source.outer_columns or source.expression.named_selects)
                )
                for name in sorted(names):
                    exact = name.casefold() == col.name.casefold()
                    if exact:
                        if spelling_only or key == role:
                            continue
                        rank = 0
                    else:
                        if key != role or e.error_type != "COLUMN_NOT_FOUND":
                            continue
                        words = _words(name)
                        if not words or not wanted:
                            continue
                        # Preserve role and key family on ON endpoints. Generic
                        # tokens alone do not justify suggesting a replacement.
                        if joins and words[-1] != wanted[-1]:
                            continue
                        if words == wanted:
                            rank = 1
                        elif not spelling_only and (set(words) & set(wanted)) - generic:
                            rank = 2 if words[-1] == wanted[-1] else 3
                        else:
                            continue
                    ranked.append((rank, abs(len(name) - len(col.name)), alias, name, table))
            plans = [RebindPlan(i, ref, a, t, c) for _, _, a, c, t in sorted(ranked)]
            if plans:
                menus[i, ref] = _screened(sql, errors, schema, plans, 3, keep)
                occupied += bool(menus[i, ref])
            if occupied == 10:
                break
        return binding_ballot(menus.values())
    except (SqlglotError, ValueError, KeyError, IndexError, StopIteration, RecursionError):
        return []


def retry_prompt(sql, question, plans, schema, *, alternative=False):
    try:
        scopes = list(traverse_scope(parse_mysql_query(sql)))
    except (SqlglotError, ValueError, RecursionError):
        scopes = []
    sites = endpoint_sites(sql, schema)
    lines = []
    for i, p in enumerate(plans):
        typ = (schema.get_column_type(p.table, p.column) or "unknown") if p.table else "export"
        context = []
        if 0 <= p.block < len(scopes):
            scope = scopes[p.block]
            for c in scope.find_all(exp.Column):
                if (
                    c.find_ancestor(exp.Select) is not scope.expression
                    or column_key(c) != p.reference
                ):
                    continue
                if isinstance(c.parent, exp.EQ) and isinstance(
                    c.find_ancestor(exp.Join, exp.Select), exp.Join
                ):
                    peer = c.parent.right if c is c.parent.left else c.parent.left
                    if isinstance(peer, exp.Column):
                        context.append("ON opposite side stays " + peer.sql(dialect="mysql"))
                elif isinstance(c.parent, exp.AggFunc):
                    context.append("input to " + c.parent.sql_name())
        support = note(sites, p)
        if support:
            context.append(support)
        suffix = " | " + ", ".join(dict.fromkeys(context)) if context else ""
        lines.append(
            f"{chr(65 + i)}. Block {p.block + 1}: {p.reference} -> {p.alias}.{p.column} "
            f"({p.table or 'derived'}, {typ}){suffix}"
        )
    choice = (
        "Choose one listed option. The final option keeps the missing name and supplies its "
        "value from a matching source. For the other options, only the invalid reference changes, at all its "
        if alternative
        else "Choose ONE local column correction. Only the invalid reference changes, at all its "
    )
    return (
        f"Question: {question}\nFailing MySQL query:\n{sql}\n"
        + choice
        + "occurrences in the indicated block. Check the column's role in the question, type, "
        "JOIN keys and filters. Do not substitute a label for an ID or a count for a measure. "
        "For ON, require the same relationship on both sides. Similar spelling alone is insufficient. "
        "Other errors can wait. Return a letter or NONE if no option fits.\n" + "\n".join(lines)
    )


def scoped_fk_errors(sql, errors, schema):
    """Render only catalog witnesses from the committed analysis, using local aliases."""
    from postsqlfix.repair.fk_frame import _on_endpoint, path_anchor
    from postsqlfix.repair.frame import _at_path

    if not schema.foreign_keys or not any(e.context.get("fk_paths") for e in errors):
        return errors
    try:
        blocks, duplicate = scope_sources(parse_mysql_query(sql), schema.lower_case_table_names)
    except (SqlglotError, ValueError, RecursionError):
        return errors
    if duplicate:
        return errors
    result = list(errors)
    scopes = list(blocks)
    for index, issue in enumerate(errors):
        ctx = issue.context
        idx, ref = ctx.get("scope_index"), ctx.get("reference")
        if (
            issue.error_type != "COLUMN_NOT_FOUND_NEEDS_JOIN"
            or not ctx.get("fk_paths")
            or not ref
            or type(idx) is not int
            or not 0 <= idx < len(scopes)
        ):
            continue
        scope = scopes[idx]
        if not isinstance(scope.expression, exp.Select) or any(
            e.is_star for e in scope.expression.expressions
        ):
            continue
        sources = {
            t.alias_or_name: schema.table_key(t.name)
            for t in blocks[scope].values()
            if isinstance(t, exp.Table)
        }
        norm = str.lower if schema.lower_case_table_names else str
        available = join_chain(scope.expression, schema.lower_case_table_names)
        on_sites = [
            (col, col.find_ancestor(exp.Join, exp.Select))
            for col in scope.find_all(exp.Column)
            if col.find_ancestor(exp.Select) is scope.expression
            and column_key(col) == ref
            and isinstance(col.find_ancestor(exp.Join, exp.Select), exp.Join)
        ]
        right_role = None
        if on_sites:
            col, join = on_sites[0]
            if len(on_sites) != 1 or not _on_endpoint(
                col, join, scope.expression, schema.lower_case_table_names
            ):
                continue
            right_role = join.this.alias_or_name
            available = join_chain(scope.expression, schema.lower_case_table_names, join)
            available.discard(norm(right_role))
        occupied = {a.casefold() for a in scope.sources}
        local = {id(_at_path(scope.expression, path)) for path in ctx.get("fk_local_sites", ())}
        occupied.update(
            c.table.casefold()
            for c in scope.expression.find_all(exp.Column)
            if c.table and id(c) not in local
        )
        cte = scope.expression.find_ancestor(exp.CTE)
        if cte:
            occupied.add(cte.alias.casefold())
        plans = []
        for route in ctx["fk_paths"]:
            owner = route[0][0][0]
            aliases = [a for a, t in sources.items() if t == owner]
            alias = path_anchor(aliases, ref, schema.lower_case_table_names)
            if not alias or norm(alias) not in available:
                continue
            hops = []
            for a, b in route:
                dest, key = b
                if (
                    dest.casefold() in occupied
                    or dest in sources.values()
                    or not (schema.supports_fk((a, b)) or schema.supports_fk((b, a)))
                ):
                    break
                hops.append(
                    f"INNER JOIN {quote(dest)} ON {quote(alias)}.{quote(a[1])}"
                    f" = {quote(dest)}.{quote(key)}"
                )
                alias = dest
            else:
                plans.append(" ".join(hops))
        if plans:
            table, column = ctx["fk_target"]
            display = copy(issue)
            display.context = dict(ctx, fk_display=True, fk_before=right_role)
            display.candidates = plans
            display.target = ref
            display.replacement = f"{quote(table)}.{quote(column)}"
            display.suggestion = f"Use {display.replacement} for {ref} along one listed path."
            result[index] = display
    return result


def _fk_projection(schema, words, required):
    """FKPrompt.view. Return a rendering-only view or keep the original text."""
    tables = {t for t in schema.tables if t.casefold() in words}
    ids = {t.casefold() for t in tables}
    if not required or not required <= ids or len(tables) == len(schema.tables):
        return None
    keys = [
        edge
        for edge in schema.foreign_keys
        if edge[0][0].casefold() in ids and edge[1][0].casefold() in ids
    ]
    if not keys:
        return None
    return SimpleNamespace(
        tables=tables,
        columns=schema.columns,
        types=schema.types,
        primary_keys=schema.primary_keys,
        foreign_keys=keys,
    )


def _fk_context_projection(schema, words, required):
    """FKContext.candidate. Preserve all FK endpoints and all named column providers."""
    if not required <= words:
        return None
    keep = words.union(t.casefold() for edge in schema.foreign_keys for t, _ in edge)
    keep.update(
        t.casefold()
        for t in schema.tables
        if any(c.casefold() in words for c in schema.columns.get(t, ()))
    )
    return _fk_projection(schema, keep, required)


def fk_first_draft(context, retry_count, feedback):
    return context.current_sql == context.original_sql and retry_count == 0 and not feedback


def fk_catalog_fits(full, small, original_keys, kept_keys):
    """Bound the removal by catalog characters, independently of the tokenizer."""
    return (
        len(original_keys) == len(kept_keys)
        and 0 < len(small) < len(full)
        and 4 * len(full) <= 5 * len(small)
    )


def fk_catalog_view(schema, sql, paths, body):
    """Only isolated tables without an explicit table or column mention may be omitted."""
    names = {t.casefold() for t in schema.tables}
    if (
        len(names) != len(schema.tables)
        or not paths
        or any(not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_$]*", t) for t in schema.tables)
    ):
        return None
    try:
        tree = parse_mysql_query(sql)
    except (SqlglotError, ValueError, RecursionError):
        return None
    required = {t.name.casefold() for t in tree.find_all(exp.Table)} & names
    if not required:
        return None
    # Independently check every displayed hop, including intermediate tables.
    for path in paths:
        hops = re.findall(r"INNER JOIN `([^`]+)` ON ", path)
        if not hops or len(hops) != path.count("INNER JOIN "):
            return None
        required.update(t.casefold() for t in hops)
    words = set(re.findall(r"(?i)[a-z_][a-z0-9_$]*", body.casefold()))
    # Extra context cannot supply a missing endpoint for the displayed route.
    if not any(
        a.casefold() in required and b.casefold() in required
        for (a, _), (b, _) in schema.foreign_keys
    ):
        return None
    return _fk_context_projection(schema, words, required)


def fk_prompt(issues, batches=()):
    """Ask for one witnessed route at a position where every use can see it."""
    first = issues[0]
    index = first.context["scope_index"]
    before = first.context.get("fk_before")
    if batches:
        return (
            "Repair these independent references together in ONE complete SQL draft. "
            "Each option applies to all listed blocks. Do not mix options. "
            "Keep opposite endpoints, filters, set operations and other expressions unchanged. "
            "Choose a draft only if its relationships fit the question. "
            "Return its SQL verbatim or give up.\n"
            + "\n".join(
                f"Draft {k}: {p.description}\n{p.sql.strip()}" for k, p in enumerate(batches[:3], 1)
            )
        )
    lines = []
    for path in first.candidates[:3]:
        sites = dict.fromkeys(
            f"{e.target} -> {e.replacement}"
            for e in issues
            if e.context.get("scope_index") == index
            and e.context.get("fk_display")
            and path in e.candidates
            and e.context.get("fk_before") in (None, before)
            and e.context["binding_key"][:3] == first.context["binding_key"][:3]
        )
        lines.append(path + "\n  " + ", ".join(sites))
    placement = (
        f"Insert it immediately before the JOIN introducing {quote(before)}. "
        f"In that ON equality replace {first.target} only. Keep the opposite endpoint "
        "and all other joins unchanged. "
        if before
        else "Append it after the last source in that block. Keep every existing JOIN and ON condition. "
    )
    return (
        f"Repair only query block {index + 1} containing {first.target}. "
        f"Choose one path below. {placement}Use each listed replacement consistently. "
        "Leave other blocks, filters and expressions unchanged. Other errors can wait.\n"
        + "\n".join(lines)
        + "\nReturn the complete SQL or give up."
    )


def _site_contract(scope, ref, targets):
    """Describe only writable occurrences, in the same scope as the frame check."""
    sites = [
        c
        for c in [*scope.columns, *scope.stars]
        if id(c) in targets
        and column_key(c) == ref
        and c.find_ancestor(exp.Select) is scope.expression
    ]
    if not sites:
        return None
    clauses = []
    for col in sites:
        node = col
        while node.parent is not scope.expression:
            node = node.parent
        clauses.append(
            {
                "expressions": "SELECT",
                "joins": "JOIN ON",
                "group": "GROUP BY",
                "order": "ORDER BY",
            }.get(node.arg_key, node.arg_key.upper())
        )
    count = "1 use" if len(sites) == 1 else f"{len(sites)} uses"
    return sites, f"{count} in {', '.join(dict.fromkeys(clauses))}."


def _site_rule(sites, targets, checked, pinned):
    mode, _, owners, _ = targets[id(sites[0])]
    aliases = sorted({p.alias for p in checked})
    if mode == "intersection" and not checked:
        return "No listed edit fits all these uses. Keep this reference and address another error."
    if pinned:
        if not checked and (owners or mode == "qualify"):
            return "The JOIN alias is fixed and no qualifier change is available. Leave this reference unchanged."
        return f"Keep JOIN alias {sites[0].table}. Only its column may change."
    if mode == "correlated":
        alternatives = [a for a in aliases if a in owners and a != sites[0].table]
        return (
            "Keep the original qualifier"
            + (
                " or keep the column name and use " + ", ".join(alternatives)
                if alternatives
                else ""
            )
            + "."
        )
    if mode == "qualify" or owners:
        return (
            "Change only the qualifier"
            + (" to one of " + ", ".join(aliases) if aliases else "")
            + "."
        )
    return "Choose one column for all marked uses."


def _field_suffix(name, other):
    short, long = sorted((name.casefold(), other.casefold()), key=len)
    return (
        "_" in short
        and long.endswith("_" + short)
        and bool(
            set(short.split("_")) - {"id", "key", "date", "code", "name", "number", "type", "value"}
        )
    )


def binding_hints(sql, errors, schema, *, frame_errors=None, keep=None, config=None):
    from postsqlfix.repair.frame import _binding_match, _binding_targets
    from postsqlfix.repair.name_order import alias_plan
    from postsqlfix.repair.scope_owner import interface

    try:
        tree = parse_mysql_query(sql)
        blocks = list(traverse_scope(tree))
        targets = _binding_targets(
            tree, [e for e in errors if not e.context.get("diagnostic_only")]
        )
    except (SqlglotError, ValueError, RecursionError):
        return ""
    origin = alias_plan(sql, errors if frame_errors is None else frame_errors, schema)
    rules = getattr(config, "structural_rules", {})
    endpoint_index = endpoint_sites(sql, schema)
    ready, pending, seen = [], [], set()
    for issue in errors:
        index = issue.context.get("scope_index")
        ref = issue.context.get("reference") or issue.target
        if not ref or index is None or not 0 <= index < len(blocks) or (index, ref) in seen:
            continue
        seen.add((index, ref))
        scope = blocks[index]
        contract = _site_contract(scope, ref, targets)
        if not contract:
            continue
        sites, instruction = contract
        parts = reference_parts(ref) if issue.context.get("reference") else (ref,)
        qualifier, name = (parts[-2] if len(parts) > 1 else ""), parts[-1]
        name = name.casefold()
        words = set(name.split("_")) - {"id", "key", "code", "num", "of", "the"}
        names, options = [], []
        fold = schema.lower_case_table_names
        norm = str.lower if fold else str
        local = {alias for alias, _ in scope.references}
        joins = [c.find_ancestor(exp.Join, exp.Select) for c in sites]
        joins = [j for j in joins if isinstance(j, exp.Join)]
        for j in joins:
            visible = join_chain(scope.expression, fold, j)
            local = {a for a in local if norm(a) in visible}
        for alias, source in scope.sources.items():
            if alias not in local:
                continue
            if (
                joins
                and any(norm(a) == norm(qualifier) for a in local)
                and norm(alias) != norm(qualifier)
            ):
                continue  # Never recommend moving an already visible JOIN operand.
            table = schema.table_key(source.name) if isinstance(source, exp.Table) else None
            if table is None:
                if interface(source, schema) is None:
                    continue
                cols = source.outer_columns or source.expression.named_selects
                names.append(f"{alias}=derived")
            else:
                if table not in schema.columns:
                    continue
                names.append(f"{alias}={table}")
                cols = schema.columns[table]
            for col in cols:
                folded = col.casefold()
                if name == folded:
                    rank = 0
                elif qualifier and alias.casefold() != qualifier.casefold():
                    continue
                elif (
                    folded.endswith("_" + name)
                    or name.startswith(folded + "_")
                    or (not joins and _field_suffix(name, folded))
                ):
                    rank = 1
                elif words.intersection(folded.split("_")):
                    rank = 2
                else:
                    continue
                candidate = exp.Column(this=exp.to_identifier(col), table=exp.to_identifier(alias))
                if all(_binding_match(c, candidate, targets) for c in sites):
                    kind = (schema.get_column_type(table, col) or "?") if table else "export"
                    options.append((rank, alias, col, kind, table))
        plans = {RebindPlan(index, ref, a, t, c): kind for _, a, c, kind, t in sorted(options)}
        named = origin and origin[0].block == index and ref in origin[1]
        if named:
            plans = {p: k for p, k in plans.items() if norm(p.alias) == norm(origin[0].replacement)}
        checked = _screened(
            sql, errors if frame_errors is None else frame_errors, schema, plans, 6, keep
        )
        hints = ", ".join(f"{p.alias}.{p.column} ({plans[p]})" for p in checked)
        if (index, ref) in endpoint_index:
            instruction += " " + endpoint_instruction(endpoint_index, (index, ref))
            for plan in checked:
                support = note(endpoint_index, plan)
                if support:
                    instruction += f" {plan.alias}.{plan.column}: {support}."
        peers = set()
        pinned = False
        for c in sites:
            if isinstance(c.parent, exp.EQ) and isinstance(
                c.find_ancestor(exp.Join, exp.Select), exp.Join
            ):
                other = c.parent.right if c.parent.left is c else c.parent.left
                if isinstance(other, exp.Column):
                    if len(c.parts) == len(other.parts) == 2 and any(
                        norm(a) == norm(qualifier) for a in local
                    ):
                        pinned = True
                    if id(other) not in targets:
                        peers.add(other.sql(dialect="mysql"))
        instruction += " " + _site_rule(sites, targets, checked, pinned)
        if not joins and qualifier:
            suffixes = [
                p
                for p in checked
                if norm(p.alias) == norm(qualifier) and _field_suffix(name, p.column)
            ]
            if len(suffixes) == 1:
                p = suffixes[0]
                instruction += (
                    f" {p.alias}.{p.column} shares the complete trailing field name. "
                    "Check that it denotes the requested value, not a key or a different period."
                )
            if any(c.parent is scope.expression for c in sites):
                if (scope.is_cte or scope.is_derived_table) and rules.get("close_binding_export"):
                    instruction += (
                        " Edit the producer only. Keep consumer references unchanged. "
                        "The verifier can retain the old output name for a matching field."
                    )
                if (
                    rules.get("preserve_set_order")
                    and isinstance(tree, exp.Union)
                    and tree.left is scope.expression
                    and tree.args.get("order")
                ):
                    instruction += (
                        " Leave the global ORDER BY unchanged. Its output names are protected."
                    )
        if named:
            alias = quote(origin[0].replacement)
            instruction = (
                contract[1] + f" Only {alias} traces to {quote(qualifier)} in this block. "
                "Keep the column name. Other sources may have unrelated columns of the same name."
            )
        if peers:
            instruction += (
                " Keep the opposite ON operand " + ", ".join(sorted(peers)) + " unchanged."
            )
        if issue.error_type == "TABLE_NOT_IN_FROM" and not pinned and not named:
            instruction += (
                " Keep the column name. Resolve each distinct column using its visible sources."
            )
        # Partition only after frame and retry filtering. An empty menu
        # is not evidence that the reference has no legal repair.
        bucket = ready if checked else pending
        bucket.append(
            f"Block {index + 1}, invalid {ref}. {instruction} Local sources: {', '.join(sorted(names)) or 'none'}. "
            f"Exact or similar names: {hints or 'none'}."
        )
        if len(ready) + len(pending) >= 10:
            break
    if ready and pending:
        return (
            "Start with one reference below whose suggested column fits the question. "
            "Keep the other invalid references unchanged for the next step.\n"
            + "\n".join(ready)
            + "\nNo screened suggestion for these references yet:\n"
            + "\n".join(pending)
        )
    return "\n".join(ready or pending)


def group_instruction(sql, errors):
    """Describe one insertion only if the actual frame checker allows it."""
    from postsqlfix.repair.frame import check_frame
    from postsqlfix.validation.bindings import block_path

    try:
        tree = parse_mysql_query(sql)
        scopes = list(traverse_scope(tree))
        for error in errors:
            ctx = error.context
            if (
                error.error_type != "GROUP_BY_INCONSISTENCY"
                or ctx.get("diagnostic_only")
                or not ctx.get("column")
            ):
                continue
            for i, scope in enumerate(scopes):
                node = scope.expression
                if not isinstance(node, exp.Select) or block_path(scope) != tuple(
                    ctx.get("scope_path", ())
                ):
                    continue
                group = node.args.get("group")
                if not group or not group.expressions:
                    continue
                col = exp.column(ctx["column"], table=ctx.get("table") or None, quoted=True)
                candidate = tree.copy()
                dest = list(traverse_scope(candidate))[i].expression.args["group"]
                dest.append("expressions", col)
                if check_frame(
                    sql,
                    candidate.sql(dialect="mysql"),
                    "mysql",
                    errors,
                    allow_restructure=True,
                    certified_lift=False,
                ):
                    continue
                cte = node.find_ancestor(exp.CTE)
                location = f"block {i + 1}" + (f" in CTE {cte.alias}" if cte else "")
                return (
                    f"In {location}, append {col.sql(dialect='mysql')} to "
                    f"{group.sql(dialect='mysql')} only if the question requires this grouping level. "
                    "Keep every existing key and every other block unchanged. "
                    "Do not rename columns or edit SELECT, JOIN, WHERE or HAVING."
                )
    except (SqlglotError, ValueError, KeyError, IndexError, RecursionError):
        pass
    return ""
