"""Rebuild a single, dependency-closed plan from the committed SQLite source."""

from collections import defaultdict

from sqlglot import exp
from sqlglot.errors import SqlglotError

from postsqlfix.core.cqs import sqlite_name
from postsqlfix.repair.local_patch import LocalPatch
from postsqlfix.repair.dialects.sqlite.edits import Script, plain_column, require, single, unique
from postsqlfix.repair.dialects.sqlite.paths import bridge, extend
from postsqlfix.repair.dialects.sqlite.scopes import resolve_missing, tie_output
from postsqlfix.repair.dialects.sqlite.fields import spelling
from postsqlfix.repair.dialects.sqlite.witness import inverse_key, missing_source
from postsqlfix.repair.structural_frame import _sites, at_path
from postsqlfix.repair.scoped_roles import sources


def _reported_names(tree, anchored, schema):
    """Spellings of the same unresolved leaf. Never grant another site."""
    roles = sources(tree, schema)
    names = set()
    for _, _, kind, c in _sites(tree, anchored, sqlite_name):
        if kind not in ("COLUMN_NOT_FOUND", "COLUMN_NOT_FOUND_NEEDS_JOIN") or not plain_column(c):
            continue
        name = sqlite_name(c.name)
        if not c.table:
            names.add(name)
            continue
        qualifier = sqlite_name(c.table)
        names.add(qualifier + "." + name)
        # A table name is not a role identity in a self-join.
        providers = [r for r in roles if sqlite_name(r.name) == qualifier]
        if len(providers) == 1:
            table = sqlite_name(providers[0].table)
            if sum(sqlite_name(r.table) == table for r in roles) == 1 and not any(
                sqlite_name(r.name) == table and r != providers[0] for r in roles
            ):
                names.add(table + "." + name)
    return names


def _redundant_order(tree, anchored, report, rules):
    """An unlocated ORDER BY diagnostic cannot create a writable position."""
    if not (
        rules.get("addressed_order_source")
        and report.error_type == "TABLE_NOT_IN_FROM"
        and getattr(report, "component", None) == "ORDER_BY"
        and report.target == "FROM"
        and getattr(report, "replacement", None)
        and isinstance(tree, exp.Select)
        and tree.args.get("order") is not None
    ):
        return False
    return any(
        kind == "TABLE_NOT_IN_FROM"
        and plain_column(col)
        and col.table
        and sqlite_name(col.table) == sqlite_name(report.replacement)
        and col.find_ancestor(exp.Order) is tree.args["order"]
        and col.find_ancestor(exp.Select) is tree
        for _, _, kind, col in _sites(tree, anchored, sqlite_name)
    )


def joint_patch(sql, errors, schema, rules, choose=unique):
    active = [e for e in errors if e.error_type != "DIVISION_BY_ZERO_RISK"]
    if (
        rules.get("missing_key_source")
        and len(active) == 1
        and active[0].error_type == "TABLE_NOT_FOUND"
    ):
        return missing_source(sql, active[0], schema)
    if not schema or not active or any(e.context.get("diagnostic_only") for e in active):
        return None
    try:
        tree = single(sql)
        script = Script(sql, tree)
        if any(not e.context.get("edit_sites") for e in active):
            # Separate binder and ORDER BY reports can describe the same
            # read. A label without an address cannot create a new site.
            require(len(list(tree.find_all(exp.Select))) == 1)
            bound = [e for e in active if e.context.get("edit_sites")]
            names = _reported_names(tree, bound, schema)
            require(
                bound
                and all(
                    (
                        e.error_type == "COLUMN_NOT_FOUND"
                        and e.target
                        and sqlite_name(e.target) in names
                    )
                    or _redundant_order(tree, bound, e, rules)
                    for e in active
                    if not e.context.get("edit_sites")
                )
            )
            active = bound
        refs = list(_sites(tree, active, sqlite_name))
        require(len(refs) == sum(len(e.context["edit_sites"]) for e in active))
        require(all(plain_column(c) for _, _, _, c in refs))
        sites = {path: c for path, _, _, c in refs}
        kinds = {kind for _, _, kind, _ in refs}
        if (
            kinds == {"COLUMN_NOT_FOUND"}
            and rules.get("hyphenated_fields")
            and any(isinstance(c.parent, exp.Sub) for c in sites.values())
        ):
            from .fields import hyphenated

            hyphenated(script, tree, sites.values(), schema)
            action = "delimited_field"
        elif (
            kinds <= {"COLUMN_NOT_FOUND", "COLUMN_NOT_FOUND_NEEDS_JOIN"}
            and rules.get("linked_spelling")
            and spelling(script, tree, list(sites.values()), schema)
        ):
            action = "linked_spelling"
        elif (
            tree.ctes
            and kinds <= {"COLUMN_NOT_FOUND", "COLUMN_NOT_FOUND_NEEDS_JOIN"}
            and rules.get("physical_cte_lookup")
            and all(c.find_ancestor(exp.CTE) is not None for c in sites.values())
            and (
                kinds != {"COLUMN_NOT_FOUND"}
                or not all(c.table for c in sites.values())
                or (
                    rules.get("sibling_bindings")
                    and rules.get("shared_key_repair")
                    and all(
                        isinstance(c.parent, exp.EQ) and isinstance(c.parent.parent, exp.Join)
                        for c in sites.values()
                    )
                )
            )
        ):
            from .completion import cte_bindings

            action = cte_bindings(script, tree, sites.values(), schema, rules)
        elif kinds == {"COLUMN_AMBIGUOUS"} and rules.get("linked_output"):
            tie_output(script, tree, list(sites.values()), schema)
            action = "linked_output"
        elif (
            rules.get("inverse_key_image")
            and kinds == {"COLUMN_NOT_FOUND"}
            and len(sites) == 1
            and next(iter(sites.values())).find_ancestor(exp.Join)
            and len(list(tree.find_all(exp.Select))) == 1
        ):
            inverse_key(script, tree, next(iter(sites.values())), schema)
            action = "inverse_key"
        elif (
            kinds == {"COLUMN_NOT_FOUND"}
            and rules.get("scope_export")
            and len(list(tree.find_all(exp.Select))) > 1
            and all(c.table for c in sites.values())
        ):
            resolve_missing(
                script, tree, list(sites.values()), schema, grouped=rules.get("grouped_key_export")
            )
            action = "scoped_binding"
        elif (
            kinds <= {"COLUMN_NOT_FOUND_NEEDS_JOIN", "COLUMN_NOT_FOUND"}
            or kinds == {"TABLE_NOT_IN_FROM"}
        ) and rules.get("joint_paths"):
            blocks = defaultdict(dict)
            require(not tree.find(exp.CTE))
            for path, scope, _, col in refs:
                blocks[scope][path] = col
            # A route never crosses a query boundary. Separate arms of
            # a set operator may each require a different, local path.
            limit = rules["max_join_hops"]
            require(type(limit) is int and 1 <= limit <= 3)
            for scope, uses in blocks.items():
                block = at_path(tree, scope)
                require(isinstance(block, exp.Select))
                if any(c.find_ancestor(exp.Join, exp.Select) is not block for c in uses.values()):
                    bridge(
                        script,
                        block,
                        uses.values(),
                        schema,
                        limit,
                        choose,
                        scoped=rules.get("scoped_join_bridge"),
                        payload=rules.get("bridge_payload"),
                    )
                else:
                    extend(
                        script,
                        block,
                        uses.values(),
                        schema,
                        limit,
                        choose,
                        absent=kinds == {"TABLE_NOT_IN_FROM"},
                        bundle=rules.get("lookup_bundle"),
                        variants=rules.get("catalog_field_aliases"),
                        output_spelling=rules.get("linked_output_spelling"),
                        normalized=rules.get("linked_field_spelling"),
                        bound_below=(
                            {id(c) for c in sites.values()}
                            if rules.get("coordinated_reads")
                            else ()
                        ),
                    )
            action = "joint_path"
        else:
            return None
        return LocalPatch(sql, script.finish(), action, 0, "", "")
    except (SqlglotError, ValueError, KeyError, IndexError, RecursionError):
        return None


def path_menu(sql, errors, schema, rules):
    """One tie in one block. Recompute each candidate from scratch."""
    if not rules.get("path_menu") or not rules.get("joint_paths"):
        return ()
    options = []

    def select(paths):
        if len(paths) == 1:
            return paths[0]
        require(not options or options == paths)
        if not options:
            options.extend(paths)
        return paths[0]

    derive = joint_patch
    offered = derive(sql, errors, schema, rules, select)
    if (
        not offered
        and not options
        and rules.get("reuse_path_menu")
        and rules.get("shared_key_repair")
    ):
        from .coordinated import endpoint

        derive = endpoint
        offered = derive(sql, errors, schema, rules, select)
    if not options and offered and not derive(sql, errors, schema, rules):
        return (offered,)
    menu = []
    for path in options:

        def choose(paths, selected=path):
            if len(paths) == 1:
                return paths[0]
            require(paths == options)
            return selected

        patch = derive(sql, errors, schema, rules, choose)
        if not patch:
            return ()
        menu.append(patch)
    return tuple(menu)
