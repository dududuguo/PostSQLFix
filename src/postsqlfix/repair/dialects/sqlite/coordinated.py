"""Closed edits whose individual slots share the same key or group."""

from sqlglot import exp
from sqlglot.errors import SqlglotError

from postsqlfix.core.cqs import sqlite_name as fold
from postsqlfix.repair.local_patch import LocalPatch
from postsqlfix.repair.scoped_roles import sources
from postsqlfix.repair.structural_frame import _sites, at_path

from .edits import Script, fields, plain_column, quote, require, single, unique
from .fields import spelling
from .paths import _clean, _graph, _prefix, extend, pinned, routes


def _domain(role, col, graph, schema):
    """A misspelled parent_key can only mean a corresponding declared FK."""
    require(fold(col.name) not in fields(schema, role.table))
    return unique(
        e
        for e in graph.get(role.table, ())
        if ((e.source, e.left), (e.target, e.right)) in schema.single_column_fks
        and e.target != role.table
        and fold(e.target + "_" + e.right) == fold(col.name)
    )


def _reuse(script, tree, left, right, a, b, bad, roles, graph, choose):
    """Complete a two-edge path whose first equality already occurs."""
    prefix = roles[: b.position]
    paths = [
        p
        for p in routes(graph, a.table, b.table, set(), 2)
        if len(p) == 2
        and pinned(p, bad is left, left.name, right.name)
        and _prefix(tree, prefix, p) == 1
    ]
    require(0 < len(paths) <= 4)
    first, second = choose(sorted(paths, key=lambda p: [(e.left, e.target, e.right) for e in p]))
    via = unique(r for r in prefix if r.table == first.target)
    # _prefix checks the whole block. Demand the witness strictly before
    # the replaced equality, so a later condition cannot certify this edit.
    seen = set()
    for j in tree.args["joins"][: b.position - 1]:
        on = j.args["on"]
        if isinstance(on, exp.EQ) and all(plain_column(c) and c.table for c in (on.left, on.right)):
            pair = tuple((fold(c.table), fold(c.name)) for c in (on.left, on.right))
            seen.update((pair, pair[::-1]))
    require(((fold(a.name), fold(first.left)), (fold(via.name), fold(first.right))) in seen)
    script.bind(left, quote(via.name, second.left))
    if bad is right:
        script.rename(right, second.right)


def reuse_endpoint(script, block, bad, schema):
    """Redirect the missing side along an earlier equality in this block."""
    require(_clean(block) and bad.table)
    roles = sources(block.copy(), schema)
    require(
        roles
        and len(roles) == len({fold(r.table) for r in roles}) == len({fold(r.name) for r in roles})
    )
    eq = bad.parent
    require(isinstance(eq, exp.EQ) and isinstance(eq.parent, exp.Join))
    good = eq.right if eq.left is bad else eq.left
    require(plain_column(good) and good.table)
    a = unique(r for r in roles if fold(r.name) == fold(bad.table))
    b = unique(r for r in roles if fold(r.name) == fold(good.table))
    require(a.position < b.position and block.args["joins"][b.position - 1] is eq.parent)
    require(fold(bad.name) not in fields(schema, a.table))
    require(fold(good.name) in fields(schema, b.table))
    _reuse(script, block, bad, good, a, b, bad, roles, _graph(schema), unique)


def endpoint(sql, errors, schema, rules, choose=unique):
    """Same-domain spelling or an existing, fully witnessed JOIN prefix."""
    if not schema or not schema.single_column_fks:
        return None
    active = [e for e in errors if e.error_type != "DIVISION_BY_ZERO_RISK"]
    if not active or any(
        e.error_type not in ("COLUMN_NOT_FOUND", "COLUMN_NOT_FOUND_NEEDS_JOIN")
        or e.context.get("diagnostic_only")
        or not e.context.get("edit_sites")
        for e in active
    ):
        return None
    if not any(("on", None) in path for e in active for path, _ in e.context["edit_sites"]):
        return None
    try:
        tree = single(sql)
        roles = sources(tree, schema)
        require(roles and len(list(tree.find_all(exp.Select))) == 1 and _clean(tree))
        by_name = {fold(r.name): r for r in roles}
        require(len(by_name) == len({r.table for r in roles}) == len(roles))
        refs = list(_sites(tree, active, fold))
        require(len(refs) == sum(len(e.context["edit_sites"]) for e in active))
        sites = {id(c): c for *_, c in refs if c.find_ancestor(exp.Join)}
        require(sites)
        eq = next(iter(sites.values())).parent
        require(isinstance(eq, exp.EQ) and isinstance(eq.parent, exp.Join))
        require(all(c.parent is eq for c in sites.values()))
        left, right = eq.left, eq.right
        require(all(plain_column(c) and c.table for c in (left, right)))
        if fold(left.table) == fold(eq.parent.this.alias_or_name):
            left, right = right, left
        a, b = by_name[fold(left.table)], by_name[fold(right.table)]
        require(a.position < b.position and tree.args["joins"][b.position - 1] is eq.parent)
        graph = _graph(schema)
        script = Script(sql, tree)
        if len(sites) == 2:
            x, y = _domain(a, left, graph, schema), _domain(b, right, graph, schema)
            require((x.target, x.right) == (y.target, y.right))
            script.rename(left, x.left)
            script.rename(right, y.left)
        else:
            bad = unique(sites.values())
            anchor, other, good = (a, b, right) if bad is left else (b, a, left)
            require(fold(good.name) in fields(schema, other.table))
            require(fold(bad.name) not in fields(schema, anchor.table))
            if fold(bad.name) == fold(other.table + "_" + good.name):
                edge = _domain(anchor, bad, graph, schema)
                require(edge.target == other.table and fold(edge.right) == fold(good.name))
                script.rename(bad, edge.left)
            else:
                require(len(active) == len(active[0].context["edit_sites"]) == 1)
                _reuse(script, tree, left, right, a, b, bad, roles, graph, choose)
        remaining = [path for path, _, _, c in refs if id(c) not in sites]
        action = "shared_key"
        if remaining:
            # Only an identifier has changed. Re-read the exact outstanding
            # leaf addresses before adding dependencies, never after splicing.
            repaired = script.expected.copy()
            other_sites = [at_path(repaired, p) for p in remaining]
            require(all(plain_column(c) for c in other_sites))
            if not (
                rules.get("linked_spelling") and spelling(script, repaired, other_sites, schema)
            ):
                require(rules.get("joint_paths"))
                limit = rules.get("max_join_hops")
                require(type(limit) is int and 1 <= limit <= 3)
                extend(script, repaired, other_sites, schema, limit)
                action = "joint_path"
        return LocalPatch(sql, script.finish(), action, 0, "", "")
    except (ValueError, SqlglotError, KeyError, IndexError, RecursionError):
        return None


def grouped_aggregate(sql, errors, schema):
    """Propose a derived aggregation over exactly the original groups.

    This is a proposal only. The independent aggregate checker still has
    to certify its exported value, clauses and grouping expression.
    """
    if not schema or {e.error_type for e in errors} != {"NESTED_AGGREGATE_FUNCTION"}:
        return None
    if any(e.context.get("diagnostic_only") for e in errors):
        return None
    try:
        tree = single(sql)
        require(isinstance(tree, exp.Select) and tree.args.get("group"))
        require(
            not any(
                v
                for k, v in tree.args.items()
                if k not in {"expressions", "from", "from_", "where", "group", "joins"}
            )
        )
        require(not tree.find(exp.Window, exp.Subquery))
        item = unique(tree.expressions)
        outer = item.unalias()
        require(isinstance(outer, exp.AggFunc))
        inner = outer.this
        require(isinstance(inner, exp.AggFunc) and len(list(tree.find_all(exp.AggFunc))) == 2)
        signatures = schema.dialect_metadata.get("signatures", {})
        for agg in (inner, outer):
            kinds = signatures.get(agg.sql_name().lower(), ())
            require(kinds and all(b and kind in ("w", "a") for kind, _, b in kinds))
        names = {fold(i.name) for i in tree.find_all(exp.Identifier)}
        require(not names.intersection({"_ps_value", "_ps_groups"}))
        block = tree.copy()
        block.set("expressions", [exp.alias_(inner.copy(), "_ps_value", quoted=True)])
        result = item.copy()
        result.unalias().set("this", quote("_ps_groups", "_ps_value"))
        out = exp.select(result).from_(block.subquery("_ps_groups")).sql("sqlite")
        return LocalPatch(sql, out, "grouped_aggregate", 0, "", "")
    except (ValueError, SqlglotError, KeyError, IndexError, RecursionError):
        return None
