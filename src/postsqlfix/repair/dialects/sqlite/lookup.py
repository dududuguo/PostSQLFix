"""Supply a missing output without changing the old input bag."""

import re

from sqlglot import exp
from sqlglot.errors import SqlglotError

from postsqlfix.core.cqs import sqlite_name as fold
from postsqlfix.repair.local_patch import LocalPatch
from postsqlfix.repair.scoped_roles import sources
from postsqlfix.repair.structural_frame import _sites

from .edits import Script, fields, plain_column, quote, require, single, unique, visible_star
from .keys import key_affinity
from .paths import _clean, _graph


def _physical_block(sql, schema):
    tree = single(sql)
    roles = sources(tree, schema)
    require(roles and _clean(tree) and not visible_star(tree))
    require(len({fold(r.name) for r in roles}) == len({fold(r.table) for r in roles}) == len(roles))
    require(len(list(tree.find_all(exp.Select))) == 1 and not tree.find(exp.Window))
    return tree, roles


def _key_name(name):
    return fold(name).replace("_", "").replace(" ", "")


def _key_owner(roles, target, schema):
    # Without an FK only a specific shared key name and a full, unique
    # integer target qualify. A generic column named id is insufficient.
    keys = schema.dialect_metadata.get("comparison_keys", {})
    target_key = unique(schema.primary_keys.get(target, ()))
    require(target_key in keys.get(target, ()))
    require(key_affinity(schema, (target, target_key)) == "INTEGER")
    stem = _key_name(target)
    require(len(stem) >= 3)
    eligible = {stem, stem.removesuffix("s")}
    require(_key_name(target_key) in {s + "id" for s in eligible})
    source = unique(r for r in roles if fold(target_key) in fields(schema, r.table))
    name = fields(schema, source.table)[fold(target_key)]
    require(source.table in keys and key_affinity(schema, (source.table, name)) == "INTEGER")
    require(
        not any(
            (src == (source.table, name) and dst != (target, target_key))
            for src, dst in schema.foreign_keys
        )
    )
    return source, name, target_key


def _output_lookup(sql, errors, schema):
    require(len(errors) == 1 and errors[0].error_type == "COLUMN_NOT_FOUND")
    tree, roles = _physical_block(sql, schema)
    require(
        not any(
            v
            for k, v in tree.args.items()
            if k not in {"expressions", "from", "from_", "joins", "where"}
        )
    )
    require(all(plain_column(item.unalias()) for item in tree.expressions))
    col = unique(c for *_, c in _sites(tree, errors, fold))
    require(col.table and col.parent is tree)
    require(any(fold(r.name) == fold(col.table) for r in roles))
    name = fold(col.name)
    target = unique(t for t in schema.tables if name in fields(schema, t))
    require(fold(target) not in {fold(s) for r in roles for s in (r.table, r.name)})
    exported = fields(schema, target)
    for c in tree.find_all(exp.Column):
        require(plain_column(c))
        if c is not col:
            require(c.table and fold(c.table) != fold(target))
    require(not any(e.alias and fold(e.alias) in exported for e in tree.expressions))
    role, left, right = _key_owner(roles, target, schema)
    on = exp.EQ(this=quote(role.name, left), expression=quote(target, right))
    join = exp.Join(this=exp.Table(this=exp.to_identifier(target, quoted=True)), side="LEFT", on=on)
    script = Script(sql, tree)
    script.bind(col, quote(target, exported[name]))
    script.insert(tree, len(tree.args.get("joins", ())), [join])
    return LocalPatch(sql, script.finish(), "output_lookup", 0, col.name, target)


def covered_lookup(plans, executor):
    """Rank an existing, uniquely keyed plan using the full key domain.

    This probe is neither an authority nor an execution receipt. On a
    timeout, a missing key or no non-NULL input, ask for a choice.
    """
    from postsqlfix.repair.repair_executor import SQLiteExecutor

    if len(plans) != 1 or type(executor) is not SQLiteExecutor:
        return None
    plan = plans[0]
    if plan.action not in {"output_lookup", "alternate_key", "domain_endpoint"}:
        return None
    try:
        tree = single(plan.sql)
        if plan.action == "domain_endpoint":
            join = unique(
                j
                for j in tree.args["joins"]
                if fold(j.this.alias_or_name) == fold(plan.replacement)
            )
            on = join.args["on"]
            require(isinstance(on, exp.EQ))
            left, right = on.left, on.right
            dest = join.this
            if fold(left.table) == fold(dest.alias_or_name):
                left, right = right, left
            require(fold(left.table) == fold(plan.reference))
        elif plan.action == "output_lookup":
            join = tree.args["joins"][-1]
            left, right = join.args["on"].left, join.args["on"].right
            dest = join.this
        else:
            lookup = unique(tree.find_all(exp.Subquery)).this
            eq = lookup.args["where"].this
            left, right = eq.right, eq.left
            dest = (lookup.args.get("from_") or lookup.args["from"]).this
        base = unique(
            t
            for t in tree.find_all(exp.Table)
            if t.find_ancestor(exp.Select) is tree and fold(t.alias_or_name) == fold(left.table)
        )
        require(left.table and right.table and fold(right.table) == fold(dest.alias_or_name))
        lhs = quote("_a", left.name).sql("sqlite")
        rhs = quote("_b", right.name).sql("sqlite")
        src = exp.to_identifier(base.name, quoted=True).sql("sqlite")
        dst = exp.to_identifier(dest.name, quoted=True).sql("sqlite")
        rows, err = executor.execute(
            f'SELECT COUNT({lhs}), COUNT({rhs}) FROM main.{src} AS "_a" '
            f'LEFT JOIN main.{dst} AS "_b" ON {rhs} = {lhs}',
            timeout=2,
        )
        require(not err and rows and len(rows) == 1 and len(rows[0]) == 2)
        n, matched = rows[0]
        require(type(n) is int and type(matched) is int and n > 0 and n == matched)
        return plan
    except (ValueError, SqlglotError, KeyError, IndexError, RecursionError):
        return None


def _linked_sort(sql, errors, schema):
    """Enumerate paired projection and ORDER BY names on a single FK."""
    require(
        len(errors) == 2
        and all(e.error_type in {"COLUMN_NOT_FOUND", "COLUMN_NOT_FOUND_NEEDS_JOIN"} for e in errors)
    )
    tree, roles = _physical_block(sql, schema)
    base = unique(roles)
    require(
        not any(
            v
            for k, v in tree.args.items()
            if k not in {"expressions", "from", "from_", "order", "limit"}
        )
    )
    item = unique(tree.expressions)
    ordering = tree.args.get("order")
    require(ordering)
    term = unique(ordering.expressions).this
    require(all(plain_column(x) and not x.table for x in [item, term]))
    writable = {id(c) for *_, c in _sites(tree, errors, fold)}
    require(writable == {id(item), id(term)})
    here = fields(schema, base.table)
    require(fold(item.name) not in here and fold(term.name) not in here)
    tokens = re.split(r"[_ ]+", item.name)
    require(len(tokens) > 2 and all(t.isalnum() for t in tokens))
    prefixes = {_key_name("".join(tokens[:i])) for i in range(2, len(tokens))}
    output = unique(x for x in base.columns if len(x) >= 6 and _key_name(x) in prefixes)
    require(len(term.name) >= 4)
    require(not any(fold(x).startswith(fold(term.name)) for x in base.columns))
    plans = []
    for edge in _graph(schema).get(base.table, ()):
        if fold(edge.target) in {fold(base.table), fold(base.name)}:
            continue
        for name in sorted(schema.columns[edge.target]):
            if not fold(name).startswith(fold(term.name) + " (") or not name.endswith(")"):
                continue
            script = Script(sql, tree)
            script.bind(item, quote(base.name, output))
            script.bind(term, quote(edge.target, name))
            script.insert(tree, 0, [edge.join(base.name)])
            plans.append(LocalPatch(sql, script.finish(), "linked_sort", 0, term.name, name))
    require(1 <= len(plans) <= 4)
    return tuple(plans)


def alternatives(sql, errors, schema, config):
    if not schema or not errors or any(e.context.get("diagnostic_only") for e in errors):
        return ()
    try:
        if len(errors) == 1 and config.get("output_lookup"):
            return (_output_lookup(sql, errors, schema),)
        if config.get("linked_sort"):
            return _linked_sort(sql, errors, schema)
    except (ValueError, SqlglotError, KeyError, IndexError, RecursionError):
        pass
    return ()
