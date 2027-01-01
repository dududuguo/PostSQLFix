"""SQLite candidate plans that preserve the consumer's column names."""

import re

from sqlglot import Dialect, exp
from sqlglot.errors import SqlglotError
from sqlglot.tokens import TokenType as T

from postsqlfix.core.cqs import sqlite_name as fold
from postsqlfix.repair.local_patch import LocalPatch
from postsqlfix.repair.structural_frame import _sites, at_path
from postsqlfix.validation.bindings import expression_path

from .edits import Script, fields, plain_column, quote, require, single, unique
from .paths import _graph


def paired_projection(tree, src, key, requested, columns, limit):
    """Numbered attributes form tuples. Do not mix slots or Cartesian product them."""
    require(len(requested) >= 2 and type(limit) is int and 2 <= limit <= 32)
    require(not any(tree.args.get(k) for k in ("limit", "offset", "group", "having", "order")))
    require(not tree.find(exp.AggFunc, exp.Subquery, exp.Window))
    require(len(tree.args.get("joins", ())) == 1)
    roles = {}
    where = tree.args.get("where")
    require(where)
    pending = [where.this]
    while pending:
        expr = pending.pop().unnest()
        if isinstance(expr, (exp.And, exp.Or)):
            pending.extend((expr.left, expr.right))
        else:
            require(
                isinstance(expr, exp.EQ)
                and plain_column(expr.left)
                and isinstance(expr.right, exp.Literal)
            )
            require(fold(expr.left.table) == fold(tree.args["joins"][0].this.alias_or_name))
            roles[fold(expr.left.name)] = expr.left.name
    require(set(roles) == requested)
    bindings = {}
    for source in columns:
        match = re.fullmatch(r"([A-Za-z]{3,}?)([A-Z][A-Za-z_]*?)([1-9][0-9]?)", source)
        if not match:
            continue
        head, tail, n = match.groups()
        names = [
            name for name in roles if name.startswith(fold(head)) and name.endswith(fold(tail))
        ]
        if names:
            name = unique(names)
            require(len(name) >= len(head) + len(tail))
            require(int(n) not in bindings.setdefault(name, {}))
            bindings[name][int(n)] = source
    require(set(bindings) == requested)
    slots = set(next(iter(bindings.values())))
    require(2 <= len(slots) <= limit and slots == set(range(1, len(slots) + 1)))
    require(all(set(x) == slots for x in bindings.values()))
    relation = exp.Table(this=exp.to_identifier(src, quoted=True))
    result = None
    for n in sorted(slots):
        cols = [key.copy()] + [
            exp.alias_(quote(src, bindings[f][n]), roles[f], quoted=True) for f in sorted(roles)
        ]
        arm = exp.select(*cols).from_(relation)
        result = arm if result is None else result.union(arm, distinct=True)
    return result


def grouping_choices(sql, errors, schema, rules):
    """Recover a grouped FK while leaving the exported name and the outer ON untouched."""
    active = [e for e in errors if e.error_type != "DIVISION_BY_ZERO_RISK"]
    if (
        not rules.get("grouped_fk_label")
        or not schema
        or len(active) != 1
        or active[0].error_type != "COLUMN_NOT_FOUND"
        or active[0].context.get("diagnostic_only")
    ):
        return ()
    try:
        tree = single(sql)
        require(isinstance(tree, exp.Select) and not tree.ctes)
        join = unique(tree.args.get("joins", ()))
        sub = join.this
        require(isinstance(sub, exp.Subquery) and sub.alias and not sub.alias_column_names)
        block = sub.this
        require(isinstance(block, exp.Select) and not block.args.get("joins"))
        require(len(list(tree.find_all(exp.Select))) == 2)
        projected = unique(block.expressions)
        require(plain_column(projected) and not projected.table and block.args.get("group"))
        group = unique(block.args["group"].expressions)
        require(
            plain_column(group) and not group.table and fold(projected.name) == fold(group.name)
        )
        hits = [c for *_, c in _sites(tree, active, fold)]
        require({id(c) for c in hits} == {id(projected), id(group)})
        require(len(hits) == len(active[0].context["edit_sites"]))
        base = (tree.args.get("from") or tree.args["from_"]).this
        source = (block.args.get("from") or block.args["from_"]).this
        require(
            all(
                isinstance(t, exp.Table)
                and not t.db
                and not t.catalog
                and not t.alias_column_names
                and t.name in schema.columns
                for t in (base, source)
            )
        )
        require(fold(projected.name) not in fields(schema, source.name))
        eq = join.args.get("on")
        require(
            isinstance(eq, exp.EQ) and all(plain_column(c) and c.table for c in (eq.left, eq.right))
        )
        uses, peer = eq.left, eq.right
        if fold(uses.table) != fold(sub.alias):
            uses, peer = peer, uses
        require(fold(uses.table) == fold(sub.alias) and fold(uses.name) == fold(projected.name))
        require(fold(peer.table) == fold(base.alias_or_name))
        offers = []
        for edge in sorted(_graph(schema).get(source.name, ()), key=lambda e: e.left):
            if (
                edge.target != base.name
                or fold(edge.right) != fold(peer.name)
                or ((edge.source, edge.left), (edge.target, edge.right))
                not in schema.single_column_fks
                or not fold(edge.left).endswith(fold(projected.name))
            ):
                continue
            script = Script(sql, tree)
            attr = quote(source.alias_or_name, edge.left)
            labelled = exp.alias_(attr, projected.name, quoted=True)
            start, stop = script.span(projected.this)
            at_path(script.expected, expression_path(projected)).replace(labelled)
            script._put(start, stop, labelled.sql("sqlite"))
            script.bind(group, attr)
            offers.append(
                LocalPatch(sql, script.finish(), "grouped_fk_label", 0, projected.name, edge.left)
            )
        return tuple(offers) if 0 < len(offers) <= 4 else ()
    except (SqlglotError, ValueError, KeyError, IndexError, RecursionError):
        return ()


def membership_filter(script, tree, block, field, source, schema):
    """Positive WHERE membership uses one subquery and leaves the original bag intact."""
    term = field.parent
    require(isinstance(term, exp.In) and term.this is field and term.args.get("query"))
    require(term.parent is block.args.get("where") and not block.args.get("joins"))
    require(not any(fold(i.name).startswith("_ps_") for i in tree.find_all(exp.Identifier)))
    require(not any(fold(c.name) in {"rowid", "_rowid_", "oid"} for c in tree.find_all(exp.Column)))
    name = fold(field.name)
    require(name not in fields(schema, source.name))
    edge = unique(
        e
        for e in _graph(schema).get(source.name, ())
        if ((e.target, e.right), (e.source, e.left)) in schema.single_column_fks
        and name in fields(schema, e.target)
    )
    require(fold(edge.target) not in {fold(cte.alias) for cte in tree.ctes})
    matched = exp.select(
        exp.alias_(quote(edge.target, edge.right), "_ps_key", quoted=True),
        exp.alias_(quote(edge.target, fields(schema, edge.target)[name]), "_ps_value", quoted=True),
    ).from_(exp.Table(this=exp.to_identifier(edge.target, quoted=True)))
    alias = "_ps_candidate"
    old = term.copy()
    old.set("this", quote(alias, "_ps_value"))
    lookup = exp.select(quote(alias, "_ps_key")).from_(matched.subquery(alias)).where(old)
    new = exp.In(this=quote(source.alias_or_name, edge.left), query=exp.Subquery(this=lookup))
    start, _ = script.span(field.parts[0])
    _, end = script.span(field.this)
    tokens = [t for t in Dialect.get_or_raise("sqlite").tokenize(script.sql) if t.start >= end]
    require([t.token_type for t in tokens[:2]] == [T.IN, T.L_PAREN])
    depth = 0
    for t in tokens[1:]:
        if t.token_type == T.L_PAREN:
            depth += 1
        elif t.token_type == T.R_PAREN:
            depth -= 1
            if depth == 0:
                break
    else:
        raise ValueError("Missing end of membership predicate")
    # Use the exact original subquery, including its filters and literals.
    head = new.sql("sqlite").split(quote(alias, "_ps_value").sql("sqlite") + " IN (")
    require(len(head) == 2)
    outer = script.sql[tokens[1].start : t.end + 1]
    text = head[0] + quote(alias, "_ps_value").sql("sqlite") + " IN " + outer + ")"
    at_path(script.expected, expression_path(term)).replace(new)
    script._put(start, t.end + 1, text)
