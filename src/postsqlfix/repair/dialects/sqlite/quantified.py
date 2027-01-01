"""SQLite key witnesses that do not duplicate the input of an aggregate."""

from sqlglot import Dialect, exp
from sqlglot.errors import SqlglotError

from postsqlfix.core.cqs import sqlite_name as fold
from postsqlfix.repair.local_patch import LocalPatch
from postsqlfix.repair.scoped_roles import sources
from postsqlfix.repair.structural_frame import _sites, at_path
from postsqlfix.validation.bindings import expression_path

from .edits import Script, fields, plain_column, quote, require, single, unique, visible_star
from .keys import key_affinity
from .paths import _clean, _graph


def _fresh(tree, table):
    alias = "_ps_match"
    require(not any(fold(i.name) == alias for i in tree.find_all(exp.Identifier)))
    ref = exp.Table(
        this=exp.to_identifier(table, quoted=True),
        alias=exp.TableAlias(this=exp.to_identifier(alias, quoted=True)),
    )
    return alias, ref


def _quantifier(script, tree, col, schema, *, normalized=False):
    """A child field filters parent occurrences. No child field is projected."""
    parent = unique(sources(tree, schema))
    require(
        not any(
            v for k, v in tree.args.items() if k not in {"expressions", "from", "from_", "where"}
        )
    )
    item = unique(tree.expressions).unalias()
    require(isinstance(item, exp.Count) and isinstance(item.this, (exp.Star, exp.Column)))
    if isinstance(item.this, exp.Column):
        require(plain_column(item.this) and fold(item.this.name) in fields(schema, parent.table))
        require(not item.this.table or fold(item.this.table) == fold(parent.name))
    require(not col.table or fold(col.table) == fold(parent.name))
    name = fold(col.name)
    require(name not in fields(schema, parent.table))
    require(all(fold(e.alias) != name for e in tree.expressions if e.alias))
    comparison = col.parent
    require(
        isinstance(comparison, (exp.EQ, exp.GT, exp.GTE, exp.LT, exp.LTE))
        or (normalized and isinstance(comparison, exp.NEQ))
    )
    require(comparison.left is col and isinstance(comparison.right, exp.Literal))
    ancestor = comparison.parent
    while isinstance(ancestor, (exp.And, exp.Paren)):
        ancestor = ancestor.parent
    require(ancestor is tree.args.get("where"))
    if normalized and not any(name in fields(schema, t) for t in schema.tables):
        from .fields import normalized_field

        _, resolved = normalized_field(col.name, schema)
        name = fold(resolved)
    edge = unique(
        e
        for e in _graph(schema).get(parent.table, ())
        if ((e.target, e.right), (e.source, e.left)) in (schema.single_column_fks or ())
        and name in fields(schema, e.target)
    )
    require(edge.target != parent.table)
    alias, src = _fresh(tree, edge.target)
    match = exp.EQ(this=quote(alias, edge.right), expression=quote(parent.name, edge.left))
    pred = comparison.copy()
    pred.set("this", quote(alias, fields(schema, edge.target)[name]))
    query = exp.select(exp.Literal.number(1)).from_(src).where(match, pred)
    exists = exp.Exists(this=query)
    start, _ = script.span(col.parts[0])
    _, stop = script.span(col.this)
    tokens = [t for t in Dialect.get_or_raise("sqlite").tokenize(script.sql) if t.start >= stop]
    require(len(tokens) >= 2 and tokens[0].text in {"=", "==", ">", "<", ">=", "<=", "!=", "<>"})
    end = tokens[1].end
    require(script.sql[tokens[1].start : end + 1] == comparison.right.sql("sqlite"))
    text = script.sql[start : end + 1]
    require(not any(t in text for t in ("/*", "--")))
    at_path(script.expected, expression_path(comparison)).replace(exists)
    script._put(start, end + 1, exists.sql("sqlite"))
    return edge.target


def _label(text):
    return fold(text).replace("_", "")


def _alternate(script, tree, bad, schema):
    """Transport the key across a unique alternate, pinning the original peer."""
    roles = sources(tree, schema)
    require(len(roles) == 2 and _clean(tree) and not visible_star(tree))
    eq = bad.parent
    require(isinstance(eq, exp.EQ) and eq.parent is tree.args["joins"][0])
    peer = eq.left if bad is eq.right else eq.right
    require(plain_column(peer) and bad.table and peer.table and fold(bad.table) != fold(peer.table))
    left = unique(r for r in roles if fold(r.name) == fold(bad.table))
    right = unique(r for r in roles if fold(r.name) == fold(peer.table))
    require(left.table != right.table and fold(bad.name) not in fields(schema, left.table))
    pk = unique(schema.primary_keys.get(right.table, ()))
    domain = _label(right.table)
    stems = {s for s in (domain, domain.removesuffix("s")) if len(s) >= 3}
    require(fold(pk) == fold(peer.name) and _label(bad.name) in {s + _label(pk) for s in stems})
    meta = schema.dialect_metadata
    require(pk in meta.get("total_keys", {}).get(right.table, ()))
    require(key_affinity(schema, (right.table, pk)) == "INTEGER")
    require(left.table in meta.get("comparison_keys", {}))
    require(not any({a[0], b[0]} == {left.table, right.table} for a, b in schema.foreign_keys))
    local, remote = unique(
        (a, b)
        for a in left.columns
        for b in meta["comparison_keys"][right.table]
        if b != pk
        and len(b) > 1
        and _label(a) in {s + _label(b) for s in stems}
        and key_affinity(schema, (left.table, a))
        and key_affinity(schema, (left.table, a)) == key_affinity(schema, (right.table, b))
        and not any(x == (left.table, a) for x, _ in schema.foreign_keys)
    )
    alias, src = _fresh(tree, right.table)
    match = exp.EQ(this=quote(alias, remote), expression=quote(left.name, local))
    read = exp.Subquery(this=exp.select(quote(alias, pk)).from_(src).where(match))
    start, _ = script.span(bad.parts[0])
    _, end = script.span(bad.this)
    require(not any(mark in script.sql[start:end] for mark in ("/*", "--")))
    at_path(script.expected, expression_path(bad)).replace(read)
    script._put(start, end, read.sql("sqlite"))


def quantified(sql, errors, schema, rules, *, offer=False):
    if (
        not schema
        or len(errors) != 1
        or errors[0].error_type not in {"COLUMN_NOT_FOUND", "COLUMN_NOT_FOUND_NEEDS_JOIN"}
        or errors[0].context.get("diagnostic_only")
    ):
        return None
    try:
        tree = single(sql)
        require(isinstance(tree, exp.Select) and len(list(tree.find_all(exp.Select))) == 1)
        require(not tree.ctes and not tree.find(exp.Window))
        cols = [c for *_, c in _sites(tree, errors, fold)]
        require(len(cols) == len(errors[0].context.get("edit_sites", ())))
        script = Script(sql, tree)
        if len(cols) > 1:
            # A positive conjunction over distinct child relations may
            # have independent witnesses. Splitting one child relation
            # would admit rows satisfying different halves of a range.
            require(rules.get("count_witness") and rules.get("independent_witnesses"))
            require(all(plain_column(c) and not c.table for c in cols))
            targets = {_quantifier(script, tree, c, schema) for c in cols}
            require(len(targets) == len(cols))
            return LocalPatch(sql, script.finish(), "count_witness", 0, "", "")
        col = unique(cols)
        require(plain_column(col))
        if col.find_ancestor(exp.Join):
            require(offer and rules.get("alternate_key"))
            _alternate(script, tree, col, schema)
            action = "alternate_key"
        else:
            require(rules.get("count_witness"))
            _quantifier(script, tree, col, schema, normalized=rules.get("linked_field_spelling"))
            # An explicit role on the original predicate is an unresolved
            # same-scope read. Moving it into a child scope needs a choice.
            require(not col.table or offer)
            action = "count_choice" if col.table else "count_witness"
        return LocalPatch(sql, script.finish(), action, 0, "", "")
    except (SqlglotError, ValueError, KeyError, IndexError, RecursionError):
        return None
