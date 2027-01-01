"""Source-derived terminal edits. No candidate text participates in reconstruction."""

import re

from sqlglot import Dialect, exp
from sqlglot.errors import SqlglotError
from sqlglot.tokens import TokenType

from postsqlfix.core.cqs import sqlite_name as fold
from postsqlfix.repair.local_patch import LocalPatch
from postsqlfix.repair.scoped_roles import sources
from postsqlfix.repair.structural_frame import _sites, at_path
from postsqlfix.validation.bindings import expression_path

from .domains import _declared
from .edits import Script, fields, plain_column, require, single, unique


def _apostrophe(sql):
    # Exactly one interior word apostrophe, with the surrounding token intact.
    i = unique(m.start() for m in re.finditer(r"(?<=[^\W\d_])'(?=[^\W\d_])", sql))
    fixed = sql[:i] + "'" + sql[i:]
    lexer = Dialect.get_or_raise("sqlite")
    token = unique(t for t in lexer.tokenize(fixed) if t.start < i < t.end)
    require(token.token_type == TokenType.STRING and fixed[token.start] == "'")
    require(token.text == sql[token.start + 1 : token.end - 1])
    single(fixed)
    return fixed


def _literal(sql, question, schema):
    require(not any(s in sql for s in (";", "--", "/*", "\\", "\x00")))
    if not sql.endswith("'") or not re.search(r"=\s*'$", sql):
        return _apostrophe(sql)
    # Only a bare, unambiguous field equality in the supplied evidence.
    evidence = (question or "").partition("\nEvidence: ")[2]
    match = re.search(r"(?<![\w.])(?:(\w+)\.)?([A-Za-z_]\w*)\s*=\s*'$", sql)
    require(match and evidence and sql.count("'") % 2 == 1)
    role, field = match.groups()
    values = re.findall(
        rf"(?<![\w.]){re.escape(field)}\s*=\s*'((?:''|[^'\r\n])*)'(?!')", evidence, re.I
    )
    value = unique(set(values)).replace("''", "'")
    require(value and len(value) <= 128 and "\x00" not in value)
    fixed = sql + value.replace("'", "''") + "'"
    try:
        tree = single(fixed)
    except SqlglotError:
        return _aggregate_tail(fixed, field, evidence, schema)
    require(isinstance(tree, exp.Select) and not tree.find(exp.Subquery, exp.CTE))
    where = tree.args.get("where")
    require(where)
    eq = list(where.this.flatten())[-1] if isinstance(where.this, exp.And) else where.this
    require(isinstance(eq, exp.EQ) and plain_column(eq.left))
    require(eq.left.name == field and eq.left.table == (role or ""))
    require(isinstance(eq.right, exp.Literal) and eq.right.is_string and eq.right.this == value)
    unique(
        r
        for r in sources(tree, schema)
        if (not role or role == r.name) and fold(field) in fields(schema, r.table)
    )
    return fixed


def _aggregate_tail(fixed, field, evidence, schema):
    # An unfinished ratio may have lost the outer FROM. Require the same
    # physical source for both counts and one explicit keyed restriction.
    m = re.fullmatch(
        r"\s*SELECT\s+\(\s*COUNT\(\s*DISTINCT\s+([a-z_]\w*)\.(\w+)\s*\)"
        r"\s*\*\s*\d+(?:\.\d+)?\s*/\s*\(\s*SELECT\s+COUNT\(\*\)\s+FROM\s+"
        r"([a-z_]\w*)\s+WHERE\s+(\w+)\s*=\s*'(?:''|[^'])*'",
        fixed,
        re.I,
    )
    require(m and m[4] == field)
    role, column, table = m[1], m[2], m[3]
    require(fold(column) in fields(schema, table) and fold(field) in fields(schema, table))
    require(fold(column) in {fold(x) for x in schema.primary_keys.get(table, ())})
    name, value = unique(
        set(
            re.findall(
                r"\bwhere\s+([a-z_]\w*)\s*=\s*'((?:''|[^'\r\n])+)'(?=\s*(?:;|$))", evidence, re.I
            )
        )
    )
    require(len(value) <= 128 and "\x00" not in value)
    (src, fk), (dst, key) = unique(
        (a, b)
        for a, b in schema.single_column_fks or ()
        if a[0] == table
        and b[0] != table
        and _declared(schema, a, b)
        and fold(name) in fields(schema, b[0])
        and list(schema.primary_keys.get(b[0], ())) == [b[1]]
    )
    require(all(re.fullmatch(r"[a-z_]\w*", x, re.I) for x in (fk, dst, key)))
    tail = (
        f")) FROM {src} AS {role} WHERE {role}.{fk} IN "
        f"(SELECT {key} FROM {dst} WHERE {name} = '{value}')"
    )
    single(fixed + tail)
    return fixed + tail


def _repeated(sql, tree, schema, sites):
    require(len({fold(c.table) for c in sites}) >= 2 and all(c.table for c in sites))
    require(not tree.find(exp.Subquery, exp.CTE, exp.SetOperation))
    roles = sources(tree, schema)
    name = unique({fold(c.name) for c in sites})
    table = unique({unique(r.table for r in roles if fold(r.name) == fold(c.table)) for c in sites})
    columns = fields(schema, table)
    require(len(name) >= 5 and name not in columns)
    # Every site must be a filter read of the same misspelling, never a new join key.
    require(
        all(
            isinstance(c.parent, exp.Like)
            and c is c.parent.this
            and isinstance(c.parent.expression, exp.Literal)
            for c in sites
        )
    )
    edits = {name[:i] + name[i + 1 :] for i in range(len(name))}
    replacement = unique(columns[n] for n in edits if n in columns)
    script = Script(sql, tree)
    for c in sites:
        script.rename(c, replacement)
    return script.finish()


def _factor(sql, schema):
    """Factor a final independent inner join without changing either count."""
    tree = single(sql)
    roles = sources(tree, schema)
    require(len(roles) >= 2 and len({fold(r.name) for r in roles}) == len(roles))
    require(
        {k for k, v in tree.args.items() if v} <= {"expressions", "from", "from_", "joins", "where"}
    )
    require(not tree.find(exp.Window, exp.Filter, exp.Subquery, exp.CTE, exp.Anonymous))
    require(
        all(isinstance(f, (exp.Count, exp.Cast, exp.And, exp.Or)) for f in tree.find_all(exp.Func))
    )
    require(not tree.find(exp.Star, exp.Placeholder, exp.Parameter))
    joins = tree.args["joins"]
    last = joins[-1]
    require({k for k, v in last.args.items() if v} <= {"this", "kind", "on"})
    require(last.kind in ("", "INNER"))
    right = roles[-1]
    pred = last.args.get("on")
    require(
        isinstance(pred, exp.Like)
        and plain_column(pred.this)
        and pred.this.table == right.name
        and isinstance(pred.expression, exp.Literal)
    )
    item = unique(tree.expressions)
    counts = list(item.find_all(exp.AggFunc))
    require(len(counts) == 2 and len(list(item.find_all(exp.Column))) == 2)
    reads = {}
    for count in counts:
        require(isinstance(count, exp.Count) and isinstance(count.this, exp.Distinct))
        col = unique(count.this.expressions)
        require(plain_column(col) and col.table)
        reads[col.table == right.name] = count
    require(len(reads) == 2)
    require(all(c.find_ancestor(exp.Select) is tree for c in reads.values()))
    left = {r.name for r in roles[:-1]}
    require(
        all(
            plain_column(c) and c.table in left
            for node in [*joins[:-1], tree.args.get("where")]
            if node
            for c in node.find_all(exp.Column)
        )
    )
    require(
        all(plain_column(c) and c.table in left | {right.name} for c in item.find_all(exp.Column))
    )
    # Empty product: zero both counts, including the side with surviving rows.
    right_count = exp.select(reads[True].copy()).from_(last.this.copy()).where(pred.copy())
    witness = exp.select(exp.Literal.number(1)).from_(last.this.copy()).where(pred.copy())
    reads[True].replace(
        exp.Case()
        .when(exp.Count(this=exp.Star(), big_int=True).eq(0), exp.Literal.number(0))
        .else_(right_count.subquery())
    )
    reads[False].replace(
        exp.Case().when(exp.Exists(this=witness), reads[False].copy()).else_(exp.Literal.number(0))
    )
    tree.set("joins", joins[:-1] or None)
    rendered = tree.sql("sqlite")
    require(single(rendered) == tree)
    return rendered


def _membership(sql, tree, schema, sites):
    # Read an existing positive semijoin in CASE without exposing child rows.
    col = unique(sites)
    eq = col.parent
    require(not col.table and isinstance(eq, exp.EQ) and eq.left is col)
    require(
        isinstance(eq.right, exp.Literal)
        and isinstance(eq.parent, exp.If)
        and eq.parent.this is eq
        and isinstance(eq.parent.parent, exp.Case)
    )
    require(eq.find_ancestor(exp.Select) is tree and eq.find_ancestor(exp.AggFunc))
    outer = unique(sources(tree, schema))
    require(fold(col.name) not in fields(schema, outer.table))
    where = tree.args.get("where")
    require(where)
    terms = where.this.flatten() if isinstance(where.this, exp.And) else [where.this]
    test = unique(t for t in terms if isinstance(t, exp.In) and t.args.get("query"))
    block = test.args["query"].this
    child = unique(sources(block, schema))
    key = unique(block.expressions)
    require(plain_column(test.this) and plain_column(key) and not key.table and not test.this.table)
    require(set(k for k, v in block.args.items() if v) <= {"expressions", "from", "from_", "where"})
    require(block.args.get("where") and block.args["where"].this == eq)
    require(fold(col.name) in fields(schema, child.table))
    require(_declared(schema, (child.table, key.name), (outer.table, test.this.name)))
    script = Script(sql, tree)
    start, _ = script.span(col.this)
    tokens = iter(t for t in Dialect.get_or_raise("sqlite").tokenize(sql) if t.start >= start)
    prefix = [next(tokens, None) for _ in range(3)]
    require(all(prefix) and prefix[1].token_type == TokenType.EQ)
    end = prefix[2].end + 1
    require(not any(s in sql[start:end] for s in ("--", "/*")))
    at_path(script.expected, expression_path(eq)).replace(test.copy())
    script._put(start, end, test.sql("sqlite"))
    return script.finish()


def recovery(sql, errors, schema, rules, question):
    active = [e for e in errors if e.error_type != "DIVISION_BY_ZERO_RISK"]
    if not schema or not active or any(e.context.get("diagnostic_only") for e in active):
        return None
    try:
        if all(e.error_type == "PARSE_ERROR" for e in active):
            require(rules.get("recover_literal_evidence"))
            fixed = _literal(sql, question, schema)
            return LocalPatch(sql, fixed, "literal_hole", 0, "", "")
        require(
            all(
                e.error_type in {"COLUMN_NOT_FOUND", "COLUMN_NOT_FOUND_NEEDS_JOIN"}
                and e.context.get("edit_sites")
                for e in active
            )
        )
        tree = single(sql)
        sites = [c for *_, c in _sites(tree, active, fold)]
        require(sites and all(plain_column(c) for c in sites))
        require(len(sites) == sum(len(e.context["edit_sites"]) for e in active))
        if len(sites) > 1 and rules.get("repeated_role_spelling"):
            fixed = _repeated(sql, tree, schema, sites)
            if rules.get("factor_independent_counts"):
                try:
                    fixed = _factor(fixed, schema)
                except (SqlglotError, ValueError, KeyError, IndexError, RecursionError):
                    pass  # The checked column-only edit is still available.
        elif rules.get("reuse_membership_guard"):
            fixed = _membership(sql, tree, schema, sites)
        else:
            return None
        return LocalPatch(sql, fixed, "bound_reads", 0, "", "")
    except (SqlglotError, ValueError, KeyError, IndexError, RecursionError):
        return None
