"""Scope-local SQLite binding proposals, independent of any reference answer."""

import re

from sqlglot import exp
from sqlglot.errors import SqlglotError

from postsqlfix.core.cqs import sqlite_name as fold
from postsqlfix.repair.local_patch import LocalPatch
from postsqlfix.repair.dialects.sqlite.edits import (
    Script,
    fields,
    plain_column,
    quote,
    require,
    single,
)
from postsqlfix.repair.structural_frame import _sites
from postsqlfix.validation.bindings import scope_sources


def _role(blocks, col, schema):
    """No fallback to an outer role or to a table hidden behind a projection."""
    block = col.find_ancestor(exp.Select)
    local = next((m for scope, m in blocks.items() if scope.expression is block), {})
    if not col.table and len(local) != 1:
        return None
    role = fold(col.table) if col.table else next(iter(local))
    table = local.get(role)
    if not isinstance(table, exp.Table) or table.db or table.catalog or table.alias_column_names:
        return None
    if table.name not in schema.columns or role != fold(table.alias_or_name):
        return None
    if fold(col.name) in fields(schema, table.name):
        return None
    return table


def _canonical(name):
    return re.sub("[-_ ]", "", fold(name))


def normalized_field(name, schema):
    """The full field spelling, modulo separators and parenthesized units."""
    from .edits import unique

    word = _canonical(name)
    require(len(word) >= 4 and word.isalnum())
    require(all(fold(name) not in fields(schema, t) for t in schema.tables))
    return unique(
        (t, c)
        for t in schema.tables
        for c in schema.columns[t]
        if re.sub(r"[()]", "", _canonical(c)) == word
    )


def contextual_field(sql, errors, schema, question, rules, *, candidate=None):
    """Copy only one catalog identifier into one missing read. No hint text is SQL."""
    from .edits import unique

    if (
        not schema
        or len(errors) != 1
        or errors[0].error_type not in {"COLUMN_NOT_FOUND", "COLUMN_NOT_FOUND_NEEDS_JOIN"}
        or errors[0].context.get("diagnostic_only")
    ):
        return None
    try:
        tree = single(sql)
        col = unique(c for *_, c in _sites(tree, errors, fold))
        blocks, error = scope_sources(tree, True)
        require(not error and plain_column(col) and len(errors[0].context["edit_sites"]) == 1)
        owner = _role(blocks, col, schema)
        require(owner is not None)
        names = fields(schema, owner.name)
        term = col.parent
        if isinstance(term, exp.Select):
            require(col.table and len(term.expressions) > 1)
            label = _canonical(col.name)
            base = _canonical(owner.name)
            nameset = [
                unique(
                    n
                    for n in names.values()
                    if len(n) > 2
                    and _canonical(n) in {base, base.removesuffix("s")}
                    and any(
                        label == _canonical(n) + part for part in rules.get("entity_labels", ())
                    )
                )
            ]
        else:
            require(rules.get("literal_evidence"))
            if (
                isinstance(term, exp.EQ)
                and term.left is col
                and isinstance(term.right, exp.Literal)
                and term.right.is_string
                and col.find_ancestor(exp.Where)
                and errors[0].error_type == "COLUMN_NOT_FOUND"
                and not col.table
                and not re.match(r"^\d{4}-\d\d-\d\d", term.right.this)
            ):
                require(candidate is None and len(col.name) > 2)
                pattern = (
                    r"(?i)(?<!\w){}\s+(?:holds|contains|stores)\s+(?:the\s+)?"
                    + re.escape(col.name)
                    + r"(?:s|\s+names?)?\b"
                )
                nameset = names.values()
            elif isinstance(term, (exp.Like, exp.EQ)):
                require(term.left is col and isinstance(term.right, exp.Literal))
                require(isinstance(term.find_ancestor(exp.Where, exp.Select), exp.Where))
                require(term.right.is_string and re.match(r"^\d{4}-\d\d-\d\d", term.right.this))
                require("date" in fold(col.name) or "time" in fold(col.name))
                op = r"\s+LIKE\s+" if isinstance(term, exp.Like) else r"\s*=\s*"
                pattern = r"(?i:(?<![\w.]){}" + op + ")" + re.escape(term.right.sql("sqlite"))
                nameset = [
                    n
                    for n in names.values()
                    if str(schema.types.get((owner.name, n))).upper()
                    in {"DATE", "DATETIME", "TIMESTAMP"}
                ]
            else:
                require(candidate is None and errors[0].error_type == "COLUMN_NOT_FOUND")
                require(isinstance(term, (exp.Max, exp.Min, exp.Avg, exp.Sum)) and term.this is col)
                pattern = r"(?i)\b" + term.key + r"\s*\(\s*{}\s*\)"
                nameset = names.values()
            if candidate is None:
                nameset = [
                    unique(
                        n
                        for n in nameset
                        if len(n) > 1
                        and re.search(pattern.replace("{}", re.escape(n), 1), question or "")
                    )
                ]
        require(0 < len(nameset) <= 16)
        for target in nameset:
            script = Script(sql, tree)
            script.rename(col, target)
            fixed = script.finish()
            if candidate is None or candidate == fixed:
                return LocalPatch(sql, fixed, "mentioned_field", 0, col.name, target)
        return None
    except (ValueError, KeyError, IndexError, SqlglotError, RecursionError):
        return None


def _date_spelling(col, table, schema):
    """A date operand with a single omitted internal letter in the catalog."""
    old = fold(col.name)
    if len(old) < 8 or not old.isalpha() or not col.find_ancestor(exp.TimeToStr):
        return []
    possible = {old[:i] + old[i + 1 :] for i in range(1, len(old) - 1)}
    return [
        x
        for x in schema.columns[table]
        if fold(x) in possible
        and (schema.types.get((table, x)) or "").upper() in {"DATE", "DATETIME", "TIMESTAMP"}
    ]


def spelling(script, tree, refs, schema):
    """Keep the same physical role for a unique punctuation-only spelling."""
    blocks, error = scope_sources(tree, True)
    if error or not refs:
        return False
    edits = []
    for c in refs:
        table = _role(blocks, c, schema)
        if table is None or c.find_ancestor(exp.Join, exp.Select) is not c.find_ancestor(
            exp.Select
        ):
            return False
        key = _canonical(c.name)
        candidates = [x for x in schema.columns[table.name] if key and _canonical(x) == key]
        if not candidates and c.table and len(key) >= 3:
            qualified = _canonical(table.name) + key
            candidates = [
                x
                for x in schema.columns[table.name]
                if _canonical(x) == qualified and re.search(r"[-_ ]", x)
            ]
        if not candidates:
            candidates = _date_spelling(c, table.name, schema)
        if len(candidates) != 1:
            return False
        edits.append((c, candidates[0]))
    for c, new in edits:
        script.rename(c, new)
    return True


def linked_variant(col, anchor, graph, occupied, schema, *, output_spelling=False):
    """One explicit compound name or a confirmable numeric abbreviation."""
    from .edits import unique

    block = col.find_ancestor(exp.Select)
    require(not block.find_ancestor(exp.SetOperation, exp.Subquery, exp.CTE))
    require(len(list(block.find_all(exp.Select))) == 1)
    require(all(fold(col.name) not in fields(schema, t) for t in schema.columns))
    edges = [e for e in graph.get(anchor.table, ()) if e.target not in occupied]
    if output_spelling and col.parent is block and col.table:
        # A projection may use an unpunctuated spelling of the only field
        # reachable through a single, comparison-unique lookup.
        key = _canonical(col.name)
        matches = [
            (edge, name)
            for edge in edges
            for name in schema.columns[edge.target]
            if key and _canonical(name) == key
        ]
        if matches:
            from .keys import key_affinity

            edge, name = unique(matches)
            keys = schema.dialect_metadata.get("comparison_keys", {})
            kind = key_affinity(schema, (edge.source, edge.left))
            require(edge.source in keys and edge.right in keys.get(edge.target, ()))
            require(kind and kind == key_affinity(schema, (edge.target, edge.right)))
            require(all(_canonical(x) != key for t in occupied for x in schema.columns[t]))
            return edge, name, False
    prefix = fold(anchor.table) + "_"
    if fold(col.name).startswith(prefix) and col.parent is block:
        short = fold(col.name)[len(prefix) :]
        require(len(short) > 2 and all(short not in fields(schema, t) for t in occupied))
        edge = unique(e for e in edges if short in fields(schema, e.target))
        return edge, fields(schema, edge.target)[short], False
    cmp = col.parent
    require(isinstance(cmp, (exp.GT, exp.GTE, exp.LT, exp.LTE)) and cmp.left is col)
    require(isinstance(cmp.right, exp.Literal) and cmp.right.is_number)
    require(cmp.find_ancestor(exp.Where, exp.Select) is block.args.get("where"))
    parts = re.split(r"[_ ]|(?<=[a-z])(?=[A-Z])", col.name)
    require(len(parts) > 1 and parts[-1].isalpha())
    word = fold(parts[-1])
    edge, name = unique(
        (e, f)
        for e in edges
        for f in schema.columns[e.target]
        if f.isalpha()
        and f.isupper()
        and 3 <= len(f) < len(word)
        and word.startswith(fold(f))
        and (schema.types.get((e.target, f)) or "").upper()
        in {"INTEGER", "REAL", "FLOAT", "INT", "NUMERIC"}
    )
    return edge, name, True


def hyphenated(script, tree, uses, schema):
    """Two missing tokens, a literal hyphen, and exactly one catalog field."""
    from postsqlfix.repair.scoped_roles import sources
    from postsqlfix.validation.bindings import expression_path
    from postsqlfix.repair.structural_frame import at_path
    from .edits import unique

    roles = sources(tree, schema)
    require(roles and len({fold(r.name) for r in roles}) == len(roles))
    require(len(list(tree.find_all(exp.Select))) == 1)
    aliases = {fold(x.alias) for x in tree.expressions if x.alias}
    pairs = {id(c.parent): c.parent for c in uses}
    addresses = {id(c) for c in uses}
    for term in pairs.values():
        require(isinstance(term, exp.Sub) and not term.find_ancestor(exp.Join))
        a, b = term.left, term.right
        require(id(a) in addresses and id(b) in addresses and not b.table)
        role = unique(r for r in roles if not a.table or fold(a.table) == fold(r.name))
        names = fields(schema, role.table)
        require(all(fold(b.name) not in fields(schema, r.table) for r in roles))
        for part in (a, b):
            require(not part.this.quoted and re.fullmatch("[A-Za-z][A-Za-z0-9_]*", part.name))
            require(fold(part.name) not in names and fold(part.name) not in aliases)
        first, stop = script.span(a.this)
        start, last = script.span(b.this)
        require(script.sql[stop:start] == "-")
        combined = names[fold(a.name + "-" + b.name)]
        token = exp.to_identifier(combined, quoted=True)
        new = a.copy()
        new.set("this", token)
        at_path(script.expected, expression_path(term)).replace(new)
        script._put(first, last, token.sql("sqlite"))


def _mentioned_output(sql, tree, roles, cols, question):
    """Map separate missing outputs using separate schema descriptions."""
    from .edits import unique

    require(all(c.table and c.parent is tree for c in cols))
    require(len({fold(c.table) for c in cols}) == 1)
    owner = unique(r for r in roles if fold(r.name) == fold(cols[0].table))
    scope = {fold(name): name for name in owner.columns}
    used = set()
    script = Script(sql, tree)
    sections = re.split(r"[;\n]", fold(question))
    rows = [set(re.findall(r"[a-z_][a-z0-9_]*", part)) for part in sections]
    for c in cols:
        name = fold(c.name)
        require(name not in scope)
        piece = re.split(r"[_ ]+", name)[-1]
        require(piece.isalpha() and len(piece) >= 4)
        # A hint must contain the field description and just one
        # catalog identifier. It supplies no SQL syntax or permissions.
        target = unique(
            {
                x
                for words in rows
                if piece in words or piece + "s" in words
                for x in scope
                if x in words
            }
        )
        require(target not in used)
        used.add(target)
        script.rename(c, scope[target])
    return LocalPatch(sql, script.finish(), "mentioned_field", 0, "", "")


def projection_options(sql, errors, schema, *, defer_if_named=""):
    """Show the fields of an existing role when no relation supplies the name."""
    from postsqlfix.repair.scoped_roles import sources
    from .edits import unique

    if not schema or len(errors) != 1 or errors[0].error_type != "COLUMN_NOT_FOUND":
        return ()
    try:
        tree = single(sql)
        roles = sources(tree, schema)
        require(roles and len(list(tree.find_all(exp.Select))) == 1)
        require(
            not any(
                v
                for k, v in tree.args.items()
                if k not in {"expressions", "from", "from_", "joins", "where", "limit"}
            )
        )
        col = unique(c for *_, c in _sites(tree, errors, fold))
        require(plain_column(col) and col.table and unique(tree.expressions) is col)
        require(all(fold(col.name) not in fields(schema, t) for t in schema.tables))
        source = unique(r for r in roles if fold(r.name) == fold(col.table))
        require(1 < len(source.columns) <= 8)
        # Preserve a first direct repair when the question already
        # names a field. A failed attempt can still request the menu.
        if defer_if_named and any(
            re.search(r"(?<!\w)" + re.escape(name) + r"(?!\w)", defer_if_named, re.I)
            for name in source.columns
        ):
            return ()
        pk = schema.primary_keys.get(source.table, ())
        result = []
        for name in sorted(source.columns, key=lambda c: (c not in pk, c)):
            script = Script(sql, tree)
            script.rename(col, name)
            hint = source.name + "." + name
            if name in pk:
                hint += " (primary key)" if len(pk) == 1 else " (part of primary key)"
            result.append(LocalPatch(sql, script.finish(), "field_choice", 0, col.name, hint))
        return tuple(result)
    except (ValueError, KeyError, IndexError, SqlglotError, RecursionError):
        return ()


def mentioned_binding(sql, errors, schema, question):
    """Evidence may rank visible columns, never add a writable site."""
    from .edits import unique
    from postsqlfix.repair.scoped_roles import sources

    if not question or any(
        e.error_type != "COLUMN_NOT_FOUND" or e.context.get("diagnostic_only") for e in errors
    ):
        return None
    try:
        tree = single(sql)
        require(len(list(tree.find_all(exp.Select))) == 1)
        roles = sources(tree, schema)
        cols = list({id(c): c for *_, c in _sites(tree, errors, fold)}.values())
        if len(cols) > 1:
            return _mentioned_output(sql, tree, roles, cols, question)
        col = unique(cols)
        require(plain_column(col) and not col.find_ancestor(exp.Join, exp.Predicate))
        role = unique(r for r in roles if not col.table or fold(r.name) == fold(col.table))
        original = _canonical(col.name)
        require(len(original) >= 3 and fold(col.name) not in fields(schema, role.table))
        candidates = [c for c in role.columns if _canonical(c).startswith(original)]
        exact = unique(c for c in candidates if fold(c) in fold(question))
        script = Script(sql, tree)
        script.rename(col, exact)
        return LocalPatch(sql, script.finish(), "mentioned_field", 0, col.name, exact)
    except (SqlglotError, ValueError, KeyError, IndexError, RecursionError):
        return None


def visible_binding(sql, errors, schema):
    """Retarget an unresolved scalar read to its only visible provider.

    A comparison between references or a nested scope needs a separate
    relationship witness. This rule is only a proposal.
    """
    from postsqlfix.repair.scoped_roles import sources
    from .edits import unique

    if len(errors) != 1 or errors[0].error_type != "COLUMN_NOT_FOUND":
        return None
    if errors[0].context.get("diagnostic_only"):
        return None
    try:
        tree = single(sql)
        roles = sources(tree, schema)
        require(len(roles) > 1 and len(list(tree.find_all(exp.Select))) == 1)
        sites = list(_sites(tree, errors, fold))
        require(sites and len(sites) == len(errors[0].context["edit_sites"]))
        script = Script(sql, tree)
        for *_, col in sites:
            require(plain_column(col) and col.table and not col.find_ancestor(exp.Join))
            require(not col.find_ancestor(exp.Predicate))
            source = unique(r for r in roles if fold(r.name) == fold(col.table))
            target = unique(r for r in roles if fold(col.name) in fields(schema, r.table))
            require(source is not target)
            script.bind(col, quote(target.name, col.name))
        return LocalPatch(sql, script.finish(), "visible_provider", 0, "", "")
    except (SqlglotError, ValueError, KeyError, IndexError, RecursionError):
        return None


def _joined_value(tree, col, value, schema, executor):
    """One bounded read over the same inner joins. Only test exported text fields."""
    from postsqlfix.repair.scoped_roles import sources
    from .paths import _clean
    from .edits import unique

    roles = sources(tree, schema)
    require(1 < len(roles) <= 6 and _clean(tree))
    require(len(list(tree.find_all(exp.Select))) == 1)
    require(len({fold(r.name) for r in roles}) == len(roles))
    require(len({fold(r.table) for r in roles}) == len(roles))
    require(all(r.table in schema.dialect_metadata.get("comparison_keys", {}) for r in roles))
    require(col.table and any(fold(r.name) == fold(col.table) for r in roles))
    require(all(fold(col.name) not in fields(schema, r.table) for r in roles))
    require(not any(fold(e.alias) == fold(col.name) for e in tree.expressions))
    for step, j in enumerate(tree.args["joins"], 1):
        on = j.args["on"]
        require(isinstance(on, exp.EQ))
        require(all(plain_column(c) and c.table for c in (on.left, on.right)))
        pair = [
            unique(
                r
                for r in roles[: step + 1]
                if fold(r.name) == fold(c.table) and fold(c.name) in fields(schema, r.table)
            )
            for c in (on.left, on.right)
        ]
        require(pair[0] != pair[1] and roles[step] in pair)
    candidates = [
        (r.name, name)
        for r in roles
        for name in sorted(r.columns)
        if (schema.types.get((r.table, name)) or "")
        .upper()
        .startswith(("TEXT", "VARCHAR", "CHAR", "CLOB", "DATE", "TIME"))
    ]
    require(0 < len(candidates) <= 96)
    probe = exp.Select()
    for k in ("from", "from_"):
        if tree.args.get(k):
            probe.set(k, tree.args[k].copy())
    probe.set("joins", [j.copy() for j in tree.args["joins"]])
    for role, name in candidates:
        test = exp.EQ(this=quote(role, name), expression=value.copy())
        flag = exp.Case(
            ifs=[exp.If(this=test, true=exp.Literal.number(1))], default=exp.Literal.number(0)
        )
        probe.append("expressions", exp.Max(this=flag))
    rows, err = executor.execute(probe.sql("sqlite"), timeout=2)
    require(not err and rows and len(rows) == 1 and len(rows[0]) == len(candidates))
    require(all(v in (0, 1) for v in rows[0]) and rows[0].count(1) == 1)
    return candidates[rows[0].index(1)]


def filter_binding(sql, errors, schema, executor, *, joined=False):
    """One value witness ranks an already writable WHERE slot.

    A failed or inconclusive probe grants nothing. Never feed this result
    to the verifier as a reference SQL or as an execution receipt.
    """
    from postsqlfix.repair.repair_executor import SQLiteExecutor

    if type(executor) is not SQLiteExecutor or len(errors) != 1:
        return None
    if errors[0].error_type != "COLUMN_NOT_FOUND" or errors[0].context.get("diagnostic_only"):
        return None
    try:
        tree = single(sql)
        sites = list(_sites(tree, errors, fold))
        require(len(sites) == 1)
        col = sites[0][-1]
        eq = col.parent
        require(plain_column(col) and isinstance(eq, exp.EQ))
        require(isinstance(eq.find_ancestor(exp.Select, exp.Where), exp.Where))
        value = eq.right if col is eq.left else eq.left
        require(isinstance(value, exp.Literal) and value.is_string and value.this.strip())
        blocks, error = scope_sources(tree, True)
        require(not error)
        scope = next((s for s in blocks if s.expression is col.find_ancestor(exp.Select)), None)
        require(scope is not None)
        if joined and len(blocks[scope]) > 1:
            role, dest = _joined_value(tree, col, value, schema, executor)
            script = Script(sql, tree)
            script.bind(col, quote(role, dest))
            return LocalPatch(sql, script.finish(), "value_binding", 0, col.name, dest)
        require(len(blocks[scope]) == 1)
        table = _role(blocks, col, schema)
        require(table and table.name in schema.dialect_metadata.get("comparison_keys", {}))
        columns = sorted(schema.columns[table.name])
        require(1 < len(columns) <= 64)
        # One aggregate row, one bounded scan. No candidate SQL is executed
        # here, and no database values leave this scope.
        lhs = [quote("_probe", c).sql("sqlite") for c in columns]
        rhs = exp.Literal.string(value.this).sql("sqlite")
        probes = ", ".join(f"MAX(CASE WHEN {x} = {rhs} THEN 1 ELSE 0 END)" for x in lhs)
        relation = exp.to_identifier(table.name, quoted=True).sql("sqlite")
        rows, err = executor.execute(f'SELECT {probes} FROM main.{relation} AS "_probe"', timeout=2)
        require(err is None and rows and len(rows) == 1 and len(rows[0]) == len(columns))
        answers = rows[0]
        require(all(v in (0, 1) for v in answers) and answers.count(1) == 1)
        dest = columns[answers.index(1)]
        script = Script(sql, tree)
        script.bind(col, quote(table.alias_or_name, dest))
        return LocalPatch(sql, script.finish(), "value_binding", 0, col.name, dest)
    except (SqlglotError, ValueError, KeyError, IndexError, RecursionError):
        return None
