"""Source-derived spelling repairs for SQLite. Never render the surrounding query."""

from sqlglot import Dialect, exp
from sqlglot.errors import SqlglotError
from sqlglot.tokens import TokenType as T


def delimit_tables(sql, schema, configured):
    """Quote a reserved physical role and its references, without re-rendering SQL."""
    from postsqlfix.core.cqs import sqlite_name as fold
    from postsqlfix.validation.bindings import expression_path
    from postsqlfix.repair.structural_frame import at_path
    from .edits import Script, require, single

    if not schema or not configured:
        return sql
    names = {fold(t) for t in configured}
    physical = {fold(t) for t in schema.tables}
    names &= physical
    if not names or not any(n in fold(sql) for n in names):
        return sql
    try:
        tree = single(sql)
        require(not tree.find(exp.CTE))
        script = Script(sql, tree)
        for block in tree.find_all(exp.Select):
            local = {
                fold(t.name)
                for t in block.find_all(exp.Table)
                if t.find_ancestor(exp.Select) is block
                and not t.db
                and not t.catalog
                and fold(t.name) in names
            }
            for node in block.find_all(exp.Identifier):
                if (
                    node.quoted
                    or fold(node.name) not in local
                    or node.find_ancestor(exp.Select) is not block
                ):
                    continue
                if not (
                    (isinstance(node.parent, exp.Table) and node.arg_key == "this")
                    or (
                        isinstance(node.parent, exp.Column)
                        and node.arg_key == "table"
                        and len(node.parent.parts) == 2
                    )
                ):
                    continue
                start, end = script.span(node)
                require(sql[start:end] == node.name)
                copy = at_path(script.expected, expression_path(node))
                copy.set("quoted", True)
                script._put(start, end, copy.sql("sqlite"))
        return script.finish() if script.edits else sql
    except (ValueError, KeyError, IndexError, RecursionError, SqlglotError):
        return sql


def escaped_literal(sql):
    """A single backslash apostrophe inside a word, confirmed by retokenizing."""
    if sql.count("\\") != 1 or any(s in sql for s in ("--", "/*", "*/")):
        return None
    i = sql.find("\\'")
    if i <= 0 or i + 2 >= len(sql) or not (sql[i - 1].isalpha() and sql[i + 2].isalpha()):
        return None
    fixed = sql[:i] + "'" + sql[i + 1 :]
    lexer = Dialect.get_or_raise("sqlite")
    try:
        lexer.tokenize(sql)
        return None
    except SqlglotError:
        pass
    try:
        tokens = lexer.tokenize(fixed)
    except SqlglotError:
        return None
    if any(t.token_type == T.SEMICOLON for t in tokens[:-1]):
        return None
    for token in tokens:
        if token.token_type == T.STRING and token.start < i < token.end:
            if sql[token.start] == sql[token.end] == "'" and token.text == (
                sql[token.start + 1 : i] + sql[i + 1 : token.end]
            ):
                return fixed
    return None


_FIELD = {T.VAR, T.IDENTIFIER, T.DATE}
_PARTS = {"YEAR": "%Y", "MONTH": "%m", "DAY": "%d"}


def _atom(sql, args, start, current):
    """Date expressions here must be repeatable. E.g. never duplicate a UDF."""
    if start >= len(args):
        return None, start
    t = args[start]
    if t.token_type == T.CURRENT_DATE:
        return sql[t.start : t.end + 1], start + 1
    if (
        current
        and t.token_type == T.VAR
        and t.text.upper() == "CURDATE"
        and [x.token_type for x in args[start + 1 : start + 3]] == [T.L_PAREN, T.R_PAREN]
    ):
        return "CURRENT_DATE", start + 3
    if t.token_type == T.STRING and sql[t.start] == "'":
        return sql[t.start : t.end + 1], start + 1
    if t.token_type not in _FIELD:
        return None, start
    i = start + 1
    if i < len(args) and args[i].token_type == T.DOT:
        if i + 1 >= len(args) or args[i + 1].token_type not in _FIELD:
            return None, start
        i += 2
    return sql[t.start : args[i - 1].end + 1], i


def _number(part, value):
    return f"CAST(strftime('{_PARTS[part]}', {value}) AS INTEGER)"


def _years(a, b):
    # Count completed anniversaries in either direction, including NULL.
    y0, y1 = _number("YEAR", a), _number("YEAR", b)
    m0, m1 = (f"strftime('%m-%d %H:%M:%f', {d})" for d in (a, b))
    return (
        f"({y1} - {y0} - CASE WHEN {y1}>{y0} AND {m1}<{m0} THEN 1 "
        f"WHEN {y1}<{y0} AND {m1}>{m0} THEN -1 ELSE 0 END)"
    )


def _calendar(sql, name, args, formats, current):
    if not args or args[0].token_type != T.L_PAREN:
        return None
    part = name
    pos = 1
    if name in ("EXTRACT", "TIMESTAMPDIFF"):
        separator = T.FROM if name == "EXTRACT" else T.COMMA
        if [t.token_type for t in args[1:3]] != [T.VAR, separator]:
            return None
        part = args[1].text.upper()
        if part not in _PARTS or (name == "TIMESTAMPDIFF" and part != "YEAR"):
            return None
        pos = 3
    a, pos = _atom(sql, args, pos, current)
    if not a or pos >= len(args):
        return None
    if name in ("DATE_FORMAT", "DATEDIFF", "TIMESTAMPDIFF"):
        if args[pos].token_type != T.COMMA or pos + 1 >= len(args):
            return None
        if name == "DATE_FORMAT":
            fmt = args[pos + 1]
            if fmt.token_type != T.STRING or sql[fmt.start] != "'" or fmt.text not in formats:
                return None
            if fmt.text not in ("%Y", "%Y-%m", "%Y-%m-%d"):
                return None
            expr = f"strftime('{fmt.text}', {a})"
            pos += 2
        else:
            b, pos = _atom(sql, args, pos + 1, current)
            if not b:
                return None
            if name == "DATEDIFF":
                expr = f"CAST(julianday(date({a})) - julianday(date({b})) AS INTEGER)"
            else:
                expr = _years(a, b)
    elif part in _PARTS:
        expr = _number(part, a)
    else:
        return None
    if pos < len(args) and args[pos].token_type == T.R_PAREN:
        return args[pos].end + 1, expr
    return None


def year_calls(sql, *, functions=None, formats=("%Y",)):
    """Token addresses, including quoted fields. Leave the rest of the text intact."""
    try:
        tokens = Dialect.get_or_raise("sqlite").tokenize(sql)
    except SqlglotError:
        return None
    if functions is None:
        functions = {"YEAR", "EXTRACT", "DATE_FORMAT", "CURDATE"}
    edits = []
    for i, token in enumerate(tokens):
        if token.token_type != T.VAR or (i and tokens[i - 1].token_type == T.DOT):
            continue
        if edits and token.start < edits[-1][1]:
            continue
        name = token.text.upper()
        if name not in functions:
            continue
        edit = _calendar(sql, name, tokens[i + 1 : i + 13], formats, "CURDATE" in functions)
        if edit:
            end, text = edit
            if not any(mark in sql[token.start : end] for mark in ("--", "/*")):
                edits.append((token.start, end, text))
    for start, end, expr in reversed(edits):
        sql = sql[:start] + expr + sql[end:]
    return sql if edits else None


def spelling_patch(sql, errors, config, schema=None):
    from postsqlfix.repair.local_patch import LocalPatch

    kinds = {e.error_type for e in errors if not e.context.get("diagnostic_only")}
    marks = {
        e.context.get("sqlite_token")
        for e in errors
        if not e.context.get("diagnostic_only") and e.error_type != "DIVISION_BY_ZERO_RISK"
    }
    if "qualifier" in marks and config.structural_rules.get("foreign_qualifier"):
        from .completion import foreign_qualifier

        fixed = foreign_qualifier(sql, schema)
    elif marks == {"interval"}:
        from .completion import elapsed

        fixed = elapsed(sql, schema, config.native_rules.get("timedelta_fields", ()))
    elif marks and marks <= {"cast", "source"}:
        fixed = sql
        if "source" in marks and config.structural_rules.get("quote_reserved_sources"):
            fixed = delimit_tables(sql, schema, config.native_rules.get("reserved_table_names", ()))
        if "cast" in marks and config.structural_rules.get("explicit_casts"):
            from postsqlfix.diagnostics.dialect.sqlite import postfix_casts
            from .edits import Script, single

            try:
                tree = single(fixed)
                script = Script(fixed, tree)
                for start, end, stop, typ in postfix_casts(
                    tree, fixed, config.native_rules.get("cast_types")
                ):
                    script._put(start, stop, f"CAST({fixed[start:end]} AS {typ})")
                fixed = script.finish()
            except (ValueError, SqlglotError, KeyError, IndexError, RecursionError):
                return None
        if fixed == sql:
            return None
    elif kinds == {"PARSE_ERROR"}:
        fixed = (
            escaped_literal(sql) if config.structural_rules.get("repair_literal_escape") else None
        )
        if not fixed and config.structural_rules.get("restore_cte_header"):
            from .input import restore_cte_header

            fixed = restore_cte_header(sql, schema)
        if not fixed and config.structural_rules.get("scalar_in_list"):
            from .input import scalar_list

            fixed = scalar_list(sql)
    elif "DIALECT_ISSUE" in kinds and config.structural_rules.get("repair_year_calls"):
        metadata = getattr(schema, "dialect_metadata", {})
        available = metadata.get("signatures", {})
        allowed = {name for name in config.incompatible_functions if name.lower() not in available}
        fixed = year_calls(
            sql, functions=allowed, formats=config.native_rules.get("date_formats", ())
        )
    else:
        return None
    if fixed:
        return LocalPatch(sql, fixed, "sqlite_spelling", 0, "", "")
