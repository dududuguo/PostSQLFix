"""Reconstruct typed, source-local edits from a fresh MySQL error.

SQLGlot can print CAST(x AS INT) as a legal SIGNED call. The source token,
the server's reported site and the independently parsed cast must all agree.
"""

import re

from sqlglot import Dialect, exp
from sqlglot.errors import SqlglotError

from postsqlfix.core.sql_parser import parse_mysql_query
from postsqlfix.diagnostics.error_model import ValidationError
from postsqlfix.repair.property_derivation import signature_rows, sole
from postsqlfix.validation.bindings import scope_sources

_SYNTAX = re.compile(
    r"1064 \(42000\): You have an error in your SQL syntax; .*? near '(.+)' at line (\d+)", re.S
)
_JSON = re.compile(
    r"3146 \(22032\): Invalid data type for JSON data in argument 1 to function "
    r"(json_type|json_length|json_depth|json_extract); a JSON string or JSON type is required\.",
    re.ASCII | re.I,
)
# Only these renderer IDs have a SQL implementation. Config may remove one.
_CAST = {"INT": "SIGNED", "INTEGER": "SIGNED", "VARCHAR": "CHAR"}
_EMPTY = ((), ())


def _detail(value):
    return value.removeprefix("Error executing SQL:").strip() if isinstance(value, str) else ""


def possible(sql, config, error):
    if not getattr(config, "structural_rules", {}).get("typed_receipts"):
        return False
    if error is None:
        # Direct callers may not supply a receipt. Probe only likely sites.
        return bool(
            re.search(r"\bJSON_(?:TYPE|DEPTH|LENGTH|EXTRACT)\s*\(", sql, re.I)
            or (
                "CAST" in sql.upper()
                and re.search(r"\bAS\s+(?:INT|INTEGER|VARCHAR)\s*\)", sql, re.I)
            )
        )
    detail = _detail(error)
    return (
        bool(_SYNTAX.fullmatch(detail))
        and "CAST" in sql.upper()
        or bool(_JSON.fullmatch(detail))
        and "JSON_" in sql.upper()
    )


def _cast_edits(sql, config, tree, tokens, receipt):
    """Normalize an explicit target, never infer a cast from 1064 alone."""
    near, line = receipt.groups()
    expected = tree.copy()
    by_end = {
        c.this.this.meta.get("end"): c
        for c in expected.find_all(exp.Cast)
        if isinstance(c.this, exp.Column) and not c.this.is_star
    }
    edits = []
    spelling = None
    for i, t in enumerate(tokens):
        raw = sql[t.start : t.end + 1].upper()
        if (
            raw not in _CAST
            or i < 4
            or i + 1 >= len(tokens)
            or tokens[i - 1].token_type.name != "ALIAS"
            or tokens[i + 1].token_type.name != "R_PAREN"
        ):
            continue
        cast = by_end.get(tokens[i - 2].end)
        if cast is None:
            continue
        col = cast.this
        start = i - (6 if col.table else 4)
        if (
            col.db
            or col.catalog
            or start < 0
            or tokens[start].text.upper() != "CAST"
            or tokens[start].token_type.name != "VAR"
            or tokens[start + 1].token_type.name != "L_PAREN"
            or start
            and tokens[start - 1].token_type.name == "DOT"
        ):
            return ()
        if not edits:
            # MySQL reports the first bad target. Other sites need their own
            # identical, unambiguous template, not a global text replacement.
            if (
                int(line) != t.line
                or not sql[t.start :].startswith(near)
                or not near.upper().startswith(raw)
                or len(near) <= len(raw)
            ):
                return ()
            spelling = raw
        if spelling != raw:
            return ()
        accepted = [(name, "value", _EMPTY) for name in config.type_casts]
        templates = [
            (name, name, _EMPTY)
            for name, spec in config.type_casts.items()
            if raw in spec.get("substitute_for", ())
        ]
        row = sole(signature_rows((raw, "value", _EMPTY), accepted, templates, ()))
        if row is None or row[0] is None or row[0][0] != _CAST[raw]:
            return ()
        target = row[0][0]
        cast.set("to", parse_mysql_query(f"SELECT CAST(x AS {target})").expressions[0].to.copy())
        edits.append((t.start, t.end + 1, target))
    output = sql
    for a, b, value in reversed(edits):
        output = output[:a] + value + output[b:]
    return edits if edits and parse_mysql_query(output) == expected else ()


def _integer_type(arg, tree, schema):
    if isinstance(arg, exp.Literal) and arg.is_int and 0 <= int(arg.this) < 2**63:
        return "INT"
    if not isinstance(arg, exp.Column) or arg.db or arg.catalog or arg.is_star or schema is None:
        return None
    scopes, bad = scope_sources(tree, schema.lower_case_table_names)
    if bad or len(scopes) != 1:
        return None
    sources = next(iter(scopes.values()))
    if len(sources) != 1:
        return None
    alias, table = next(iter(sources.items()))
    qualifier = arg.table.lower() if schema.lower_case_table_names else arg.table
    if (
        qualifier
        and qualifier != alias
        or not isinstance(table, exp.Table)
        or table.db
        or table.catalog
    ):
        return None
    key = schema.table_key(table.name)
    columns = [c for c in schema.columns.get(key, ()) if c.casefold() == arg.name.casefold()]
    if len(columns) == 1:
        ty = schema.types.get((key, columns[0]), "")
        if isinstance(ty, str):
            return ty.upper()


def _operand_edit(sql, config, tree, tokens, name, schema):
    # The engine identifies a function and argument number, not an occurrence.
    positions = [
        i
        for i, t in enumerate(tokens[:-1])
        if t.text.upper() == name and tokens[i + 1].token_type.name == "L_PAREN"
    ]
    if len(positions) != 1 or not isinstance(tree, exp.Select):
        return ()
    (i,) = positions
    if (
        tokens[i].token_type.name != "VAR"
        or i
        and tokens[i - 1].token_type.name == "DOT"
        or sql[tokens[i].start : tokens[i + 1].start].upper() != name
    ):
        return ()
    # A single scalar input and optionally a fixed path literal. No expression
    # reconstruction or movement of arguments to accommodate a different row.
    j = i + 2
    end = j + (3 if j + 1 < len(tokens) and tokens[j + 1].token_type.name == "DOT" else 1)
    if end >= len(tokens):
        return ()
    rest = _EMPTY
    if tokens[end].token_type.name == "COMMA":
        if end + 2 >= len(tokens) or sql[tokens[end + 1].start : tokens[end + 1].end + 1] != "'$'":
            return ()
        rest = ((), ("path",))
        close = end + 2
    else:
        close = end
    if tokens[close].token_type.name != "R_PAREN":
        return ()
    a, b = tokens[j].start, tokens[end - 1].end + 1
    raw = sql[a:b]
    arg = parse_mysql_query("SELECT " + raw).expressions[0]
    ty = _integer_type(arg, tree, schema)
    rule = config.operand_casts.get("JSON", {})
    accepted = [(op, "JSON", ((), tuple(args))) for op, args in rule.get("calls", {}).items()]
    casts = ("JSON",) if ty and ty in rule.get("from", ()) else ()
    row = sole(signature_rows((name, ty, rest), accepted, (), casts))
    if row != (None, "JSON"):
        return ()
    return [(a, b, f"CAST({raw} AS JSON)")]


def confirmed_issues(sql, schema, config, supplied, observed):
    if not possible(sql, config, observed) or _detail(supplied) != _detail(observed):
        return []
    try:
        tokens = Dialect.get_or_raise("mysql").tokenize(sql)
        tree = parse_mysql_query(sql)
        if (
            not tokens
            or any(t.comments for t in tokens)
            or any(t.text == ";" for t in tokens[:-1])
            or tree.find(exp.Lock, exp.Into, exp.Placeholder, exp.Parameter)
            or any(w.args.get("recursive") for w in tree.find_all(exp.With))
            or "@" in sql
        ):
            return []
        detail = _detail(observed)
        if syntax := _SYNTAX.fullmatch(detail):
            name, code = "CAST", 1064
            edits = _cast_edits(sql, config, tree, tokens, syntax)
        elif bad_type := _JSON.fullmatch(detail):
            name, code = bad_type[1].upper(), 3146
            edits = _operand_edit(sql, config, tree, tokens, name, schema)
        else:
            return []
        return [
            ValidationError(
                layer="beta",
                component="EXPRESSION",
                target=name,
                error_type="MYSQL_FUNCTION_FAILURE",
                message=f"MySQL {code} for {name}.",
                suggestion="Apply only the prescribed local edit.",
                context={"mysql_errno": code, "function_site": e[0], "mysql_edit": e},
            )
            for e in edits
        ]
    except (
        AttributeError,
        KeyError,
        IndexError,
        TypeError,
        RecursionError,
        ValueError,
        SqlglotError,
    ):
        return []
