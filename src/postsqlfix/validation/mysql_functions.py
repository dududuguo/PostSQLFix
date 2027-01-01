"""MySQL function observations. A catalog hint has no write authority."""

import re
from collections import Counter
from dataclasses import dataclass
from functools import lru_cache

from sqlglot import Dialect, exp
from sqlglot.errors import SqlglotError

from postsqlfix.diagnostics.error_model import ErrorLevel, ValidationError

# Only a simple, unquoted call can match an engine receipt. Names and syntax
# are taken from the source: SQLGlot normalizes several of these functions.
_RECEIPT = re.compile(
    r"(1305|1630) \(42000\): FUNCTION (?:[a-z0-9_$-]+\.)?([a-z_][a-z0-9_]*) does not exist"
    r"(?:\. Check the 'Function Name Parsing and Resolution' section in the Reference Manual)?",
    re.I | re.ASCII,
)
_ARITY = re.compile(
    r"1582 \(42000\): Incorrect parameter count in the call to native function '([a-z_][a-z0-9_]*)'",
    re.I | re.ASCII,
)
_IDENT = r"(?:[A-Za-z_][A-Za-z0-9_$]*|`[A-Za-z_][A-Za-z0-9_$]*`)"
_COLUMN = re.compile(rf"{_IDENT}(?:\.{_IDENT})?")
_DATE = re.compile(r"'\d{4}-\d\d-\d\d(?: \d\d:\d\d:\d\d)?'", re.ASCII)
_FORMATS = {
    "'YYYY'": "%Y",
    "'YYYY-MM'": "%Y-%m",
    "'YYYY-MM-DD'": "%Y-%m-%d",
    "'YYYY-MM-DD HH24:MI:SS'": "%Y-%m-%d %H:%i:%s",
}


def route(registered, bare, isolated, confirmed, unique, supported):
    """Determine whether this candidate has enough evidence."""
    if not registered or not bare:
        return "ignore"
    return "propose" if isolated and confirmed and unique and supported else "diagnose"


@dataclass(frozen=True)
class Call:
    name: str
    code: int
    start: int
    opening: int
    end: int
    args: tuple
    unique: bool
    occurrences: int = 1


@lru_cache(maxsize=32)
def _prefilter(names, spacing):
    patterns = []
    for group, suffix in ((names, r"\b"), (spacing, r"\b(?!\()")):
        if group:
            patterns.append(r"\b(?:" + "|".join(map(re.escape, sorted(group))) + ")" + suffix)
    return re.compile("|".join(patterns) or r"(?!)", re.I | re.ASCII)


def calls(sql, config, tree):
    names = frozenset(config.incompatible_functions) | config.native_call_arity.keys()
    # The common COUNT(...) / SUM(...) case needs no second tokenization.
    if not _prefilter(frozenset(names), config.native_call_spacing).search(sql):
        return
    names = names | config.native_call_spacing
    tokens = Dialect.get_or_raise("mysql").tokenize(sql)
    identifiers = {i.meta.get("start") for i in tree.find_all(exp.Identifier)}
    # Collect the matched parentheses and outer argument separators in one pass.
    stack, spans = [], {}
    for j, t in enumerate(tokens):
        kind = t.token_type.name
        if kind == "L_PAREN":
            stack.append((j, []))
        elif kind == "COMMA" and stack:
            stack[-1][1].append(t.start)
        elif kind == "R_PAREN" and stack:
            index, separators = stack.pop()
            spans[index] = (separators, t)
    # Engine messages name a function, not a span. Count quoted and qualified
    # names too: a failure at db.f() must not authorize editing a separate f().
    occurrences = Counter(tokens[i - 1].text.upper() for i in spans if i)
    for i, t in enumerate(tokens[:-1]):
        name = t.text.upper()
        if name not in names or i + 1 not in spans:
            continue
        bare = (
            t.token_type.name == "VAR"
            and t.text.isascii()
            and t.start not in identifiers
            and sql[t.start : t.end + 1].upper() == name
            and (
                not i
                or tokens[i - 1].token_type.name
                not in {"DOT", "PARAMETER", "SESSION_PARAMETER", "AS", "WITH", "RECURSIVE"}
            )
        )
        if not bare:
            continue
        opening = tokens[i + 1].start
        commas, close = spans[i + 1]
        ends = [opening, *commas, close.start]
        args = tuple(sql[a + 1 : b].strip() for a, b in zip(ends, ends[1:]))
        if args == ("",):
            args = ()
        if name in config.incompatible_functions:
            code = 1305
        elif name in config.native_call_spacing and t.end + 1 < opening:
            code = 1630
        elif name in config.native_call_arity and len(args) != config.native_call_arity[name]:
            code = 1582
        else:
            continue
        yield Call(
            name,
            code,
            t.start,
            opening,
            close.end + 1,
            args,
            occurrences[name] == 1,
            occurrences[name],
        )


def hints(sql, config, tree):
    for call in calls(sql, config, tree):
        yield ValidationError(
            layer="beta",
            component="EXPRESSION",
            target=call.name,
            error_type="MYSQL_FUNCTION_HINT",
            level=ErrorLevel.WARNING,
            message=f"Check {call.name} against the current MySQL session.",
            context={"function_site": call.start, "mysql_errno": call.code},
        )


def _render(name, rule, args):
    """Closed set of renderers. Never execute prose from the YAML alternative."""
    if len(args) == 1 and (name, rule) == ("TO_TIMESTAMP", "epoch_seconds"):
        if re.fullmatch(r"[0-9]{1,10}", args[0]) and int(args[0]) <= 2147483647:
            return f"FROM_UNIXTIME({args[0]})"
    if len(args) != 2:
        return None
    a, b = args
    if (name, rule) == ("STRING_AGG", "group_concat"):
        if _COLUMN.fullmatch(a) and re.fullmatch(r"'[^'\\\r\n]*'", b):
            return f"GROUP_CONCAT({a} SEPARATOR {b})"
    if (name, rule) == ("TO_CHAR", "format_date") and (_COLUMN.fullmatch(a) or _DATE.fullmatch(a)):
        if b in _FORMATS:
            return f"DATE_FORMAT({a}, '{_FORMATS[b]}')"
    if (name, rule) == ("TO_DATE", "parse_date") and (_COLUMN.fullmatch(a) or _DATE.fullmatch(a)):
        if b == "'YYYY-MM-DD'":
            return f"STR_TO_DATE({a}, '%Y-%m-%d')"
    if not (_COLUMN.fullmatch(b) or _DATE.fullmatch(b)):
        return None
    if (name, rule) == ("DATE_PART", "extract_part") and a.lower() in (
        "'year'",
        "'month'",
        "'day'",
    ):
        return f"EXTRACT({a[1:-1].upper()} FROM {b})"
    if (name, rule) == ("DATE_TRUNC", "truncate_date"):
        mask = {"'year'": "%Y-01-01", "'month'": "%Y-%m-01", "'day'": "%Y-%m-%d"}.get(a.lower())
        if mask:
            return f"CAST(DATE_FORMAT({b}, '{mask}') AS DATETIME)"
    return None


def _edit(sql, call, config):
    name = call.name
    gap = sql[call.start + len(name) : call.opening]
    if gap.strip(" \t\r\n"):
        return None
    if call.code == 1630 and gap:
        return (call.start + len(name), call.opening, "")
    if call.code != 1305:
        return None
    spec = config.incompatible_functions.get(name, {})
    if spec.get("severity") != "error":
        return None
    if name == "STRFTIME" and spec.get("repair") == "reversed_date_format":
        if len(call.args) != 2:
            return None
        mask, value = call.args
        if mask not in {f"'{m}'" for m in spec.get("formats", ())}:
            return None
        if not (_COLUMN.fullmatch(value) or _DATE.fullmatch(value)):
            return None
        replacement = f"DATE_FORMAT({value}, {mask})"
    else:
        replacement = _render(name, spec.get("repair"), call.args)
    if replacement:
        return (call.start, call.end, replacement)
    return None


def _batch(sql, calls, config):
    """One confirmed absent function, with no hidden or unsupported occurrence."""
    first = calls[0]
    spec = config.incompatible_functions.get(first.name, {})
    if not spec.get("batch") or first.code != 1305 or first.occurrences != len(calls):
        return None
    start = cursor = first.start
    parts = []
    for call in calls:
        edit = _edit(sql, call, config)
        if not edit or edit[0] < cursor:
            return None
        parts.extend((sql[cursor : edit[0]], edit[2]))
        cursor = edit[1]
    return start, cursor, "".join(parts)


def _detail(error):
    if not isinstance(error, str):
        return None
    return error.removeprefix("Error executing SQL:").strip()


def receipt(error):
    detail = _detail(error)
    if not detail:
        return None
    m = _RECEIPT.fullmatch(detail)
    if m:
        return int(m[1]), m[2].upper()
    m = _ARITY.fullmatch(detail)
    if m:
        return 1582, m[1].upper()
    return None


def confirmed_issue(sql, config, failure, observed):
    """Reconstruct from the original SQL, never from model or caller diagnostics."""
    key = receipt(failure)
    # The wrapper is optional. Comparing only (errno, name) would discard
    # the database qualifier and allow a stale receipt from a different DB.
    if not key or _detail(observed) != _detail(failure):
        return None
    from postsqlfix.core.sql_parser import parse_mysql_query

    try:
        found = list(calls(sql, config, parse_mysql_query(sql)))
    except (SqlglotError, ValueError, RecursionError):
        return None
    matches = [c for c in found if (c.code, c.name) == key]
    if not matches:
        return None
    call = matches[0]
    edit = _edit(sql, call, config)
    # calls() has already excluded unregistered and non-bare names.
    decision = route(
        True,
        True,
        len(found) == 1,
        receipt(observed) == key,
        call.unique and len(matches) == 1,
        edit is not None,
    )
    context = {"mysql_errno": call.code, "function_site": call.start}
    if decision == "propose":
        context["mysql_edit"] = edit
    elif len(found) == len(matches) > 1:
        batch = _batch(sql, matches, config)
        if batch:
            context["mysql_edit"] = batch
    return ValidationError(
        layer="beta",
        component="EXPRESSION",
        target=call.name,
        error_type="MYSQL_FUNCTION_FAILURE",
        message=f"MySQL {call.code} for {call.name}.",
        suggestion="Apply only the prescribed local edit."
        if "mysql_edit" in context
        else "No unique supported local edit. Preserve the query.",
        context=context,
    )
