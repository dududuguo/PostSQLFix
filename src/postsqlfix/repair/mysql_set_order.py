"""Keep the output positions used by MySQL's global UNION ORDER BY."""

from sqlglot import exp
from sqlglot.errors import SqlglotError

from postsqlfix.analysis.mysql_lookup import quote
from postsqlfix.core.sql_parser import parse_mysql_query
from postsqlfix.repair.frame import _binding_match, _binding_targets


def _keys(old, new):
    if (
        not isinstance(old, exp.Union)
        or not isinstance(new, exp.Union)
        or not isinstance(old.left, exp.Select)
        or not isinstance(new.left, exp.Select)
        or len(old.selects) != len(new.selects)
        or any(x.is_star for x in old.selects)
    ):
        return set()
    order = old.args.get("order")
    if not order:
        return set()
    labels = [x.output_name.casefold() for x in old.selects]
    return {
        term.this.name.casefold()
        for term in order.expressions
        if isinstance(term.this, exp.Column)
        and len(term.this.parts) == 1
        and labels.count(term.this.name.casefold()) == 1
    }


def _simple_pair(before, after, targets):
    if not isinstance(after, exp.Column) or after.is_star or not before.output_name:
        return False
    if isinstance(before, exp.Alias):
        return isinstance(before.this, exp.Column)
    return isinstance(before, exp.Column) and id(before) in targets and before.name != after.name


def seal(sql, candidate, errors):
    """Decorate a proposal before charging it. The monitor rechecks it independently."""
    if not candidate or "union" not in sql.lower():
        return candidate
    try:
        before, after = parse_mysql_query(sql), parse_mysql_query(candidate)
        keys = _keys(before, after)
        if not keys or not _binding_match(before.args.get("order"), after.args.get("order"), {}):
            return candidate
        targets = _binding_targets(
            before, [e for e in errors if not e.context.get("diagnostic_only")]
        )
        edits = []
        expected = after.copy()
        for i, (a, b) in enumerate(zip(before.selects, after.selects)):
            if a.output_name.casefold() not in keys or not _simple_pair(a, b, targets):
                continue
            pos = b.this.meta["end"] + 1
            edits.append((pos, " AS " + quote(a.output_name)))
            slot = expected.selects[i]
            slot.replace(exp.alias_(slot.copy(), a.output_name, quoted=True))
        if not edits:
            return candidate
        result = candidate
        for i, text in sorted(edits, reverse=True):
            result = result[:i] + text + result[i:]
        return result if _binding_match(expected, parse_mysql_query(result), {}) else candidate
    except (SqlglotError, TypeError, ValueError, KeyError, IndexError, RecursionError):
        return candidate


def binding_view(old, new, errors):
    """Undo only the witnessed AS wrapper for the ordinary binding comparison.

    For each used label the entire vector of matching positions must be
    unchanged. A name captured by another position is also a violation.
    """
    keys = _keys(old, new)
    if not keys:
        return new
    targets = _binding_targets(old, [e for e in errors if not e.context.get("diagnostic_only")])
    erase = []
    for i, (a, b) in enumerate(zip(old.selects, new.selects)):
        left, right = a.output_name.casefold(), b.output_name.casefold()
        if left != right and (left in keys or right in keys):
            return None
        if (
            left in keys
            and isinstance(a, exp.Column)
            and isinstance(b, exp.Alias)
            and b.alias == a.name
            and _simple_pair(a, b.this, targets)
        ):
            erase.append(i)
    if not erase:
        return new
    result = new.copy()
    for i in erase:
        item = result.selects[i]
        item.replace(item.this.copy())
    return result
