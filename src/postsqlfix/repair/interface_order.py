"""Order dependent MySQL repairs before proposing a header cut.

Only the same physical CTE may supply both width diagnostics. A plan
is a suggestion; the original frame, monitor and executor still decide.
"""

from dataclasses import dataclass

from sqlglot import exp, tokenize
from sqlglot.errors import SqlglotError

from postsqlfix.core.sql_parser import parse_mysql_query


def pad_first(names, left, right):
    return 0 < left < right and names == right


@dataclass(frozen=True)
class WidthPlan:
    path: tuple
    name: str
    count: int
    start: int | None

    def instruction(self):
        location = (
            f" (last column name ends at character {self.start + 1})"
            if self.start is not None
            else ""
        )
        noun = "expression" if self.count == 1 else "expressions"
        return (
            f"CTE {self.name}{location}: keep its declared column list and right branch unchanged. "
            f"Append {self.count} bare NULL {noun} to the left SELECT list only. "
            "Preserve every existing expression, alias and clause."
        )


def dependency(op, path, errors):
    if not (
        isinstance(op, exp.Union)
        and op.args.get("distinct") is False
        and isinstance(op.this, exp.Select)
        and isinstance(op.expression, exp.Select)
        and isinstance(op.parent, exp.CTE)
        and isinstance(op.parent.parent, exp.With)
        and not op.parent.parent.args.get("recursive")
        and not op.args.get("by_name")
    ):
        return None
    cte = op.parent
    names = cte.alias_column_names
    if not names or len({n.casefold() for n in names}) != len(names):
        return None
    matched = [e for e in errors if e.context.get("scope_path") == path]
    for e in matched:
        if e.error_type != "SET_ARITY_MISMATCH":
            continue
        left, right = e.context.get("left_width"), e.context.get("right_width")
        if (
            type(left) is not int
            or type(right) is not int
            or not pad_first(len(names), left, right)
        ):
            continue
        if any(
            h.error_type == "CTE_COLUMN_ALIAS_MISMATCH"
            and h.context.get("cte") == cte.alias
            and h.context.get("output_width") == left
            for h in matched
        ):
            start = cte.args["alias"].args["columns"][-1].meta.get("end")
            return WidthPlan(path, cte.alias, right - left, start)
    return None


def width_plan(sql, errors):
    from postsqlfix.repair.frame import _at_path

    if not any(e.error_type == "CTE_COLUMN_ALIAS_MISMATCH" for e in errors):
        return None
    for e in errors:
        if e.error_type != "SET_ARITY_MISMATCH":
            continue
        path = e.context.get("scope_path")
        if not path:
            continue
        try:
            node = _at_path(parse_mysql_query(sql), path)
            plan = dependency(node, path, errors)
            if plan:
                return plan
        except (SqlglotError, ValueError, IndexError, RecursionError):
            return None
    return None


def render_padding(sql, errors, plan):
    """Insert after the last projection token, ahead of line comments.
    Reject uncertain token locations and verify the exact edited subtree.
    """
    from postsqlfix.repair.frame import _at_path, _binding_match

    if plan.start is None:
        return None
    try:
        tokens = iter(t for t in tokenize(sql, read="mysql") if t.start > plan.start)
        for expected in ("R_PAREN", "ALIAS", "L_PAREN", "SELECT"):
            if next(tokens).token_type.name != expected:
                return None
        depth = 0
        end = None
        for token in tokens:
            kind = token.token_type.name
            if not depth and kind in {"FROM", "WHERE", "GROUP_BY", "HAVING", "WINDOW", "UNION"}:
                break
            depth += (kind == "L_PAREN") - (kind == "R_PAREN")
            if depth < 0:
                return None
            end = token.end + 1
        if not end:
            return None
        text = sql[:end] + ", NULL" * plan.count + sql[end:]
        expected = parse_mysql_query(sql).copy()
        op = _at_path(expected, plan.path)
        if dependency(op, plan.path, errors) != plan:
            return None
        for _ in range(plan.count):
            op.this.append("expressions", exp.Null())
        return text if _binding_match(expected, parse_mysql_query(text), {}) else None
    except (StopIteration, SqlglotError, ValueError, IndexError, RecursionError):
        return None
