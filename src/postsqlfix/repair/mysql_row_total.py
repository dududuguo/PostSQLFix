"""Receipt-bound whole-input measures in an already analytic MySQL report.

An aggregate
without explicit GROUP BY sees the whole input. Only an existing row window
licenses broadcasting that same measure here. No partition is inferred.
"""

import re

from sqlglot import Dialect, exp
from sqlglot.errors import SqlglotError

from postsqlfix.core.sql_parser import parse_mysql_query
from postsqlfix.diagnostics.error_model import ValidationError
from postsqlfix.repair.frame import _binding_match
from postsqlfix.repair.mysql_group_feedback import _CODE
from postsqlfix.repair.mysql_metric_stage import _AGG, _NAMES
from postsqlfix.validation.bindings import (
    block_path,
    exported_names,
    scope_sources,
    unused_cte_scopes,
)
from postsqlfix.validation.mysql_grouping import is_group_aggregate

KIND = "MYSQL_ROW_TOTAL"


def _detail(error):
    if isinstance(error, str):
        return error.removeprefix("Error executing SQL:").strip()


def possible(sql, config, error):
    return (
        getattr(config, "structural_rules", {}).get("close_row_total")
        and (error is None or (_detail(error) or "").startswith("1140 "))
        and re.search(r"\bOVER\s*\(", sql, re.I) is not None
    )


def matches(error, issue):
    return (
        issue.error_type == KIND
        and isinstance(error, str)
        and issue.context.get("mysql_report") == _detail(error)
    )


def _local(q):
    for item in q.expressions:
        yield from item.walk(prune=lambda n: isinstance(n, exp.Query))


def _site(tree, schema, diagnostic):
    """Match ordinal and resolved source first, even in unsupported blocks."""
    ordinal = int(diagnostic[2]) - 1
    norm = str.lower if schema.lower_case_table_names else str
    role, field = norm(diagnostic[3]), diagnostic[4].casefold()
    blocks, bad = scope_sources(tree, schema.lower_case_table_names)
    if bad:
        return None
    hits = []
    for scope, sources in blocks.items():
        q = scope.expression
        if not isinstance(q, exp.Select) or not any(is_group_aggregate(n) for n in _local(q)):
            continue
        if any(item.is_star for item in q.expressions):
            return None  # An expanded wildcard can shift the reported ordinal.
        if ordinal >= len(q.expressions) or role not in sources:
            continue
        reads = q.expressions[ordinal].walk(
            prune=lambda n: is_group_aggregate(n) or isinstance(n, exp.Query)
        )
        if any(
            isinstance(c, exp.Column)
            and c.name.casefold() == field
            and (not c.table or norm(c.table) == role)
            for c in reads
        ):
            hits.append(scope)
    if len(hits) != 1 or hits[0] in unused_cte_scopes(blocks):
        return None
    scope = hits[0]
    q = scope.expression
    # A field used only in a window's PARTITION/ORDER clause is not an
    # independent projected row. It cannot certify the intended row grain.
    if not isinstance(q.expressions[ordinal].unalias(), exp.Column):
        return None
    if not (q is tree or scope.is_cte) or any(
        q.args.get(k)
        for k in ("group", "having", "distinct", "windows", "qualify", "into", "locks")
    ):
        return None
    if any(j.method or j.args.get("using") for j in q.args.get("joins", ())):
        return None
    names = {}
    for a, src in blocks[scope].items():
        if isinstance(src, exp.Table) and (src.db or src.catalog):
            return None
        labels = exported_names(src, schema, blocks)
        names[a] = {n.casefold() for n in labels}
        if not labels or len(names[a]) != len(labels):
            return None
    if field not in names[role]:
        return None
    local = list(_local(q))
    local_ids = {id(n) for n in local}
    if (
        not any(isinstance(n, exp.Window) for n in local)
        or any(
            isinstance(n, (exp.Query, exp.Var, exp.AnyValue, exp.Anonymous, exp.Rand))
            for n in local
        )
        or any(
            is_group_aggregate(n) and n.find_ancestor(exp.Select) is q and id(n) not in local_ids
            for n in q.find_all(exp.AggFunc)
        )
    ):
        return None
    for c in (x for x in local if isinstance(x, exp.Column)):
        if (
            c.db
            or c.catalog
            or c.is_star
            or sum(
                c.name.casefold() in cols
                for a, cols in names.items()
                if not c.table or a == norm(c.table)
            )
            != 1
        ):
            return None
    calls = [n for n in local if is_group_aggregate(n)]
    for n in calls:
        if (
            not isinstance(n, _AGG)
            or n.expressions
            or n.find(exp.Distinct, exp.Query, exp.Window)
            or n.find_ancestor(exp.Window, exp.AggFunc)
            or not isinstance(n.find_ancestor(exp.Alias, exp.Select), exp.Alias)
        ):
            return None
        # An alias retains the original result label after OVER() is added.
        if not (
            isinstance(n.this, (exp.Column, exp.Star))
            or (isinstance(n.this, exp.Cast) and isinstance(n.this.this, exp.Column))
        ):
            return None
    return scope, calls


def _splices(sql, tokens, size):
    """Yield edits to one SELECT list. Source text outside the insertions is frozen."""
    words = [sql[t.start : t.end + 1].upper() for t in tokens]
    opens = []
    starts = {}
    endpoints = {}
    for i, t in enumerate(tokens):
        depth = len(opens)
        kind = t.token_type.name
        if kind == "SELECT":
            starts[depth] = i
            endpoints[depth] = []
        elif kind == "FROM" and depth in starts:
            starts.pop(depth)
            edits = endpoints.pop(depth)
            if len(edits) == size:
                out = sql
                for at in reversed(edits):
                    out = out[:at] + " OVER ()" + out[at:]
                yield out
        elif kind == "L_PAREN":
            opens.append(i)
        elif kind == "R_PAREN":
            if not opens:
                return
            starts.pop(depth, None)
            endpoints.pop(depth, None)
            left = opens.pop()
            if starts and left and words[left - 1] in _NAMES and words[i + 1 : i + 2] != ["OVER"]:
                endpoints[max(starts)].append(t.end + 1)


def build(sql, schema, config, error):
    """Return the single issue and its exact candidate, never executable SQL from a receipt."""
    if schema is None or not possible(sql, config, error) or "@" in sql:
        return None
    diagnostic = _CODE.fullmatch(_detail(error) or "")
    if not diagnostic or diagnostic[1] != "1140":
        return None
    try:
        tokens = Dialect.get_or_raise("mysql").tokenize(sql)
        if not tokens or any(t.comments for t in tokens) or any(t.text == ";" for t in tokens[:-1]):
            return None
        tree = parse_mysql_query(sql).copy()
        if (
            not isinstance(tree, exp.Select)
            or tree.find(exp.Lock, exp.Into, exp.Parameter, exp.Placeholder)
            or any(w.args.get("recursive") for w in tree.find_all(exp.With))
        ):
            return None
        site = _site(tree, schema, diagnostic)
        if not site:
            return None
        scope, calls = site
        path = block_path(scope)
        for agg in calls:
            agg.replace(exp.Window(this=agg.copy(), over="OVER", partition_by=[]))
        matches = [
            s
            for s in _splices(sql, tokens, len(calls))
            if _binding_match(tree, parse_mysql_query(s), {})
        ]
        if len(matches) != 1:
            return None
        issue = ValidationError(
            layer="gamma",
            error_type=KIND,
            component="SELECT",
            target="item" + diagnostic[2],
            message="A whole-input aggregate conflicts with row-level reads in this analytic report.",
            context={"diagnostic_only": True, "scope_path": path, "mysql_report": _detail(error)},
        )
        return issue, matches[0]
    except (
        SqlglotError,
        ValueError,
        IndexError,
        KeyError,
        TypeError,
        RecursionError,
        StopIteration,
    ):
        return None


def confirmed_issue(sql, schema, config, recorded, observed):
    if not recorded or not observed or _detail(recorded) != _detail(observed):
        return None
    plan = build(sql, schema, config, observed)
    return plan[0] if plan is not None else None
