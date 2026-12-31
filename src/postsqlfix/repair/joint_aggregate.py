"""A terminal scalar measure over a group's matching facts, never a new outer JOIN."""

import re
from dataclasses import dataclass

from sqlglot import Dialect, exp
from sqlglot.errors import SqlglotError

from postsqlfix.analysis.mysql_lookup import quote
from postsqlfix.core.sql_parser import parse_mysql_query
from postsqlfix.diagnostics.error_model import NON_ACTIONABLE_TYPES
from postsqlfix.repair.frame import _at_path, _binding_match
from postsqlfix.validation.bindings import binding_key, block_path, scope_sources


@dataclass(frozen=True)
class Measure:
    source: str
    target: str
    field: str
    identity: str
    period: str
    keys: tuple
    rows: int
    matched: int


def profile_measures(schema, cursor, rule):
    if not rule or schema.foreign_keys:
        return ()
    src, field, identity = rule["source"], rule["measure"], rule["identity"]
    left = tuple(rule["keys"])
    if len(left) != 2 or len(set(left)) != 2:
        raise ValueError("Two independent membership keys required")
    if field in schema.columns.get(src, ()):
        return ()
    result = []
    for target, code, dept, period in rule["targets"]:
        keys = tuple(zip(left, (code, dept)))
        if (
            target == src
            or code == dept
            or identity == period
            or not {field, identity, period} <= set(schema.columns.get(target, ()))
            or not all(
                a in schema.columns.get(src, ())
                and b in schema.columns[target]
                and schema.get_column_type(src, a)
                and schema.get_column_type(src, a) == schema.get_column_type(target, b)
                for a, b in keys
            )
        ):
            continue
        on = " AND ".join(f"p.{quote(a)} = f.{quote(b)}" for a, b in keys)
        cursor.execute(
            f"SELECT COUNT(*), COUNT(DISTINCT f.{quote(identity)},f.{quote(period)}), "
            f"COUNT(CASE WHEN EXISTS (SELECT 1 FROM {quote(src)} p WHERE {on}) "
            f"THEN f.{quote(field)} END) FROM {quote(target)} f"
        )
        rows, unique, matched = cursor.fetchone()
        if 0 < matched <= rows == unique:
            result.append(Measure(src, target, field, identity, period, keys, rows, matched))
    return tuple(result)


@dataclass(frozen=True)
class Offer:
    sql: str
    measure: Measure
    missing: tuple
    predicate: str
    period_bound: bool
    scope: int = 0
    coverage: tuple = ()
    rule = "joint_aggregate"
    export = ""


def prompt(plans, sql, question):
    lines = []
    for i, plan in enumerate(plans):
        m = plan.measure
        keys = " AND ".join(f"{m.source}.{a}={m.target}.{b}" for a, b in m.keys)
        coverage = ", ".join(
            f"{k}: {n}/{m.rows}" for k, n in plan.coverage or ((m.field, m.matched),)
        )
        lines.append(
            f"{chr(65 + i)}. {m.target}, one row per ({m.identity}, {m.period}), "
            f"via {keys}. Matching rows with a value before filters: {coverage}."
        )
    first = plans[0]
    condition = (
        f"Keep an original row only if a matching fact passes {first.predicate}. "
        "Only passing facts contribute. "
        if first.predicate
        else "Keep the original groups. "
    )
    period = (
        "Match the group's period. "
        if first.period_bound
        else "All fact periods are included. Program dates do not filter fact dates. "
        "Choose NONE if a particular fact period is required. "
    )
    return (
        f"Question: {question}\nFailed SQL:\n{sql}\n"
        f"Block {first.scope + 1}: compute aggregates of {', '.join(first.missing)} "
        f"over matching facts. Keep other aggregates on their original rows. {condition}{period}"
        "Each matching subject-period record counts once per group, even with multiple "
        "program matches. A record can belong to multiple groups. "
        "Choose NONE for per-program values or unclear grain. "
        "Reply with one listed letter or NONE.\n" + "\n".join(lines)
    )


def _slices(sql, columns, tree, *, scoped=False):
    # Keep native MySQL spelling, including sample vs population variants.
    tokens = Dialect.get_or_raise("mysql").tokenize(sql)
    by_start = {t.start: i for i, t in enumerate(tokens)}
    (start,) = [t.start for t in tokens if t.token_type.name == "FROM"]
    (end,) = [t.start for t in tokens if t.token_type.name == "GROUP_BY"]
    sites, predicate = [], None
    for c in columns:
        if c.find_ancestor(exp.Where):
            if predicate is not None:
                return None
            # Only a positive top-level conjunct. No OR, negation or arithmetic.
            node = c.parent
            if (
                isinstance(node, exp.GT)
                and isinstance(node.expression, exp.Literal)
                and c is node.this
            ):
                if node.expression.is_string or not re.fullmatch(r"[0-9]+", node.expression.this):
                    return None
                i = by_start[c.this.meta["start"]]
                if tokens[i + 1].text != ">" or tokens[i + 2].text != node.expression.this:
                    return None
                last = tokens[i + 2].end + 1
            elif isinstance(node, exp.Is) and isinstance(node.parent, exp.Not):
                node = node.parent
                i = by_start[c.this.meta["start"]]
                if [t.text.upper() for t in tokens[i + 1 : i + 4]] != ["IS", "NOT", "NULL"]:
                    return None
                last = tokens[i + 3].end + 1
            else:
                return None
            while isinstance(node.parent, (exp.And, exp.Paren)):
                node = node.parent
            if not isinstance(node.parent, exp.Where):
                return None
            pos = c.args["table"].meta["start"]
            suffix = sql[c.this.meta["end"] + 1 : last]
            if not start < pos < last <= end or not re.fullmatch(
                r"\s*(?:>\s*[0-9]+|IS\s+NOT\s+NULL)", suffix, re.I
            ):
                return None
            predicate = (pos, last, suffix, c.name)
            continue
        agg = c.parent
        post = scoped and agg.find_ancestor(exp.Having, exp.Order)
        if (
            not isinstance(agg, exp.AggFunc)
            or agg.this is not c
            or agg.find_ancestor(exp.AggFunc, exp.Window)
            or not post
            and not any(p.alias and any(x is agg for x in p.walk()) for p in tree.expressions)
        ):
            return None
        i = by_start[c.args["table"].meta["start"]]
        if i < 2 or i + 3 >= len(tokens):
            return None
        name = sql[tokens[i - 2].start : tokens[i - 2].end + 1]
        if (
            (i >= 3 and tokens[i - 3].text == ".")
            or name.upper()
            not in {
                "AVG",
                "SUM",
                "MIN",
                "MAX",
                "COUNT",
                "VAR_POP",
                "VAR_SAMP",
                "VARIANCE",
                "STDDEV",
                "STDDEV_POP",
                "STDDEV_SAMP",
                "STD",
            }
            or tokens[i - 1].text != "("
            or tokens[i + 1].text != "."
            or tokens[i + 2].start != c.this.meta["start"]
            or tokens[i + 3].text != ")"
            or (tokens[i - 2].start <= end if post else tokens[i + 3].end >= start)
        ):
            return None
        sites.append((tokens[i - 2].start, tokens[i + 3].end + 1, name, c.name))
    if not sites:
        return None
    # singleWitness: the candidate fact itself witnesses the omitted conjunct.
    body = (
        sql[start:end]
        if not predicate
        else sql[start : predicate[0]] + "TRUE" + sql[predicate[1] : end]
    )
    return body, sites, predicate


def _render(sql, body, sites, predicate, groups, alias, m, period):
    cols = [c.sql(dialect="mysql") for c in groups]
    cols += [f"{quote(alias)}.{quote(a)}" for a, _ in m.keys]
    # Deduplicate only membership tuples. Never DISTINCT the numerical values.
    projection = ", ".join(f"{c} AS k{i}" for i, c in enumerate(cols))
    cond = [f"_pf_m.k{i} <=> {c}" for i, c in enumerate(cols[: len(groups)])]
    cond += [f"_pf_m.k{i} = _pf_f.{quote(b)}" for i, (_, b) in enumerate(m.keys, len(groups))]
    exists = (
        f"EXISTS (SELECT 1 FROM (SELECT DISTINCT {projection} {body}) AS _pf_m "
        f"WHERE {' AND '.join(cond)})"
    )
    if period:
        exists += f" AND _pf_f.{quote(m.period)} = {period.sql(dialect='mysql')}"
    edits = []
    if predicate:
        lo, hi, suffix, field = predicate
        test = f"_pf_f.{quote(field)}{suffix}"
        links = [f"{quote(alias)}.{quote(a)} = _pf_f.{quote(b)}" for a, b in m.keys]
        if period:
            links.append(f"_pf_f.{quote(m.period)} = {period.sql(dialect='mysql')}")
        row_test = (
            f"EXISTS (SELECT 1 FROM {quote(m.target)} AS _pf_f WHERE "
            f"{' AND '.join(links)} AND {test})"
        )
        edits.append((lo, hi, row_test))
        exists += " AND " + test
    for start, end, name, field in sites:
        expr = (
            f"(SELECT {name}(_pf_f.{quote(field)}) FROM {quote(m.target)} AS _pf_f WHERE {exists})"
        )
        edits.append((start, end, expr))
    bound = len(sql)
    for start, end, expr in sorted(edits, reverse=True):
        if not 0 <= start < end <= bound:
            raise ValueError("Overlapping aggregate edits")
        sql = sql[:start] + expr + sql[end:]
        bound = start
    return sql


def _interval(sql, tree, root, pos):
    """Find the owner's SELECT, and require an exact standalone parse."""
    if root is tree:
        return 0, len(sql)
    tokens = Dialect.get_or_raise("mysql").tokenize(sql)
    stack = []
    for token in tokens:
        kind = token.token_type.name
        if kind == "L_PAREN":
            stack.append(token.end + 1)
        elif kind == "R_PAREN":
            lo = stack.pop()
            if lo < pos < token.start:
                start = lo
                while sql[start].isspace():
                    start += 1
                if sql[start : start + 6].upper() == "SELECT":
                    if _binding_match(tree, parse_mysql_query(sql[start : token.start]), {}):
                        return start, token.start
                    break
    raise ValueError("No independently addressable SELECT")


def offers(sql, errors, schema):
    scoped = bool(getattr(schema, "scoped_measures", ()))
    measures = schema.scoped_measures if scoped else getattr(schema, "joint_measures", ())
    active = [e for e in errors if e.error_type not in NON_ACTIONABLE_TYPES]
    if (
        not measures
        or not active
        or schema.foreign_keys
        or any(
            e.error_type != "COLUMN_NOT_FOUND"
            or "recursive_slot" in e.context
            or any(
                e.context.get(k)
                for k in (
                    "diagnostic_only",
                    "lookup_plans",
                    "fk_paths",
                    "heuristic_join",
                    "qualifier_owners",
                    "keep_role",
                )
            )
            for e in active
        )
    ):
        return ()
    try:
        refs = {e.context["reference"].lower() for e in active}
        if not scoped and len(refs) != 1:
            return ()
        (alias,) = {r.split(".")[0] for r in refs if r.count(".") == 1}
        fields = {r.split(".")[1] for r in refs if r.count(".") == 1}
        if len(fields) != len(refs) or not fields.issubset(m.field.lower() for m in measures):
            return ()
        root = parse_mysql_query(sql)
        if (
            any(w.args.get("recursive") for w in root.find_all(exp.With))
            or root.find(exp.Lock, exp.Placeholder, exp.Parameter)
            or any(n.comments for n in root.walk())
            or any(k in sql.lower() for k in ("_pf_m", "_pf_f", "@"))
        ):
            return ()
        blocks, bad = scope_sources(root, schema.lower_case_table_names)
        (index,) = {e.context["scope_index"] for e in active}
        if (
            bad
            or type(index) is not int
            or not 0 <= index < len(blocks)
            or (not scoped and len(blocks) != 1)
        ):
            return ()
        block = list(blocks)[index]
        tree = block.expression
        shadow = {cte.alias.lower() for cte in root.find_all(exp.CTE)}
        if (
            not isinstance(tree, exp.Select)
            or len(list(tree.find_all(exp.Select))) != 1
            or tree.find(exp.Window, exp.With, exp.Into)
            or tree.args.get("distinct")
            or (tree.args.get("having") and not scoped)
            or any(p.is_star for p in tree.expressions)
        ):
            return ()
        group = tree.args.get("group")
        if (
            not group
            or not group.expressions
            or any(v for k, v in group.args.items() if k != "expressions")
            or not all(isinstance(c, exp.Column) and c.table for c in group.expressions)
        ):
            return ()
        entries = blocks[block]
        norm = str.lower if schema.lower_case_table_names else str
        if any(
            not isinstance(t, exp.Table)
            or t.db
            or t.catalog
            or not isinstance(t.this, exp.Identifier)
            or any(v for k, v in t.args.items() if k not in ("this", "alias"))
            for t in entries.values()
        ) or any(
            j.method or j.args.get("using") or not j.args.get("on")
            for j in tree.args.get("joins") or ()
        ):
            return ()
        cols = list(tree.find_all(exp.Column))
        if any(c.db or c.catalog or (not c.table and not c.find_ancestor(exp.Order)) for c in cols):
            return ()
        # Copying FROM/WHERE into the witness relation is safe only when
        # every qualified input is owned by this block. Reject correlations.
        if any(c.table and norm(c.table) not in entries for c in cols):
            return ()
        missing = [c for c in cols if c.table.lower() == alias and c.name.lower() in fields]
        if not missing:
            return ()
        owner = norm(missing[0].table)
        table = schema.table_key(entries[owner].name)
        if (
            any(norm(c.table) != owner for c in missing)
            or not any(norm(t.alias_or_name) == owner and entries[owner] is t for t in block.tables)
            or any(c.lower() in fields for c in schema.columns[table])
            or any(e.context.get("scope_path") != block_path(block) for e in active)
            or {binding_key(block, c, blocks, schema) for c in missing}
            != {e.context["binding_key"] for e in active}
        ):
            return ()
        # Re-evaluating volatile filters would produce different groups.
        for node in [tree.args.get("where"), *(tree.args.get("joins") or ())]:
            if node and any(not isinstance(f, (exp.And, exp.Or)) for f in node.find_all(exp.Func)):
                return ()
        lo, hi = _interval(sql, tree, root, entries[owner].this.meta["start"])
        fragment = sql[lo:hi]
        detached = parse_mysql_query(fragment)
        uses = [
            c
            for c in detached.find_all(exp.Column)
            if c.table.lower() == alias and c.name.lower() in fields
        ]
        if len(uses) != len(missing):
            return ()
        pieces = _slices(fragment, uses, detached, scoped=scoped)
        if not pieces:
            return ()
        periods = {m.period.lower() for m in measures}
        stamps = [c for c in group.expressions if c.name.lower() in periods]
        if len(stamps) > 1:
            return ()
        period = stamps[0] if stamps else None
        result = []
        for m in measures:
            if (
                m.source != table
                or m.field.lower() != min(fields)
                or not 0 < m.matched <= m.rows
                or m.target.lower() in shadow
                or any(schema.table_key(t.name) == m.target for t in entries.values())
            ):
                continue
            # One fact population for all aggregates, filters and HAVING.
            joint = [
                r
                for r in measures
                if r.field.lower() in fields
                and 0 < r.matched <= r.rows
                and (r.source, r.target, r.identity, r.period, r.keys, r.rows)
                == (table, m.target, m.identity, m.period, m.keys, m.rows)
            ]
            if len(joint) != len(fields) or {r.field.lower() for r in joint} != fields:
                continue
            if period and (
                period.name.lower() != m.period.lower()
                or schema.get_column_type(
                    schema.table_key(entries[norm(period.table)].name), period.name.upper()
                )
                != schema.get_column_type(m.target, m.period)
            ):
                continue
            changed = _render(fragment, *pieces, group.expressions, missing[0].table, m, period)
            candidate = sql[:lo] + changed + sql[hi:]
            parsed = parse_mysql_query(candidate)
            if root is not tree:
                expected = root.copy()
                _at_path(expected, block_path(block)).replace(parse_mysql_query(changed))
                if not _binding_match(expected, parsed, {}):
                    continue
            result.append(
                Offer(
                    candidate,
                    m,
                    tuple(sorted(refs)),
                    pieces[2][2].strip() if pieces[2] else "",
                    bool(period),
                    index,
                    tuple((r.field, r.matched) for r in joint),
                )
            )
        return tuple(result)
    except (SqlglotError, ValueError, KeyError, IndexError, RecursionError, AttributeError):
        return ()
