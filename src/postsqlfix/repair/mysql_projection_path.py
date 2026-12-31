"""Forward an exact hidden input through private, named MySQL projections."""

import re
from collections import defaultdict

from sqlglot import exp
from sqlglot.optimizer.scope import traverse_scope

from postsqlfix.core.mysql_reference import column_key, reference_parts
from postsqlfix.core.sql_parser import parse_mysql_query
from postsqlfix.repair.frame import _binding_match
from postsqlfix.validation.bindings import (
    binding_key,
    block_path,
    exported_names,
    invalid_join_reference,
    join_chain,
    protected_output,
    scope_sources,
    visible_entries,
)


def due(simple, phase, left):
    """ExportPriority.due. Grant no further attempts after the current budget."""
    if left <= 0:
        return False
    if simple:
        return phase == "initial"
    return phase == "stopped" or (phase == "next" and left == 1)


def engine_matches(error, issues, schema):
    """The generic 1054 code is insufficient to choose a field."""
    match = re.match(
        r"^(?:Error executing SQL: )?1054(?: \(42S22\))?:? Unknown column '([^']+)'",
        error or "",
        re.I,
    )
    if not match:
        return False
    for issue in issues:
        ref = issue.context.get("reference")
        if not ref:
            continue
        parts = reference_parts(ref)
        if len(parts) > 2 or any("." in p or "`" in p for p in parts):
            continue
        actual = match[1].split(".")
        if len(parts) != len(actual) or parts[-1].casefold() != actual[-1].casefold():
            continue
        if (
            len(parts) == 1
            or parts[0] == actual[0]
            or (schema.lower_case_table_names and parts[0].lower() == actual[0].lower())
        ):
            return True
    return False


def _labels(src, schema, blocks):
    if not isinstance(src, exp.Table):
        if src not in blocks or not isinstance(src.expression, exp.Select):
            return None
        if any(i.is_star for i in src.expression.expressions):
            return None
    elif src.db or src.catalog:
        return None
    cols = exported_names(src, schema, blocks)
    if not isinstance(src, exp.Table) and len(cols) != len(src.expression.expressions):
        return None
    if not cols or any(not c for c in cols):
        return None
    labels = {c.casefold(): c for c in cols}
    return labels if len(labels) == len(cols) else None


def connected_read(c, reader, blocks, schema):
    """The affected ON needs a mandatory comparison to the newly joined role."""
    join = c.find_ancestor(exp.Join, exp.Select)
    if not isinstance(join, exp.Join):
        return True
    if join.parent is not reader.expression or not c.table or not join.args.get("on"):
        return False
    norm = str.lower if schema.lower_case_table_names else str
    visible = join_chain(reader.expression, schema.lower_case_table_names, join)

    def supplied(col):
        alias = norm(col.table)
        if alias not in blocks[reader]:
            return False
        if alias == norm(c.table) and col.name.casefold() == c.name.casefold():
            return True
        labels = _labels(blocks[reader][alias], schema, blocks)
        return bool(labels and col.name.casefold() in labels)

    pending = [join.args["on"]]
    while pending:
        eq = pending.pop().unnest()
        if isinstance(eq, exp.And):
            pending.extend((eq.left, eq.right))
            continue
        if not isinstance(eq, (exp.EQ, exp.NullSafeEQ)) or not all(
            isinstance(n, exp.Column) and len(n.parts) == 2 and not n.is_star
            for n in (eq.left, eq.right)
        ):
            continue
        a, b = norm(eq.left.table), norm(eq.right.table)
        if (
            a != b
            and {a, b} <= visible
            and norm(join.this.alias_or_name) in (a, b)
            and supplied(eq.left)
            and supplied(eq.right)
        ):
            return True
    return False


def _can_append(q, field, role, norm):
    def same(c):
        return (
            isinstance(c, exp.Column)
            and not c.db
            and not c.catalog
            and not c.is_star
            and c.name.casefold() == field
            and (not c.table or norm(c.table) == role)
        )

    # DISTINCT can only receive a second copy of an existing result, even
    # if a GROUP BY happens to separate all values in the current snapshot.
    direct = any(same(item.unalias()) for item in q.expressions)
    if q.args.get("distinct") and not direct:
        return False
    g = q.args.get("group")
    if g:
        if (
            not g.expressions
            or any(v for k, v in g.args.items() if k != "expressions")
            or not all(isinstance(c, exp.Column) and not c.is_star for c in g.expressions)
        ):
            return False
        if not direct and not any(same(c) for c in g.expressions):
            return False
    elif any(a.find_ancestor(exp.Select, exp.Window) is q for a in q.find_all(exp.AggFunc)):
        return False
    # A newly introduced AS label could take precedence over an old
    # unqualified alias read in ORDER BY or HAVING.
    for clause in (q.args.get("order"), q.args.get("having")):
        if clause and any(
            not c.table and c.name.casefold() == field for c in clause.find_all(exp.Column)
        ):
            return False
    return True


def _forward(start, field, blocks, schema, norm, writes):
    """Stop on the first visible provider. Only recurse through a single source."""
    cur = start
    visited = set()
    while cur in blocks and cur not in visited:
        visited.add(cur)
        q = cur.expression
        if (
            not (cur.is_cte or cur.is_derived_table)
            or cur.outer_columns
            or not isinstance(q, exp.Select)
            or not isinstance(q.parent, (exp.CTE, exp.Subquery))
            or not blocks[cur]
            or not q.expressions
        ):
            return False
        labels = _labels(cur, schema, blocks)
        if labels is None or field in labels:
            return False
        visible = []
        for alias, src in blocks[cur].items():
            names = _labels(src, schema, blocks)
            if names is None:
                return False
            if field in names:
                visible.append((alias, names[field]))
        inherited = not visible
        if inherited:
            if len(blocks[cur]) != 1:
                return False
            alias, src = next(iter(blocks[cur].items()))
            if isinstance(src, exp.Table):
                return False
            name = field
        elif len(visible) == 1:
            alias, name = visible[0]
        else:
            return False
        if not _can_append(q, field, alias, norm):
            return False
        writes[cur][field] = (alias, name)
        if not inherited:
            return True
        cur = src
    return False


def _preserved(blocks, writes, reported, fold, norm):
    """No existing reader or expanding wildcard may acquire an extra binding."""
    touched = set()
    for scope, sources in blocks.items():
        if any(src in writes for src in sources.values()) and any(
            item.is_star for item in scope.expression.selects
        ):
            return False
        for c in scope.find_all(exp.Column):
            if c.find_ancestor(exp.Select) is not scope.expression:
                continue
            for _, visible in visible_entries(scope, c, blocks, fold):
                if c.table:
                    if norm(c.table) not in visible:
                        continue
                    providers = [visible[norm(c.table)]]
                else:
                    providers = visible.values()
                for src in providers:
                    if c.name.casefold() not in writes.get(src, {}):
                        continue
                    # A single bare occurrence may be in two changing
                    # scopes. A set of read positions alone loses that fact.
                    if id(c) in touched:
                        return False
                    touched.add(id(c))
                if c.table:
                    break
    return touched == reported


def expose_path(tree, sql, errors, schema):
    if (
        not errors
        or tree.find(exp.SetOperation, exp.Lateral, exp.Rand)
        or any(j.method or j.args.get("using") for j in tree.find_all(exp.Join))
        or any(
            e.error_type != "COLUMN_NOT_FOUND"
            or e.context.get("diagnostic_only")
            or e.context.get("lookup_plans")
            or e.context.get("recursive_slot") is not None
            for e in errors
        )
    ):
        return None
    fold = schema.lower_case_table_names
    norm = str.lower if fold else str
    blocks, bad = scope_sources(tree, fold)
    if bad:
        return None
    scopes = list(blocks)
    writes = defaultdict(dict)
    reported = set()
    for issue in errors:
        ctx = issue.context
        i, ref, key = ctx.get("scope_index"), ctx.get("reference"), ctx.get("binding_key")
        if type(i) is not int or not 0 <= i < len(scopes) or not ref or not key:
            return None
        block = scopes[i]
        if block_path(block) != ctx.get("scope_path"):
            return None
        cols = [
            c
            for c in block.find_all(exp.Column)
            if c.find_ancestor(exp.Select) is block.expression and column_key(c) == ref
        ]
        if not cols:
            return None
        for c in cols:
            if (
                c.db
                or c.catalog
                or c.is_star
                or protected_output(block, c)
                or invalid_join_reference(c, block, fold)
                or not connected_read(c, block, blocks, schema)
                or binding_key(block, c, blocks, schema) != key
            ):
                return None
            if c.table:
                src = blocks[block].get(norm(c.table))
            elif len(blocks[block]) == 1:
                # A previously bound outer name cannot be localized by
                # widening a derived table. Decline incomplete catalogs too.
                for outer, roles in visible_entries(block, c, blocks, fold):
                    if outer is block:
                        continue
                    for parent in roles.values():
                        names = _labels(parent, schema, blocks)
                        if names is None or c.name.casefold() in names:
                            return None
                src = next(iter(blocks[block].values()))
            else:
                return None
            if (
                src is None
                or isinstance(src, exp.Table)
                or not _forward(src, c.name.casefold(), blocks, schema, norm, writes)
            ):
                return None
            reported.add(id(c))
    if not reported or not _preserved(blocks, writes, reported, fold, norm):
        return None

    expected = tree.copy()
    destinations = list(traverse_scope(expected))
    edits = {}
    for src, fields in writes.items():
        last = src.expression.expressions[-1]
        end = last.args.get("alias") if isinstance(last, exp.Alias) else last.this
        if not isinstance(end, exp.Identifier) or "end" not in end.meta:
            return None
        boundary = end.meta["end"] + 1
        if boundary in edits or not 0 < boundary < len(sql):
            return None
        out = destinations[scopes.index(src)].expression
        parts = []
        for field, (alias, name) in sorted(fields.items()):
            value = exp.alias_(exp.column(name, table=alias, quoted=True), name, quoted=True)
            out.append("expressions", value)
            parts.append(value.sql("mysql"))
        edits[boundary] = ", " + ", ".join(parts)
    for pos, addition in sorted(edits.items(), reverse=True):
        sql = sql[:pos] + addition + sql[pos:]
    if not _binding_match(expected, parse_mysql_query(sql), {}):
        return None
    simple = all(
        len(blocks[s]) == 1
        and all(isinstance(item.unalias(), exp.Column) for item in s.expression.expressions)
        for s in writes
    )
    return sql, simple
