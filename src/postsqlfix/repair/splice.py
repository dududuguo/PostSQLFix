"""MySQL proposal adapter. Grants always come from the committed SQL.

Only a single SELECT with physical roles is handled here. A failed draft
can witness values at diagnosed sites, never a table, filter or grant.
"""

import hashlib
from collections import defaultdict
from dataclasses import dataclass

from sqlglot import exp
from sqlglot.errors import SqlglotError

from postsqlfix.core.sql_parser import parse_mysql_query
from postsqlfix.diagnostics.error_model import NON_ACTIONABLE_TYPES
from postsqlfix.repair.binding_contract import binding_violation
from postsqlfix.repair.frame import _binding_match, _binding_targets, check_frame
from postsqlfix.repair.local_patch import _group_roles, _span
from postsqlfix.repair.transactions import Operation, Write, assemble, extract, net, patch
from postsqlfix.validation.bindings import scope_sources


@dataclass(frozen=True)
class Proposal:
    source: str
    sql: str
    operations: tuple
    drafts: int
    exact: bool


def previous_drafts(context):
    """Only the suffix of this same task that starts at the exact current text.
    Published SQL is still untrusted. Never read permissions from the archive.
    """
    r = context.previous_repair
    if not isinstance(r, dict) or (r.get("db"), r.get("question"), r.get("base")) != (
        context.db_id,
        context.query,
        context.original_sql,
    ):
        return ()
    audit = r.get("repair_audit")
    if (
        not isinstance(audit, dict)
        or audit.get("published") is not True
        or (
            "postsqlfix_error" not in r or r["postsqlfix_error"] not in (None, "No result returned")
        )
    ):
        return ()
    events = audit.get("events")
    if not isinstance(events, list):
        return ()
    sql = r["base"]
    chain = []
    for event in events:
        if not isinstance(event, dict):
            return ()
        if event.get("accepted") is not True:
            continue
        if event.get("source") != hashlib.sha256(sql.encode()).hexdigest() or not isinstance(
            event.get("sql"), str
        ):
            return ()
        if chain or sql == context.current_sql:
            chain.append(event["sql"])
        sql = event["sql"]
    if len(chain) < 2 or sql != r.get("postsqlfix"):
        return ()
    # Splicing is a recovery path. Do not jump ahead of a still admissible
    # transition simply because a longer, previously successful suffix exists.
    issues = [e for e in context.validation_errors if e.error_type not in NON_ACTIONABLE_TYPES]
    try:
        blocked = issues and check_frame(
            context.current_sql,
            chain[0],
            "mysql",
            issues,
            allow_restructure=True,
            certified_lift=False,
            schema=context.schema,
        )
    except (SqlglotError, ValueError, KeyError, IndexError, RecursionError):
        return ()
    if not blocked:
        return ()
    return tuple(chain)


def image(tree):
    """Named AST slots. Identifier quoting and comments are not authority.
    Qualified column names occupy one atomic slot, as in Suite.Projection.
    """
    cells = {}
    todo = [((), tree)]
    while todo:
        path, x = todo.pop()
        if isinstance(x, exp.Column) and len(x.parts) == 2 and not x.is_star:
            cells[path] = ("ref", x.table, x.name)
        elif isinstance(x, exp.Identifier):
            cells[path] = ("identifier", x.name)
        elif isinstance(x, exp.Expression):
            cells[path] = ("node", x.key)
            for k, v in x.args.items():
                if v is not None:
                    todo.append((path + ((k, None),), v))
        elif isinstance(x, list):
            cells[path] = ("list", len(x))
            parent = path[:-1]
            for i, item in enumerate(x):
                todo.append((parent + ((path[-1][0], i),), item))
        else:
            cells[path] = ("scalar", type(x).__name__, x)
    return cells


def _path(node):
    rev = []
    while node.parent is not None:
        rev.append((node.arg_key, node.index))
        node = node.parent
    return tuple(reversed(rev))


def _roles(tree):
    first = tree.args.get("from") or tree.args.get("from_")
    if not first:
        return ()
    result = []
    for t in [first.this] + [j.this for j in tree.args.get("joins") or ()]:
        if not isinstance(t, exp.Table) or t.db or t.catalog:
            return ()
        result.append((t.name, t.alias_or_name))
    return tuple(result)


def _render(sql, parts):
    # Every position refers to the same original string. Never apply offsets
    # to a previous replacement, nor render the model's surrounding syntax.
    end = len(sql)
    for left, right, value in sorted(parts, reverse=True):
        if not 0 <= left <= right <= end:
            return None
        sql = sql[:left] + value + sql[right:]
        end = left
    return sql


def _binding(sql, old, final, cols, targets, catalog, norm):
    paths = [_path(c) for c in cols]
    names = {final.get(p) for p in paths}
    if len(names) != 1:
        return None
    (dest,) = names
    if not dest or dest[0] != "ref" or dest == old[paths[0]]:
        return None
    _, alias, name = dest
    if name.casefold() not in catalog.get(norm(alias), ()):
        return None
    reads = {}
    edits = []
    for col in cols:
        if col.name.casefold() in catalog.get(norm(col.table), ()):
            return None
        replacement = exp.column(name, table=alias, quoted=True)
        if not _binding_match(col, replacement, targets):
            return None
        if isinstance(col.find_ancestor(exp.Join, exp.Select), exp.Join):
            # Preserve the opposite endpoint. Changes on both sides cannot
            # be justified independently by the same original equation.
            if not isinstance(col.parent, exp.EQ):
                return None
            other = col.parent.right if col.parent.left is col else col.parent.left
            if not isinstance(other, exp.Column) or len(other.parts) != 2:
                return None
            peer = _path(other)
            said = final.get(peer)
            # The draft must join on the same column. Otherwise the result is
            # an equality that neither statement contains.
            # EQ, NEQ and NullSafeEQ share their operand paths.
            if (
                final.get(_path(col.parent)) != ("node", "eq")
                or not said
                or said[0] != "ref"
                or norm(said[1]) != norm(other.table)
                or said[2].casefold() != other.name.casefold()
            ):
                return None
            reads[peer] = old[peer]
        for token, value in ((col.args["table"], alias), (col.this, name)):
            if token.name != value:
                span = _span(sql, token)
                if not span:
                    return None
                edits.append((*span, exp.to_identifier(value, quoted=True).sql(dialect="mysql")))
    text = _render(sql, edits)
    if not text:
        return None
    # Do not redirect an ON endpoint even if the final draft also edits a
    # grouping key (which uses a different frame dispatch in legacy code).
    writes = tuple(Write(p, old[p], dest) for p in paths)
    return Operation("binding", tuple(reads.items()), writes), edits


def _group_append(sql, tree, last, original, target, errors, catalog, norm):
    group = tree.args.get("group")
    new = last.args.get("group")
    if not group or not new or not group.expressions or _group_roles(tree) != _group_roles(last):
        return None
    if any(v for g in (group, new) for k, v in g.args.items() if k != "expressions"):
        return None
    n = len(group.expressions)
    if len(new.expressions) != n + 1 or not _binding_match(
        group.expressions, new.expressions[:n], {}
    ):
        return None
    c = new.expressions[-1]
    if not isinstance(c, exp.Column) or len(c.parts) != 2 or c.is_star:
        return None
    if c.name.casefold() not in catalog.get(norm(c.table), ()):
        return None
    if not any(
        e.error_type == "GROUP_BY_INCONSISTENCY"
        and not e.context.get("diagnostic_only")
        and not e.context.get("scope_path")
        and e.context.get("table") == c.table
        and (e.context.get("column") or "").casefold() == c.name.casefold()
        for e in errors
    ):
        return None
    tail = group.expressions[-1]
    if not isinstance(tail, exp.Column) or tail.is_star:
        return None
    span = _span(sql, tail.this)
    if not span:
        return None
    size = _path(group) + (("expressions", None),)
    slot = _path(group) + (("expressions", n),)
    writes = (Write(size, original[size], target[size]), Write(slot, None, target[slot]))
    reads = tuple((p, v) for p, v in original.items() if p and p[0][0] == "group" and p != size)
    addition = exp.column(c.name, table=c.table, quoted=True).sql(dialect="mysql")
    return Operation("group", reads, writes), [(span[1], span[1], ", " + addition)]


def propose(sql, errors, schema, drafts):
    """Return one rechecked candidate, never a commit. The terminal draft
    alone determines the net effect, even for a long or cyclic trajectory.
    """
    issues = [e for e in errors if e.error_type not in NON_ACTIONABLE_TYPES]
    if (
        not drafts
        or not issues
        or any(
            e.error_type not in {"COLUMN_NOT_FOUND", "TABLE_NOT_IN_FROM", "GROUP_BY_INCONSISTENCY"}
            or e.context.get("lookup_plans")
            or e.context.get("heuristic_join")
            or "recursive_slot" in e.context
            for e in issues
        )
    ):
        return None
    try:
        tree = parse_mysql_query(sql)
        last = parse_mysql_query(drafts[-1])
        if any(
            not isinstance(t, exp.Select) or any(x is not t for x in t.find_all(exp.Query))
            for t in (tree, last)
        ):
            return None
        roles = _roles(tree)
        if not roles or _roles(last)[: len(roles)] != roles:
            return None
        fold = schema.lower_case_table_names
        norm = str.lower if fold else str
        blocks, bad = scope_sources(tree, fold)
        if bad or len(blocks) != 1:
            return None
        catalog = {
            norm(a): {n.casefold() for n in schema.columns.get(schema.table_key(t), ())}
            for t, a in roles
        }
        if len(catalog) != len(roles) or not all(catalog.values()):
            return None
        original = image(tree)
        # Splice.invariant allows computing the net directly without
        # parsing or executing intermediate (possibly malformed) drafts.
        target = patch(original, net(original, [image(last)]))
        if target == original:
            return None
        targets = _binding_targets(
            tree,
            [
                e
                for e in issues
                if e.error_type != "GROUP_BY_INCONSISTENCY" and not e.context.get("diagnostic_only")
            ],
        )
        groups = defaultdict(list)
        for c in tree.find_all(exp.Column):
            if id(c) in targets and len(c.parts) == 2 and not c.is_star:
                groups[targets[id(c)][1]].append(c)
        # Lazy intersection of original grants with draft values. Only
        # independent source-checked instances enter the extraction menu.
        menu = {}
        for cols in groups.values():
            bound = _binding(sql, original, target, cols, targets, catalog, norm)
            if bound:
                op, spans = bound
                candidate = _render(sql, spans)
                if not binding_violation(tree, parse_mysql_query(candidate), issues, schema):
                    menu[op] = spans
        group = _group_append(sql, tree, last, original, target, issues, catalog, norm)
        if group:
            menu[group[0]] = group[1]
        chosen = extract(original, target, menu)
        if not chosen:
            return None
        expected = assemble(original, menu, chosen)
        text = _render(sql, [span for op in chosen for span in menu[op]])
        if not text or image(parse_mysql_query(text)) != expected:
            return None
        if check_frame(
            sql, text, "mysql", issues, allow_restructure=False, certified_lift=False, schema=schema
        ):
            return None
        return Proposal(sql, text, chosen, len(drafts), expected == target)
    except (SqlglotError, ValueError, KeyError, IndexError, RecursionError):
        return None
