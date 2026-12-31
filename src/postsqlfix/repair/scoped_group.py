"""Terminal-only GROUP BY refinement at the owner of a reported read."""

import re
from dataclasses import dataclass, replace

from sqlglot import Dialect, exp
from sqlglot.errors import SqlglotError

from postsqlfix.core.sql_parser import parse_mysql_query
from postsqlfix.diagnostics.error_model import NON_ACTIONABLE_TYPES
from postsqlfix.repair.frame import _binding_match
from postsqlfix.validation.bindings import block_path, exported_names, scope_sources
from postsqlfix.validation.mysql_blocks import block_issues
from postsqlfix.validation.mysql_grouping import group_issues


@dataclass(frozen=True)
class GroupChoice:
    sql: str
    path: tuple
    keys: tuple
    existing: bool
    retained: tuple = ()
    rule = "scoped_group"
    export = ""

    def confirmed(self, error):
        # The engine may name an alias or its underlying physical relation.
        code = "1055" if self.existing else "1140"
        raw = (error or "").removeprefix("Error executing SQL: ").strip()
        match = re.search(r"nonaggregated column '([^']+)'", raw, re.I)
        if raw.split(" ", 1)[0] != code or not match:
            return False
        parts = match[1].replace("`", "").lower().split(".")
        return len(parts) >= 2 and any(
            parts[-2] in (alias.lower(), table.lower()) and parts[-1] == name.lower()
            for alias, name, table in self.keys
        )

    def prompt(self, sql, question):
        path = "/".join(k if n is None else f"{k}[{n}]" for k, n in self.path) or "outer SELECT"
        keys = ", ".join(f"{a}.{c}" for a, c, _ in self.keys)
        return (
            f"Question: {question}\nFailing MySQL query:\n{sql}\n"
            f"A. In {path}, {'extend GROUP BY with' if self.existing else 'group by'} {keys}. "
            "Keep existing joins, filters, projections, aggregate calls and window definitions. "
            "This may split groups and change counts. Choose A only if the question needs "
            "one result per resulting group. For one grand total, row-level window results "
            "or an unclear grouping level, choose NONE. Reply A or NONE."
        )

    def binary_prompt(self, question):
        grain = ", ".join([*self.retained, *(f"{a}.{c}" for a, c, _ in self.keys)])
        added = ", ".join(c for _, c, _ in self.keys)
        location = "/".join(k if i is None else f"{k}[{i}]" for k, i in self.path)
        scope = f"Intermediate query block: {location}.\n" if location else ""
        return (
            f"{scope}MySQL grouping proposal: {grain}.\n"
            f"This uses {len(self.keys)} added keys: {added}. "
            "Each extra key can split a requested group into several rows.\n"
            "An aggregate collapses input rows. The proposed grouping returns one row per "
            "distinct combination of the grouping keys, before HAVING and LIMIT.\n"
            f"Request: {question}\nWhich output does the request need?\n"
            "1 = one summary for each distinct combination of ALL listed keys.\n"
            "0 = other grouping, global statistic, detail rows or uncertain.\nAnswer:"
        )


def insert_keys(sql, expected, q, additions):
    group = q.args.get("group")
    existing = group is not None
    if existing and (
        not group.expressions or any(v for k, v in group.args.items() if k != "expressions")
    ):
        return None
    if not existing:
        group = exp.Group(expressions=[])
        q.set("group", group)
    for c in additions:
        group.append("expressions", c)
    fragment = (
        (", " if existing else " GROUP BY ") + ", ".join(c.sql("mysql") for c in additions) + " "
    )
    # Try clause boundaries only. Require the entire reparsed tree to equal
    # the original tree with exactly the diagnosed keys appended at this path.
    tokens = Dialect.get_or_raise("mysql").tokenize(sql)
    positions = [
        t.start
        for t in tokens
        if t.token_type.name
        in {"HAVING", "WINDOW", "ORDER_BY", "LIMIT", "UNION", "INTERSECT", "EXCEPT", "SEMICOLON"}
    ]
    depth = []
    for token in tokens:
        kind = token.token_type.name
        if kind == "L_PAREN":
            depth.append(False)
        elif kind == "SELECT" and depth:
            depth[-1] = True
        elif kind == "R_PAREN" and depth and depth.pop():
            positions.append(token.start)
    if len(positions) > 32:
        return None
    for pos in dict.fromkeys([*positions, len(sql)]):
        out = sql[:pos] + fragment + sql[pos:]
        try:
            if _binding_match(expected, parse_mysql_query(out), {}):
                return out
        except (SqlglotError, ValueError):
            continue
    return None


def projected_group(sql, plan, owner, schema, config):
    """Recover visible grouping reads obscured by an exact source wrapper.

    The virtual catalog is local to this analysis. The original tables keep
    their keys, and every occurrence must export exactly the same new fields.
    """
    norm = str.lower if schema.lower_case_table_names else str
    edits, added = {}, {}
    columns, order = schema.columns.copy(), schema.column_order.copy()
    for i, alias, r in plan.slots:
        edits.setdefault((i, norm(alias)), []).append(r.field)
        added.setdefault(r.dimension.source, []).append(r.field)
    for table, fields in added.items():
        names = tuple(dict.fromkeys(fields))
        if (
            not order.get(table)
            or set(order[table]) != set(columns[table])
            or len(order[table]) != len(columns[table])
        ):
            return
        columns[table] = set(columns[table]) | set(names)
        order[table] = tuple(order[table]) + names
        added[table] = names
    tree = parse_mysql_query(sql)
    scopes, bad = scope_sources(tree, schema.lower_case_table_names)
    if bad:
        return
    for i, s in enumerate(scopes):
        for alias, t in scopes[s].items():
            if isinstance(t, exp.Table) and tuple(edits.get((i, alias), ())) != added.get(
                schema.table_key(t.name), ()
            ):
                return
    view = replace(schema, columns=columns, column_order=order)
    reports = [
        e
        for e in block_issues(tree, config.structural_rules, view, sql)
        if not e.context.get("unused_cte")
    ]
    options = choices(sql, reports, view, config)
    if len(options) != 1 or options[0].path != owner or options[0].existing:
        return
    keys = options[0].keys
    rendered = parse_mysql_query(plan.sql)
    blocks, bad = scope_sources(rendered, schema.lower_case_table_names)
    if bad:
        return
    (target,) = (s.expression for s in blocks if block_path(s) == owner)
    shown = {
        (norm(c.table), c.name.casefold())
        for item in target.selects
        if isinstance((c := item.unalias().unnest()), exp.Column) and c.table and not c.is_star
    }
    if (
        target.args.get("group")
        or not keys
        or any((a, n.casefold()) not in shown for a, n, _ in keys)
    ):
        return
    output = insert_keys(
        plan.sql, rendered, target, [exp.column(n, table=a, quoted=True) for a, n, _ in keys]
    )
    if output:
        return GroupChoice(output, owner, keys, False)


def choices(sql, errors, schema, config):
    rules = getattr(config, "structural_rules", {})
    active = [e for e in errors if e.error_type not in NON_ACTIONABLE_TYPES]
    if (
        not active
        or not schema
        or not all(
            rules.get(k) for k in ("only_full_group_by", "close_group_inputs", "close_scoped_group")
        )
        or any(
            e.error_type != "MYSQL_GROUP_INPUT" or not e.context.get("diagnostic_only")
            for e in active
        )
    ):
        return ()
    try:
        tree = parse_mysql_query(sql)
        if (
            any(n.comments for n in tree.walk())
            or any(w.args.get("recursive") for w in tree.find_all(exp.With))
            or tree.find(exp.Into, exp.Lock, exp.Placeholder, exp.Parameter)
        ):
            return ()

        def site(e):
            return e.error_type, e.context.get("scope_path"), e.target

        actual = [
            e for e in block_issues(tree, rules, schema, sql) if not e.context.get("unused_cte")
        ]
        if set(map(site, active)) != set(map(site, actual)):
            return ()
        (path,) = {e.context["scope_path"] for e in actual}
        expected = tree.copy()
        blocks, bad = scope_sources(expected, schema.lower_case_table_names)
        if bad:
            return ()
        (scope,) = [s for s in blocks if block_path(s) == path]
        q = scope.expression
        if (
            not isinstance(q, exp.Select)
            or q.args.get("distinct")
            or any(p.is_star for p in q.selects)
            or isinstance(q.parent, exp.SetOperation)
        ):
            return ()
        keys = []

        def record(index, column):
            alias, src = list(blocks[scope].items())[index]
            (name,) = [
                n for n in exported_names(src, schema, blocks) if n.casefold() == column.casefold()
            ]
            if not alias or not name:
                raise ValueError("Missing owner")
            key = (alias, name, src.name if isinstance(src, exp.Table) else alias)
            if key not in keys:
                keys.append(key)

        def reported(e):
            match = re.fullmatch(r"source([0-9]+)\.([a-zA-Z_][a-zA-Z_0-9]*)", e.target or "")
            if not match:
                raise ValueError("Unresolved grouping read")
            record(int(match[1]), match[2])

        for e in actual:
            reported(e)
        if not keys:
            return ()
        existing = q.args.get("group") is not None
        retained = tuple(c.sql("mysql") for c in q.args["group"].expressions) if existing else ()
        additions = [exp.column(name, table=alias, quoted=True) for alias, name, _ in keys]
        output = insert_keys(sql, expected, q, additions)
        if output and not existing:
            # An implicit group can conceal the PARTITION/ORDER inputs of a
            # window. Only the new owner's diagnostics can extend this edit.
            first = len(keys)
            view = parse_mysql_query(output).copy()
            blocks, bad = scope_sources(view, schema.lower_case_table_names)
            if bad:
                return ()
            (scope,) = [s for s in blocks if block_path(s) == path]
            norm = str.lower if schema.lower_case_table_names else str
            for e in group_issues(scope, blocks[scope], schema):
                if e.error_type != "GROUP_BY_INCONSISTENCY" or e.context.get("scope_path") != path:
                    return ()
                role = e.context.get("table")
                if role:
                    record(list(blocks[scope]).index(norm(role)), e.context["column"])
                elif len(blocks[scope]) == 1:
                    record(0, e.context["column"])
                else:
                    return ()
            for e in block_issues(view, rules, schema, output):
                if e.error_type == "MYSQL_GROUP_INPUT" and e.context.get("scope_path") == path:
                    reported(e)
            if len(keys) > first:
                more = [exp.column(n, table=a, quoted=True) for a, n, _ in keys[first:]]
                output = insert_keys(output, view, scope.expression, more)
        return (GroupChoice(output, path, tuple(keys), existing, retained),) if output else ()
    except (SqlglotError, IndexError, KeyError, TypeError, ValueError, RecursionError):
        return ()
