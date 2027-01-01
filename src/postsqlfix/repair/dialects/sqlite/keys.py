"""Reconstruct SQLite JOIN edits from a single diagnosed equality."""

from sqlglot import exp
from sqlglot.errors import SqlglotError

from postsqlfix.core.cqs import sqlite_name
from postsqlfix.repair.role_paths import Links
from postsqlfix.repair.scoped_roles import sources
from postsqlfix.repair.structural_frame import _sites


def _supported(link, schema):
    edge = ((link.source, link.left), (link.target, link.right))
    return schema.supports_fk(edge) or schema.supports_fk(edge[::-1])


def key_affinity(schema, column):
    """Only comparison classes explicitly covered by SQLiteJointWitness."""
    declared = (schema.types.get(column) or "").upper()
    if declared in {"INTEGER", "INT"}:
        return "INTEGER"
    return "TEXT" if declared == "TEXT" else None


def provider(sql, errors, schema):
    """Propose one append-only FK JOIN. No reference override for this route."""
    from postsqlfix.repair.local_patch import LocalPatch, _single, _span

    if (
        not schema
        or not schema.single_column_fks
        or not any(e.error_type == "COLUMN_NOT_FOUND_NEEDS_JOIN" for e in errors)
    ):
        return None
    try:
        tree = _single(sql, "sqlite")
        roles = sources(tree, schema)
        if len(roles) != 1 or len(list(tree.find_all(exp.Select))) != 1:
            return None
        if any(isinstance(item, exp.Star) for item in tree.expressions):
            return None
        base = roles[0]
        relation = (tree.args.get("from_") or tree.args["from"]).this
        if relation.alias:
            return None
        anchor = _span(sql, relation.this)
        sites = list(_sites(tree, errors, sqlite_name))
        if (
            not anchor
            or not sites
            or any(kind != "COLUMN_NOT_FOUND_NEEDS_JOIN" or col.table for _, _, kind, col in sites)
        ):
            return None
        missing = {id(c) for _, _, _, c in sites}
        names = {sqlite_name(c.name) for _, _, _, c in sites}
        kept = {sqlite_name(c.name) for c in tree.find_all(exp.Column) if id(c) not in missing}
        catalog = {sqlite_name(c) for c in base.columns}
        if names & catalog or not kept <= catalog:
            return None
        choices = [
            e
            for e in Links(schema).neighbors[base.table]
            if names <= {sqlite_name(c) for c in schema.columns[e.target]}
        ]
        if len(choices) != 1:
            return None
        edge = choices[0]
        destination = {sqlite_name(c): c for c in schema.columns[edge.target]}
        if not _supported(edge, schema) or kept.intersection(destination):
            return None
        pos = anchor[1]
        join = edge.join(base.name).sql("sqlite")
        edits = [(pos, pos, " " + join)]
        for _, _, _, col in sites:
            span = _span(sql, col.this)
            if not span:
                return None
            name = destination[sqlite_name(col.name)]
            edits.append((*span, exp.column(name, table=edge.target, quoted=True).sql("sqlite")))
        fixed = sql
        for start, end, text in sorted(set(edits), reverse=True):
            fixed = fixed[:start] + text + fixed[end:]
        return LocalPatch(
            sql, fixed, "append_provider", 0, base.name, edge.target, adds_sources=True
        )
    except (SqlglotError, KeyError, ValueError, RecursionError):
        return None


def key_patch(sql, errors, schema):
    from postsqlfix.repair.local_patch import LocalPatch, _single, _span, _substitute

    if (
        not schema
        or not schema.single_column_fks
        or not any(
            e.error_type in {"COLUMN_NOT_FOUND", "COLUMN_NOT_FOUND_NEEDS_JOIN"}
            and any(("on", None) in path for path, _ in e.context.get("edit_sites", ()))
            for e in errors
        )
    ):
        return None
    try:
        tree = _single(sql, "sqlite")
        if tree is None or len(list(tree.find_all(exp.Select))) != 1:
            return None
        roles = sources(tree, schema)
        if not roles or len({sqlite_name(r.name) for r in roles}) != len(roles):
            return None
        sites = list(_sites(tree, errors, sqlite_name))
        if len(sites) != 1:
            return None
        _, _, kind, bad = sites[0]
        if kind not in {"COLUMN_NOT_FOUND", "COLUMN_NOT_FOUND_NEEDS_JOIN"}:
            return None
        eq = bad.parent
        if not isinstance(eq, exp.EQ) or not isinstance(eq.parent, exp.Join):
            return None
        join = eq.parent
        if join.args.get("on") is not eq or join.parent is not tree:
            return None
        pair = [eq.left, eq.right]
        if not all(isinstance(c, exp.Column) and len(c.parts) == 2 and not c.is_star for c in pair):
            return None
        visible = {sqlite_name(r.name): r for r in roles}
        if sqlite_name(pair[0].table) == sqlite_name(join.this.alias_or_name):
            pair.reverse()
        left, right = pair
        a, b = (visible[sqlite_name(c.table)] for c in pair)
        if a.position >= b.position or tree.args["joins"][b.position - 1] is not join:
            return None
        peer, owner = (right, b) if bad is left else (left, a)
        if schema.has_column(visible[sqlite_name(bad.table)].table, bad.name):
            return None
        pinned = [c for c in owner.columns if sqlite_name(c) == sqlite_name(peer.name)]
        if len(pinned) != 1:
            return None
        links = Links(schema)
        direct = {
            e
            for e in links.neighbors[a.table]
            if e.target == b.table and (e.right if bad is left else e.left) == pinned[0]
        }
        bridges = set(links.bridges(roles, a, b, left.name, right.name))
        if len(direct) + len(bridges) != 1:
            return None
        if direct:
            link = direct.pop()
            if not _supported(link, schema):
                return None
            key = link.left if bad is left else link.right
            fixed = _substitute(sql, [bad], bad.table, key, "sqlite")
            if fixed:
                return LocalPatch(sql, fixed, "fk_endpoint", 0, bad.sql(), key)
            return None

        # Split an inner equality only. No output expansion, alias capture
        # or change to the order of existing tables.
        first, second = bridges.pop()
        via = first.target
        if (
            not _supported(first, schema)
            or not _supported(second, schema)
            or sqlite_name(via) in visible
            or any(j.side or j.kind not in ("", "INNER") for j in tree.args["joins"])
            or any(isinstance(c, exp.Star) for c in tree.expressions)
            or any(
                (sqlite_name(c.table) not in visible if c.table else schema.has_column(via, c.name))
                for c in tree.find_all(exp.Column)
            )
        ):
            return None
        token = _span(sql, join.this.this)
        if not token:
            return None

        # Insert just before the table, reusing the original JOIN keyword.
        def q(col):
            return exp.to_identifier(col, quoted=True).sql("sqlite")

        x = q(via)
        inserted = f"{x} ON {q(a.name)}.{q(first.left)} = {x}.{q(first.right)} JOIN "
        if bad is left:
            fixed = _substitute(sql, [bad], via, bad.name, "sqlite")
            if not fixed:
                return None
            fixed = fixed[: token[0]] + inserted + fixed[token[0] :]
        else:
            # The pinned endpoint belongs to the first equality.
            start = _span(sql, eq.left.args["table"])
            end = _span(sql, eq.right.this)
            if not start or not end:
                return None
            tail = f"{x}.{q(second.left)} = {q(b.name)}.{q(second.right)}"
            fixed = sql[: token[0]] + inserted + sql[token[0] : start[0]] + tail + sql[end[1] :]
        return LocalPatch(sql, fixed, "fk_bridge", 0, bad.sql(), via)
    except (SqlglotError, KeyError, IndexError, ValueError, RecursionError):
        return None
