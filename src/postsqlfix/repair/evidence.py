"""Conservative MySQL fragment of Evidence.Binding, Auth and Index.

Only the executor may implement join_domain(site). Its join_snapshot token
must identify a pinned read snapshot through final execution. The provider
owns the relationship policy and complete inputs; never use model samples.
"""

from dataclasses import dataclass

from sqlglot import exp
from sqlglot.errors import SqlglotError

from postsqlfix.core.mysql_reference import column_key
from postsqlfix.core.sql_parser import parse_mysql_query
from postsqlfix.repair.frame import _binding_match, _binding_targets, check_frame
from postsqlfix.repair.local_patch import LocalPatch, _span, _substitute
from postsqlfix.repair.splice import _path, _render, _roles, image
from postsqlfix.validation.bindings import join_chain, scope_sources


@dataclass(frozen=True)
class Site:
    snapshot: object
    engine: int
    db: str
    question: str
    initial: str
    source: str
    roles: tuple
    ordinal: int
    addr: tuple
    other: tuple
    old: tuple
    peer: tuple


@dataclass(frozen=True)
class Domain:
    site: Site
    allowed: tuple  # complete independent menu of (alias, column)
    target: tuple  # column whose values are supplied below
    expected: tuple  # independent relationship keys, one per prefix row
    actual: tuple  # target keys in the same occurrence order
    right: tuple  # complete introduced table, duplicates retained


def issue(site, domain):
    """Evidence.Index.fast for ordinary equality without residual conjuncts."""
    if (
        type(domain) is not Domain
        or domain.site != site
        or site.addr == site.other
        or not isinstance(domain.allowed, tuple)
        or not domain.allowed
        or any(y != domain.target for y in domain.allowed)
        or type(domain.target) is not tuple
        or len(domain.target) != 2
        or not all(type(x) is str and x for x in domain.target)
    ):
        return None
    a, b, k = domain.expected, domain.actual, domain.right
    if any(
        type(xs) is not tuple or any(v is not None and type(v) is not int for v in xs)
        for xs in (a, b, k)
    ) or len(a) != len(b):
        return None
    support = set(k) - {None}
    positive = False
    for x, y in zip(a, b):
        if x != y and (x in support or y in support):
            return None
        positive |= x in support
    return domain.target if positive else None


def _redirect(sql, tree, schema, roles, targets, catalog, norm, context, engine):
    # A single equality in one physical block. Each candidate edits exactly
    # one prefix operand. The opposite operand must be the introduced role.
    provider = getattr(engine, "join_domain", None)
    snapshot = getattr(engine, "join_snapshot", None)
    if not callable(provider) or type(snapshot) not in (int, str) or snapshot == "":
        return None
    for i, j in enumerate(tree.args.get("joins") or []):
        eq = j.args.get("on")
        if (
            not isinstance(eq, exp.EQ)
            or j.side not in ("", "LEFT")
            or j.kind not in ("", "INNER", "OUTER")
            or j.method
        ):
            continue
        visible = join_chain(tree, schema.lower_case_table_names, j)
        for col, peer in ((eq.left, eq.right), (eq.right, eq.left)):
            if not all(
                isinstance(x, exp.Column) and len(x.parts) == 2 and not x.is_star
                for x in (col, peer)
            ):
                continue
            old, other = norm(col.table), norm(peer.table)
            if (
                id(col) not in targets
                or targets[id(col)][0] != "rebind"
                or old not in visible
                or other != norm(j.this.alias_or_name)
                or old == other
                or col.name.casefold() in catalog[old]
                or peer.name.casefold() not in catalog[other]
            ):
                continue
            site = Site(
                snapshot,
                id(engine),
                context.db_id,
                context.query,
                context.original_sql,
                sql,
                roles,
                i,
                _path(col),
                _path(peer),
                (col.table, col.name),
                (peer.table, peer.name),
            )
            try:
                dest = issue(site, provider(site))
            except Exception:
                # A missing/unavailable provider has no authority.
                return None
            if not dest or getattr(engine, "join_snapshot", None) != snapshot:
                continue
            alias, name = dest
            role = norm(alias)
            if (
                role not in visible
                or role in (old, other)
                or name.casefold() not in catalog[role]
                or not _binding_match(col, exp.column(name, table=alias, quoted=True), targets)
            ):
                continue
            text = _substitute(sql, [col], alias, name, "mysql")
            if not text:
                continue
            expected = image(tree)
            expected[site.addr] = ("ref", alias, name)
            new = parse_mysql_query(text)
            if image(new) == expected and _binding_match(tree, new, targets):
                return LocalPatch(
                    sql, text, "certified_redirect", 0, column_key(col), alias + "." + name
                )
    return None


def _shared(sql, tree, schema, errors, targets, catalog, norm, roles):
    # Intersect full per-use menus BEFORE consulting narrowed grants. Old
    # bound occurrences remain untouched. No implicit ON permission.
    groups = {}
    for c in tree.find_all(exp.Column):
        if len(c.parts) != 2 or c.is_star or not c.table:
            continue
        role = norm(c.table)
        if c.name.casefold() not in catalog.get(role, ()):
            groups.setdefault(role, []).append(c)
    # A common owner for one group is not a unique plan for a state with
    # other broken references. Do not preempt a multi-role repair there.
    if len(groups) != 1:
        return None
    for role, cols in groups.items():
        if {column_key(c) for c in cols} != {e.context.get("reference") for e in errors}:
            continue
        # Leave single-name edits to the existing role/choice protocol.
        if len({c.name.casefold() for c in cols}) < 2:
            continue
        if any(id(c) not in targets or targets[id(c)][0] == "correlated" for c in cols):
            continue
        common = set(catalog)
        for c in cols:
            join = c.find_ancestor(exp.Join)
            if join is not None:
                common.intersection_update(join_chain(tree, schema.lower_case_table_names, join))
            common.intersection_update(
                a for a, names in catalog.items() if c.name.casefold() in names
            )
        if len(common) != 1:
            continue
        (owner,) = common
        table, label = next((t, a) for t, a in roles if norm(a) == owner)
        if role not in catalog and schema.table_key(role) in schema.columns and norm(table) != role:
            continue
        token = exp.to_identifier(label, quoted=True).sql(dialect="mysql")
        spans = [_span(sql, c.args["table"]) for c in cols]
        if None in spans or len(set(spans)) != len(cols):
            continue
        text = _render(sql, [(a, b, token) for a, b in spans])
        if not text:
            continue
        new = parse_mysql_query(text)
        expected = image(tree)
        for c in cols:
            expected[_path(c)] = ("ref", label, c.name)
        if (
            image(new) == expected
            and _binding_match(tree, new, targets)
            and not check_frame(
                sql,
                text,
                "mysql",
                errors,
                allow_restructure=False,
                certified_lift=False,
                schema=schema,
            )
        ):
            return LocalPatch(
                sql, text, "shared_owner", 0, ", ".join(dict.fromkeys(map(column_key, cols))), label
            )
    return None


def proposal(context, engine, *, route_only=False):
    sql, schema = context.current_sql, context.schema
    errors = context.validation_errors
    if (
        context.dialect != "mysql"
        or not errors
        or any(
            e.error_type not in {"COLUMN_NOT_FOUND", "TABLE_NOT_IN_FROM"}
            or e.context.get("scope_path") != ()
            or e.context.get("scope_index") != 0
            or any(
                e.context.get(k)
                for k in ("diagnostic_only", "heuristic_join", "mysql_edit", "fk_paths")
            )
            or "recursive_slot" in e.context
            for e in errors
        )
    ):
        return None
    if not callable(getattr(engine, "join_domain", None)) and (route_only or len(errors) < 2):
        return None
    try:
        tree = parse_mysql_query(sql)
        if not isinstance(tree, exp.Select) or any(q is not tree for q in tree.find_all(exp.Query)):
            return None
        roles = _roles(tree)
        norm = str.lower if schema.lower_case_table_names else str
        blocks, bad = scope_sources(tree, schema.lower_case_table_names)
        if not roles or bad or len(blocks) != 1:
            return None
        catalog = {}
        for t, a in roles:
            names = schema.columns.get(schema.table_key(t))
            if not names or norm(a) in catalog:
                return None
            catalog[norm(a)] = {n.casefold() for n in names}
            if len(catalog[norm(a)]) != len(names):
                return None
        targets = _binding_targets(tree, errors)
        route = _redirect(sql, tree, schema, roles, targets, catalog, norm, context, engine)
        if route_only or route:
            return route
        return _shared(sql, tree, schema, errors, targets, catalog, norm, roles)
    except (SqlglotError, ValueError, IndexError, KeyError, RecursionError):
        return None
