"""Visible SQL sources and exported names, independent of repair suggestions."""

from sqlglot import exp
from sqlglot.errors import OptimizeError
from sqlglot.optimizer.scope import traverse_scope

from postsqlfix.diagnostics.error_model import ValidationError


class ScopeSources(dict):
    """Per-analysis cache. Keys are SQLGlot scope objects from this AST only."""

    def __init__(self):
        super().__init__()
        self.exports = {}
        self.merged = {}


def scope_sources(tree, lower_case_table_names=0):
    """Resolve FROM/JOIN sources once, before reading any correlated columns."""
    scopes = list(traverse_scope(tree))
    sources = ScopeSources()
    by_expression = {id(scope.expression): scope for scope in scopes}
    for index, scope in enumerate(scopes):
        try:
            sources[scope] = {}
            folded_ctes = {}
            if lower_case_table_names:
                for label, producer in scope.cte_sources.items():
                    norm = label.lower()
                    previous = folded_ctes.get(norm)
                    if previous is None or len(block_path(producer)) >= len(block_path(previous)):
                        folded_ctes[norm] = producer
            for name, (node, source) in scope.selected_sources.items():
                key = name.lower() if lower_case_table_names else name
                if key in sources[scope]:
                    raise OptimizeError(f"Alias already used: {name}")
                # SQLGlot uses exact strings for the CTE directory. Resolve
                # the table token (never its row alias) in the session's mode.
                if folded_ctes and isinstance(node, exp.Table) and not node.db and not node.catalog:
                    source = folded_ctes.get(node.name.lower(), source)
                # Recursive UNION references can point to a temporary scope for
                # the anchor SELECT, without the CTE's explicit output names.
                if not isinstance(source, exp.Table):
                    source = by_expression.get(id(source.expression), source)
                sources[scope][key] = source
        except OptimizeError as exc:
            if not str(exc).startswith("Alias already used:"):
                raise
            name = str(exc).partition(":")[2].strip()
            error = ValidationError(
                layer="gamma",
                error_type="DUPLICATE_ALIAS",
                component="FROM",
                message=f"Alias {name!r} occurs more than once in query block {index + 1}.",
                target=name,
                context={
                    "scope_index": index,
                    "scope_path": block_path(scope),
                    "fold_aliases": bool(lower_case_table_names),
                },
                suggestion="Give each source a distinct alias and qualify its references.",
            )
            return {}, error
    return sources, None


def expression_path(node):
    """Stable argument address in this version of the AST, including list positions."""
    path = []
    while node.parent is not None:
        path.append((node.arg_key, node.index))
        node = node.parent
    return tuple(reversed(path))


def block_path(scope):
    """Structural location, independent of aliases and postorder traversal indices."""
    return expression_path(scope.expression)


def unused_cte_scopes(sources):
    """Mark from roots through references, never from the declaration list alone."""
    pending = [s for s in sources if s.parent is None]
    live = set()
    while pending:
        scope = pending.pop()
        if scope in live or scope not in sources:
            continue
        live.add(scope)
        pending.extend(scope.subquery_scopes)
        pending.extend(scope.union_scopes)
        pending.extend(scope.derived_table_scopes)
        pending.extend(scope.udtf_scopes)
        pending.extend(src for src in sources[scope].values() if not isinstance(src, exp.Table))
    return {
        s
        for s in sources
        if s not in live and (s.is_cte or s.expression.find_ancestor(exp.CTE) is not None)
    }


def preceding_alias(outer, column):
    """Return True for an available output, False for a blocked one, None if absent.

    The current block's FROM columns win. A nearer self/forward reference
    cannot fall through to an identically named output in a more distant block.
    """
    if column.table or not isinstance(outer.expression, exp.Select):
        return None
    site = column
    while site.parent is not None and site.parent is not outer.expression:
        site = site.parent
    if site.arg_key == "expressions" and site.index is not None:
        limit = site.index
    elif site.arg_key in {"order", "having"}:
        limit = len(outer.expression.expressions)
    else:
        return None
    for i, item in enumerate(outer.expression.expressions):
        if item.alias and item.alias.casefold() == column.name.casefold():
            return i < limit and not any(
                isinstance(n, (exp.AggFunc, exp.Window))
                for n in item.walk(prune=lambda n: isinstance(n, exp.Subquery))
            )
    return None


def binding_key(scope, column, sources, schema):
    """Keep distinct self-join roles even when both resolve to one physical table."""
    name = column.name.casefold()
    alias = column.table.lower() if schema.lower_case_table_names else column.table
    for block, entries in visible_entries(scope, column, sources, schema.lower_case_table_names):
        if not alias and entries:
            if len(entries) != 1:
                break
            alias = next(iter(entries))
        if alias not in entries:
            continue
        source = entries[alias]
        if isinstance(source, exp.Table):
            table = schema.table_key(source.name)
            # A missing earlier source can be rebound to this same table.
            # Count physical declarations, not just the current namesakes.
            roles = [key for key, item in sources[block].items() if isinstance(item, exp.Table)]
            role = ("table", table, roles.index(alias))
        else:
            role = ("derived", block_path(source), list(sources[block]).index(alias))
        return (block_path(scope), block_path(block), role, name)
    return (block_path(scope), "unresolved", alias, name)


def visible_scopes(scope):
    """A producer cannot read the row aliases of its own consumer."""
    while scope is not None:
        yield scope
        while scope is not None and (scope.is_cte or scope.is_derived_table):
            if not scope.can_be_correlated:
                return
            scope = scope.parent
        if scope is None:
            break
        if not scope.can_be_correlated:
            break
        scope = scope.parent


def visible_entries(scope, column, sources, fold, *, mysql=True):
    """Limit a correlated read to sources introduced at its actual SQL site.

    SQLGlot enumerates base tables before LATERAL producers. That enumeration
    cannot be used as the SQL join order. In the right operand of a JOIN the
    operand itself is not yet available, but it is visible in its ON clause.
    """
    norm = str.lower if fold else str
    for block in visible_scopes(scope):
        entries = sources[block]
        if mysql and column is not None:
            if column.is_star and block is not scope:
                break
            q = block.expression
            if isinstance(q, exp.Select) and (block is not scope or not column.table):
                child, site = None, column
                while site.parent is not None and site.parent is not q:
                    child, site = site, site.parent
                if isinstance(site, exp.From):
                    entries = {}
                elif isinstance(site, exp.Join) and site.index is not None:
                    end = site.index + int(child is not None and child.arg_key == "on")
                    excluded = {norm(j.this.alias_or_name) for j in q.args["joins"][end:]}
                    entries = {k: v for k, v in entries.items() if k not in excluded}
        yield block, entries


def local_column_sites(parent, sources, schema):
    """Addresses already bound by a nearer SELECT, before any FK insertion.

    Only a direct, visible base-table provider is evidence. A correlated
    input, a merged name or a derived export with uncertain lineage stays
    protected from capture. Addresses refer to the original AST.
    """
    q = parent.expression
    norm = str.lower if schema.lower_case_table_names else str
    owners = {id(s.expression): s for s in sources}
    result = []
    for col in q.find_all(exp.Column):
        nested = col.find_ancestor(exp.Select)
        if nested is None or nested is q or col.db or col.catalog or col.is_star:
            continue
        scope = owners.get(id(nested))
        if scope is None or invalid_join_reference(col, scope, schema.lower_case_table_names):
            continue
        _, entries = next(visible_entries(scope, col, sources, schema.lower_case_table_names))
        if col.table:
            table = entries.get(norm(col.table))
            providers = [table] if isinstance(table, exp.Table) else []
        else:
            if any(not isinstance(t, exp.Table) for t in entries.values()):
                continue
            providers = list(entries.values())
        if not providers or any(
            t.db or t.catalog or schema.table_key(t.name) not in schema.columns for t in providers
        ):
            continue
        if (
            sum(
                c.casefold() == col.name.casefold()
                for t in providers
                for c in schema.columns[schema.table_key(t.name)]
            )
            != 1
        ):
            continue
        address = []
        node = col
        while node is not q:
            address.append((node.arg_key, node.index))
            node = node.parent
        result.append(tuple(reversed(address)))
    return tuple(result)


def exported_names(source, schema, sources):
    """Resolve wildcard dependencies bottom-up. Only name membership is used."""
    cache = sources.exports
    if not cache:
        for block in sources:
            cache[block] = _exports(block, schema, sources, cache)
    return _lookup(source, schema, cache)


def _lookup(source, schema, cache):
    if isinstance(source, exp.Table):
        if schema.sqlite_names:
            from postsqlfix.validation.sqlite_sources import builtin_columns

            exports = builtin_columns(source, schema, star=True)
            if exports:
                return list(exports)
        return sorted(schema.columns.get(schema.table_key(source.name), ()))
    if source in cache:
        return cache[source]
    return source.outer_columns or source.expression.named_selects


def _exports(source, schema, sources, cache):
    if source.outer_columns:
        return source.outer_columns
    if schema.sqlite_names and isinstance(source.expression, exp.Values):
        from postsqlfix.validation.sqlite_sources import values_columns

        return values_columns(source.expression, schema)
    if isinstance(source.expression, exp.SetOperation) and source.union_scopes:
        return _lookup(source.union_scopes[0], schema, cache)
    if not isinstance(source.expression, exp.Select):
        return source.expression.named_selects
    names = []
    for expr in source.expression.expressions:
        if not expr.is_star:
            if expr.alias_or_name:
                names.append(expr.alias_or_name)
            continue
        for alias, child in sources.get(source, {}).items():
            qualifier = expr.table if isinstance(expr, exp.Column) else None
            if qualifier and schema.lower_case_table_names:
                qualifier = qualifier.lower()
            if qualifier and qualifier != alias:
                continue
            names.extend(_lookup(child, schema, cache))
    return list(dict.fromkeys(names))


def join_chain(query, fold=False, through=None):
    """Sources visible in ON. Explicit joins bind more tightly than a comma."""
    norm = str.lower if fold else str
    first = query.args.get("from") or query.args.get("from_")
    chain = {norm(first.this.alias_or_name)} if first else set()
    for item in query.args.get("joins", ()):
        # SQLGlot 27 preserves an explicit JOIN's pivots field, even when empty.
        if item.args.keys() == {"this"}:
            chain.clear()
        chain.add(norm(item.this.alias_or_name))
        if item is through:
            break
    return chain


def common_join_sources(scope, fold=False):
    """Local roles visible at *every* ON occurrence of a qualified reference."""
    norm = str.lower if fold else str
    q = scope.expression
    result = {}
    if not isinstance(q, exp.Select):
        return result
    for j in q.args.get("joins") or ():
        test = j.args.get("on")
        if test is None:
            continue
        visible = join_chain(q, fold, j)
        for c in test.find_all(exp.Column):
            if (
                not c.table
                or c.db
                or c.catalog
                or c.is_star
                or c.find_ancestor(exp.Select) is not q
                or norm(c.table) not in visible
            ):
                continue
            key = (norm(c.table), c.name.casefold())
            result.setdefault(key, set(visible)).intersection_update(visible)
    return result


def invalid_join_reference(column, scope, lower_case_table_names=0):
    """An ON clause cannot read a later source or an earlier comma group."""
    join = column.find_ancestor(exp.Join)
    if join is None or join.parent is not scope.expression:
        return False
    norm = str.lower if lower_case_table_names else str
    alias = norm(column.table)
    return alias not in join_chain(scope.expression, lower_case_table_names, join) and any(
        norm(name) == alias for name, _ in scope.references
    )


def output_alias_visible(scope, column, dialect):
    if dialect != "mysql":
        return True
    node = column
    while node.parent is not None and node.parent is not scope.expression:
        node = node.parent
    return isinstance(node, (exp.Order, exp.Group, exp.Having))


def protected_output(scope, column):
    """A bare output label is not a second writable occurrence of an input."""
    if column.table or not output_alias_visible(scope, column, "mysql"):
        return False
    labels = [
        e
        for e in scope.expression.selects
        if e.alias and e.alias.casefold() == column.name.casefold()
    ]
    if not labels:
        return False
    # GROUP BY YEAR(y) repeats the input of SELECT YEAR(y) AS y.
    # In contrast, GROUP BY y can use the output itself.
    group = scope.expression.args.get("group")
    if group and len(labels) == 1:
        node = column
        while (
            node.parent is not None
            and node.parent is not group
            and node.parent is not scope.expression
        ):
            node = node.parent
        if (
            node.parent is group
            and node is not column
            and node.arg_key == "expressions"
            and node.sql(dialect="mysql") == labels[0].this.sql(dialect="mysql")
        ):
            return False
    return True
