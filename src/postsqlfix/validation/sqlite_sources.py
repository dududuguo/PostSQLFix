"""SQLite relation names, visible exports and non-star reads."""

from sqlglot import exp

from postsqlfix.core.cqs import sqlite_name
from postsqlfix.diagnostics.dialect.loader import native_rules


def rules(schema):
    return native_rules(schema, "sqlite")


def values_columns(query, schema):
    width = len(query.expressions[0].expressions) if query.expressions else 0
    prefix = rules(schema)["values_prefix"]
    return [f"{prefix}{i + 1}" for i in range(width)]


def function_name(table):
    if isinstance(table.this, exp.Anonymous):
        return sqlite_name(table.this.name)
    return None


def module(name, schema):
    return schema.dialect_metadata.get("modules", {}).get(name) or rules(schema).get(
        "modules", {}
    ).get(name)


def is_native(name, schema):
    return name in rules(schema).get("catalogs", ()) or bool(module(name, schema))


def builtin_columns(table, schema, *, star=False):
    fn = function_name(table)
    if not fn and schema.has_table(table.name):
        return ()
    columns = module(fn or sqlite_name(table.name), schema)
    if columns:
        visible, hidden = columns
        return tuple(visible) if star else (*visible, *hidden)
    if not fn and sqlite_name(table.name) in rules(schema).get("catalogs", ()):
        return rules(schema).get("catalog_columns", ())
    return ()


def implicit_rowid(table, schema):
    fn = function_name(table)
    if fn:
        return bool(module(fn, schema))
    return (
        not schema.has_table(table.name) and is_native(sqlite_name(table.name), schema)
    ) or schema.table_key(table.name) in schema.dialect_metadata.get("rowid_tables", ())


def prepare(tree, schema):
    for item in tree.find_all(exp.Table, exp.TableAlias, exp.Column):
        token = item.args.get("table") if isinstance(item, exp.Column) else item.this
        if isinstance(token, exp.Identifier):
            token.set("this", sqlite_name(token.name))
    # SQLite permits self-recursion without an explicit RECURSIVE keyword.
    for clause in tree.find_all(exp.With):
        for cte in clause.expressions:
            if isinstance(cte.this, exp.Union) and any(
                not ref.db and ref.name == cte.alias
                for ref in cte.this.expression.find_all(exp.Table)
            ):
                clause.set("recursive", True)
                break
    for table in tree.find_all(exp.Table):
        fn = function_name(table)
        if fn and module(fn, schema) and not table.alias:
            table.set("alias", exp.TableAlias(this=exp.to_identifier(fn)))


def _bind_siblings(scopes, schema):
    """Resolve table tokens in the nearest WITH, including later declarations."""
    if not rules(schema).get("forward_cte_references"):
        return False
    frames = {}
    for scope in scopes:
        if scope.is_cte and isinstance(scope.expression.parent, exp.CTE):
            cte = scope.expression.parent
            frames.setdefault(id(cte.parent.parent), {})[cte.alias] = scope
    if not frames:
        return False
    changed = False
    for block, entries in scopes.items():
        for alias, (ref, _) in block.selected_sources.items():
            if (
                not isinstance(ref, exp.Table)
                or ref.db
                or ref.catalog
                or not isinstance(ref.this, exp.Identifier)
            ):
                continue
            owner = ref.parent
            while owner is not None:
                target = frames.get(id(owner), {}).get(ref.name)
                if target is not None:
                    # Preserve SQLGlot's anchor scope for recursive reads.
                    if (
                        ref.find_ancestor(exp.CTE) is not target.expression.parent
                        and entries[alias] is not target
                    ):
                        entries[alias] = target
                        changed = True
                    break
                owner = owner.parent
    return changed


def database_errors(tree, schema):
    """A three-part column begins with an attached SQLite database name."""
    from postsqlfix.core.cqs import sqlite_name as fold
    from postsqlfix.diagnostics.error_model import ValidationError

    known = getattr(schema, "dialect_metadata", {}).get("databases")
    if not known:
        return
    names = {"main", "temp", *map(fold, known)}
    for col in tree.find_all(exp.Column):
        if (
            len(col.parts) == 3
            and col.db
            and fold(col.db) not in names
            and col.find_ancestor(exp.CTE) is None
            and not col.is_star
        ):
            yield ValidationError(
                "dialect",
                "SQLITE_UNKNOWN_DATABASE",
                "QUALIFIER",
                f"Database {col.db!r} is not attached for {col.sql('sqlite')}.",
                context={"sqlite_token": "qualifier"},
            )


def unused_headers(tree, schema):
    from .bindings import scope_sources, unused_cte_scopes

    if not rules(schema).get("prune_unused_ctes"):
        return set()
    copy = tree.copy()
    prepare(copy, schema)
    scopes, error = scope_sources(copy)
    if error:
        return set()
    _bind_siblings(scopes, schema)
    return {
        s.expression.parent.alias
        for s in unused_cte_scopes(scopes)
        if s.is_cte
        and isinstance(s.expression.parent, exp.CTE)
        and s.expression.parent.parent.parent is copy
    }


def _unique(names):
    """SQLite disambiguates repeated names when a query becomes a source."""
    used = set()
    result = []
    for col in names:
        name = col
        index = 0
        while sqlite_name(name) in used:
            index += 1
            name = f"{col}:{index}"
        used.add(sqlite_name(name))
        result.append(name)
    return result


def resolve_outputs(scopes, schema, *, execution_only=False):
    from graphlib import CycleError, TopologicalSorter
    from .bindings import unused_cte_scopes
    from .outputs import resolve_outputs as resolve
    from .sqlite_blocks import alias_checks, block_checks

    policy = rules(schema)
    changed = _bind_siblings(scopes, schema)
    if execution_only and policy.get("prune_unused_ctes"):
        for dead in unused_cte_scopes(scopes):
            scopes.pop(dead)

    order = None
    if changed:
        # Only reorder export computation. Keep monitor scope indices and AST paths.
        graph = {}
        for block, entries in scopes.items():
            deps = [s for s in entries.values() if not isinstance(s, exp.Table)]
            graph[block] = [s for s in [*deps, *block.union_scopes] if s in scopes]
        try:
            order = list(TopologicalSorter(graph).static_order())
        except CycleError:
            from .sqlite_blocks import issue

            return [issue("CTE_CIRCULAR_REFERENCE", "WITH", "Circular CTE reference.")]
    errors = resolve(
        scopes,
        schema,
        "sqlite",
        normalize=sqlite_name,
        builtin=builtin_columns,
        rename=_unique,
        block_order=order,
        inspect_block=lambda block, cols, widths: block_checks(
            block, cols, widths, scopes, policy, schema
        ),
    )
    for block in scopes:
        if isinstance(block.expression, exp.Select):
            errors.extend(alias_checks(block, scopes, schema, policy))
    return errors
