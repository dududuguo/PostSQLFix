"""Witness for a flat aggregate lift with an unresolved source-column binding."""

from collections import Counter
from typing import NamedTuple

import sqlglot
from sqlglot import exp
from sqlglot.errors import SqlglotError
from sqlglot.optimizer.scope import Scope, build_scope

from postsqlfix.core.mysql_reference import reference_parts


class SourceFrame(NamedTuple):
    tree: exp.Select
    references: dict
    aliases: dict


def _single_select(sql, dialect):
    statements = sqlglot.parse(sql, read=dialect)
    if len(statements) != 1 or not isinstance(statements[0], exp.Select):
        raise ValueError("expected a single SELECT")
    if any(alias.args.get("columns") for alias in statements[0].find_all(exp.TableAlias)):
        raise ValueError("column-list aliases need an export mapping")
    return statements[0]


def _normalize_columns(tree, aliases):
    if tree is None:
        return None
    for col in tree.find_all(exp.Column):
        if col.db or col.catalog or (col.table and col.table not in aliases):
            raise ValueError("unmapped column qualifier")
        if col.table:
            col.set("table", exp.to_identifier(aliases[col.table], quoted=True))
    return tree


def _frame(scope):
    """Compare source order, joins and WHERE as trees after local alias substitution."""
    aliases = {}
    for name, (_, source) in scope.selected_sources.items():
        if not isinstance(source, exp.Table) or source.db or source.catalog:
            return None
        aliases[name] = source.name
    if not aliases or len({t.casefold() for t in aliases.values()}) != len(aliases):
        return None  # No unambiguous base-table correspondence for a self join.

    frame = exp.select("1")
    for field in ("from", "from_", "joins", "where", "group"):
        value = scope.expression.args.get(field)
        if value is not None:
            frame.set(field, [x.copy() for x in value] if isinstance(value, list) else value.copy())
    if any(isinstance(node, exp.Query) and node is not frame for node in frame.walk()):
        return None
    for table in frame.find_all(exp.Table):
        table.set("alias", None)
    references = {}
    counts = Counter()
    for col in frame.find_all(exp.Column):
        if col.table:
            target = (col.table, col.name)
            counts[target] += 1
            references[target] = (aliases.get(col.table), col.name)
    return SourceFrame(
        _normalize_columns(frame, aliases),
        {name: key for name, key in references.items() if counts[name] == 1},
        aliases,
    )


def _error_ref(error, dialect):
    if dialect == "mysql" and error.context.get("reference"):
        return reference_parts(error.context["reference"])
    return tuple((error.target or "").split("."))


def _mysql_lift_interface(new, child, source, use, aliases):
    """Lift.fresh and the single aggregate export, up to unused group-key slots."""
    parent = child.expression.parent
    if isinstance(parent, exp.CTE):
        clause = parent.parent
        if (
            not isinstance(clause, exp.With)
            or clause.args.get("recursive")
            or len(clause.expressions) != 1
            or not isinstance(source, exp.Table)
            or source.db
            or source.catalog
            or source.name != parent.alias
        ):
            return False
    elif not isinstance(parent, exp.Subquery) or new.expression.ctes:
        return False
    if (
        not parent.alias
        or not use.name
        or use.db
        or use.catalog
        or parent.alias.casefold() in {v.casefold() for v in aliases.values()}
    ):
        return False
    group = child.expression.args.get("group")
    keys = [key for key in group.expressions if isinstance(key, exp.Column)] if group else []
    seen = set()
    for item in child.expression.expressions:
        label = item.alias_or_name.casefold()
        if not label or label in seen:
            return False
        seen.add(label)
        if item.alias == use.name:
            continue
        # The outer query consumes only the aggregate. Erasing an unused
        # grouping column must recover exactly the original single export.
        value = item.unalias()
        if not isinstance(value, exp.Column) or value not in keys:
            return False
        keys.remove(value)
    return True


def is_flat_nested_projection(sql, dialect):
    """The single-projection aggregate shape checked by matched_bindings."""
    try:
        tree = _single_select(sql, dialect)
        if len(tree.expressions) != 1 or any(s is not tree for s in tree.find_all(exp.Select)):
            return False
        agg = tree.expressions[0].unalias()
        return (
            isinstance(agg, exp.AggFunc)
            and isinstance(agg.this, exp.AggFunc)
            and not any(
                value
                for name, value in tree.args.items()
                if name not in {"expressions", "from", "from_", "joins", "where", "group"}
            )
        )
    except (SqlglotError, ValueError):
        return False


def matched_bindings(before_sql, after_sql, previous, current, dialect, *, dialect_rewrite=None):
    """Return message pairs for the certified move, or None if it cannot be witnessed."""
    try:
        old = build_scope(_single_select(before_sql, dialect))
        new = build_scope(_single_select(after_sql, dialect))
        if not old or not new:
            return None
        if len(list(old.traverse())) != 1 or len(list(new.traverse())) != 2:
            return None
        sources = list(new.selected_sources.items())
        if len(sources) != 1 or not isinstance(sources[0][1][1], Scope):
            return None
        name, (source, child) = sources[0]  # The inner relation actually read by the outer SELECT.
        if not isinstance(child.expression, exp.Select):
            return None
        plain = {"expressions", "from", "from_", "joins", "where", "group"}
        wrapper = {"expressions", "from", "from_", "with", "with_"}
        for scope, allowed in ((old, plain), (child, plain), (new, wrapper)):
            if any(value for k, value in scope.expression.args.items() if k not in allowed):
                return None
        left, right = _frame(old), _frame(child)
        if left is None or right is None:
            return None
        if dialect_rewrite and left.tree.args.get("group") != right.tree.args.get("group"):
            group = _single_select(dialect_rewrite, dialect).args.get("group")
            if group is None:
                return None
            group = _normalize_columns(group.copy(), left.aliases)
            if dialect == "sqlite" and group != right.tree.args.get("group"):
                # Integer conversion is injective on these fixed-width date parts
                # and preserves NULL, hence gives identical SQLite groups.
                for i, expr in enumerate(group.expressions):
                    if (
                        isinstance(expr, exp.Cast)
                        and expr.is_type("INT")
                        and isinstance(expr.this, exp.TimeToStr)
                        and expr.this.args["format"].name in {"%Y", "%m", "%d"}
                    ):
                        group.expressions[i] = expr.this.copy()
            left.tree.set("group", group)
        if left.tree != right.tree:
            return None
        # The outer aggregate must actually consume the moved inner aggregate.
        if len(old.expression.expressions) != 1 or len(new.expression.expressions) != 1:
            return None
        original, lifted = old.expression.expressions[0], new.expression.expressions[0]
        agg, use = original.unalias(), lifted.unalias().copy()
        if (
            original.alias != lifted.alias
            or not isinstance(agg, exp.AggFunc)
            or not isinstance(agg.this, exp.AggFunc)
            or type(agg) is not type(use)
            or not isinstance(use.this, exp.Column)
            or use.this.table not in ("", name)
        ):
            return None
        exports = [x.unalias() for x in child.expression.expressions if x.alias == use.this.name]
        if len(exports) != 1:
            return None
        if dialect == "mysql" and not _mysql_lift_interface(
            new, child, source, use.this, left.aliases
        ):
            return None
        use.set("this", _normalize_columns(exports[0].copy(), right.aliases))
        if use != _normalize_columns(agg.copy(), left.aliases):
            return None
        # A binding is carried only for a unique qualified reference in the matched
        # frame. A same-spelled occurrence elsewhere cannot witness its identity.
        old_sql_refs = Counter((c.table, c.name) for c in old.expression.find_all(exp.Column))
        new_sql_refs = Counter((c.table, c.name) for c in new.expression.find_all(exp.Column))
        pairs = []
        for error in previous:
            old_ref = _error_ref(error, dialect)
            key = left.references.get(old_ref)
            if key is None or old_sql_refs[old_ref] != 1:
                return None
            matches = [
                e
                for e in current
                if e.error_type == error.error_type
                and e.component == error.component
                and right.references.get(_error_ref(e, dialect)) == key
            ]
            if len(matches) != 1 or new_sql_refs[_error_ref(matches[0], dialect)] != 1:
                return None
            pairs.append((error, matches[0]))
        return pairs
    except (SqlglotError, ValueError):
        return None


def binding_only_edit(before_sql, after_sql, errors, dialect):
    """Allow the carried binding to be repaired without changing its enclosing query."""
    try:
        before = _single_select(before_sql, dialect)
        after = _single_select(after_sql, dialect)
        old_cols, new_cols = list(before.find_all(exp.Column)), list(after.find_all(exp.Column))
        if len(old_cols) != len(new_cols):
            return False
        grants = {
            _error_ref(e, dialect): set(e.candidates) for e in errors if e.fix_action == "REPLACE"
        }
        counts = Counter((c.table, c.name) for c in old_cols)
        for old, new in zip(old_cols, new_cols):
            target, replacement = (old.table, old.name), f"{new.table}.{new.name}"
            if (
                old.table
                and old.table == new.table
                and counts[target] == 1
                and replacement in grants.get(target, ())
                and old.name != new.name
            ):
                old.set("this", new.this.copy())
        return before == after
    except (SqlglotError, ValueError):
        return False
