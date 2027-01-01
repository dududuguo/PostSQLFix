"""Relational obligations that survive a column repair (RelationFrame.keep)."""

from dataclasses import dataclass, field

from sqlglot import exp

from postsqlfix.core.cqs import sqlite_name
from postsqlfix.repair.structural_frame import at_path, cells
from postsqlfix.validation.bindings import (
    block_path,
    exported_names,
    expression_path,
    scope_sources,
    visible_entries,
)


@dataclass
class _View:
    columns: dict = field(default_factory=dict)
    outer: dict = field(default_factory=dict)
    comparisons: set = field(default_factory=set)
    separate: set = field(default_factory=set)
    reflexive: dict = field(default_factory=dict)


def _reads(tree, schema, dialect, view):
    fold = dialect == "sqlite" or (
        dialect == "mysql" and getattr(schema, "lower_case_table_names", 0)
    )
    alias = str.lower if fold else str
    name = {"sqlite": sqlite_name, "mysql": str.casefold}.get(dialect, str)
    sources, error = scope_sources(tree, fold)
    scopes = {id(s.expression): s for s in sources}
    exports = {}
    reads = {}
    for col in tree.find_all(exp.Column):
        path = expression_path(col)
        view.columns[path] = col
        if col.is_star or len(col.parts) > 2:
            continue
        scope = scopes.get(id(col.find_ancestor(exp.Select)))
        key = name(col.name)
        qualifier = alias(col.table)
        role = None
        if scope is not None and not error:
            for block, entries in visible_entries(scope, col, sources, fold):
                if qualifier:
                    # Resolve the declaration before checking the field. A
                    # missing field on an outer alias still reads that alias.
                    matches = [qualifier] if qualifier in entries else []
                elif schema is not None:
                    matches = []
                    for label, source in entries.items():
                        if id(source) not in exports:
                            exports[id(source)] = set(
                                map(name, exported_names(source, schema, sources))
                            )
                        if key in exports[id(source)]:
                            matches.append(label)
                else:
                    matches = list(entries)
                if not matches:
                    continue
                if len(matches) == 1:
                    # Use the declaration occurrence, not its alias spelling.
                    role = (block_path(block), tuple(sources[block]).index(matches[0]))
                    if block is not scope:
                        view.outer[path] = role
                break
        reads[id(col)] = (role, key, qualifier if role is None else "")
    return reads


def _pairs(tree):
    comparisons = (
        exp.EQ,
        exp.NEQ,
        exp.NullSafeEQ,
        exp.NullSafeNEQ,
        exp.GT,
        exp.LT,
        exp.GTE,
        exp.LTE,
        exp.Is,
    )
    for node in tree.find_all(*comparisons, exp.In, exp.Between):
        if isinstance(node, exp.In):
            if len(node.expressions) == 1:
                yield node, "in", node.expressions[0]
        elif isinstance(node, exp.Between):
            for bound in ("low", "high"):
                yield node, bound, node.args[bound]
        else:
            yield node, node.key, node.expression


def _operand(term, reads):
    """Preserve operations and literal arguments, normalize only column references."""
    term = term.unnest()
    if term.find(exp.Query) or not term.find(exp.Column):
        return None
    shape, roles = [], set()
    for path, atom in cells(term):
        if atom[0] == "column":
            slot = reads.get(id(at_path(term, path)))
            if slot is None:
                return None
            if slot[0] is not None:
                roles.add(slot[0])
            atom = ("read", slot)
        shape.append((path, atom))
    return tuple(shape), roles


def _observe(tree, schema, dialect):
    view = _View()
    if tree is None:
        return view
    reads = _reads(tree, schema, dialect, view)
    for node, op, rhs in _pairs(tree):
        left, right = _operand(node.this, reads), _operand(rhs, reads)
        if not left or not right:
            continue
        path = expression_path(node)
        view.comparisons.add((path, op))
        if left[0] == right[0]:
            view.reflexive[path, op] = left[0]
        if left[1] and right[1] and left[1].isdisjoint(right[1]):
            view.separate.add((path, op))
    return view


def relation_changes(before, after, schema, dialect, redirect):
    """Check column substitutions; the edit frame separately checks subtree moves."""
    original = _observe(before, schema, dialect)
    candidate = _observe(after, schema, dialect)
    if any(
        original.reflexive.get(site) != operand for site, operand in candidate.reflexive.items()
    ):
        return ["a predicate was replaced by a column compared with itself"]
    for site, role in original.outer.items():
        if site not in candidate.columns:
            continue
        new = candidate.outer.get(site)
        if (
            new is None
            or new[0] != role[0]
            or (new != role and not redirect(original.columns[site], candidate.columns[site]))
        ):
            return ["a correlated reference must keep its original outer source"]
    if (original.separate & candidate.comparisons) - candidate.separate:
        return ["the comparison disconnected two distinct roles"]
    return []
