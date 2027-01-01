"""An unresolved endpoint can be a read through another relation.

Keep both outer roles. Test a tuple against the relationship table so
duplicate witnesses cannot multiply a pair, even on a LEFT JOIN.
"""

import itertools
import re
from collections import defaultdict

from sqlglot import exp
from sqlglot.errors import SqlglotError

from postsqlfix.core.cqs import sqlite_name as fold
from postsqlfix.repair.local_patch import LocalPatch
from postsqlfix.repair.scoped_roles import sources
from postsqlfix.repair.structural_frame import _sites, at_path
from postsqlfix.validation.bindings import expression_path

from .domains import _compatible, _declared, _target
from .edits import Script, fields, plain_column, quote, require, single
from .paths import _graph


def _domains(schema, ref):
    """Use declared keys only. In particular, two 'id' labels are not evidence."""
    return {ref} | {
        b
        for a, b in schema.single_column_fks or ()
        if a == ref and _declared(schema, a, b) and _compatible(schema, a, b)
    }


def _field(schema, via, missing, good):
    names = fields(schema, via)
    name = fold(missing.name)
    domain = _domains(schema, good)
    if name not in names and name.endswith("1"):
        # Some numbered families spell the first slot without the digit.
        # Both slots must reference the same declared key.
        if name[:-1] not in names or name[:-1] + "2" not in names:
            return None
        if not _domains(schema, (via, names[name[:-1] + "2"])) & domain:
            return None
        name = name[:-1]
    col = names.get(name)
    if not col or not _domains(schema, (via, col)) & domain:
        return None
    if via == good[0] and not any(a == good for a, b in schema.single_column_fks or ()):
        return None
    return col


def _paths(schema, graph, owner, tests):
    paths = defaultdict(list)
    metadata = schema.dialect_metadata.get("comparison_keys", {})
    for edge in graph.get(owner.table, ()):
        via = edge.target
        if edge.source not in metadata or via not in metadata:
            continue
        if not (
            _compatible(schema, (edge.source, edge.left), (via, edge.right))
            or _compatible(schema, (via, edge.right), (edge.source, edge.left))
        ):
            continue
        cols = tuple(_field(schema, via, bad, good) for bad, _, good in tests)
        if not all(cols) or edge.right in cols or len(set(cols)) != len(cols):
            continue
        if any(good[0] not in metadata for _, _, good in tests):
            continue
        paths[via, edge.left, cols].append(edge.right)
    out = []
    for (via, key, cols), possible in sorted(paths.items()):
        slots = sorted(set(possible))
        if len(slots) > 1:
            # An all-slots choice for an optional outer role needs a
            # separate coverage policy. A specific slot is still valid.
            if len(slots) != 2 or any(bad.find_ancestor(exp.Join).side for bad, _, _ in tests):
                continue
            if not (
                slots[1] == slots[0] + "2"
                or slots[0].endswith("1")
                and slots[1] == slots[0][:-1] + "2"
            ):
                continue
        out.append((via, key, cols, slots))
    require(0 < len(out) <= 4)
    return out


def _replacement(owner, tests, route):
    via, key, cols, slots = route
    query = None
    for slot in slots:
        table = exp.Table(this=exp.to_identifier(via, quoted=True))
        part = exp.select(*(quote(via, c) for c in (slot, *cols))).from_(table)
        query = part if query is None else query.union(part, distinct=True)
    outer = exp.Tuple(expressions=[quote(owner.name, key), *(good.copy() for _, good, _ in tests)])
    return exp.In(this=outer, query=exp.Subquery(this=query))


def _replace(script, tests, expression):
    if len(tests) == 1:
        script.predicate(tests[0][0].parent, expression)
        return
    # Multiple slots must be witnessed by the same row. For a contiguous
    # AND run leave all other conjuncts, including their text, alone.
    first, last = (tests[i][0].parent for i in (0, -1))
    predicates = [c.parent for c, _, _ in tests]
    for prev, nxt in zip(predicates, predicates[1:]):
        require(isinstance(nxt.parent, exp.And) and nxt.parent.right is nxt)
        _, end = script.span(prev.right.this)
        start, _ = script.span(nxt.left.parts[0])
        require(re.fullmatch(r"(?i)\s+and\s+", script.sql[end:start]))
    root = last.parent
    node = root
    for predicate in reversed(predicates[1:]):
        require(isinstance(node, exp.And) and node.right is predicate)
        node = node.left
    if node is not first:
        require(isinstance(node, exp.And) and node.right is first)
        expression_tree = exp.And(this=node.left.copy(), expression=expression)
    else:
        expression_tree = expression
    start, _ = script.span(first.left.parts[0])
    _, end = script.span(last.right.this)
    at_path(script.expected, expression_path(root)).replace(expression_tree)
    script._put(start, end, expression.sql("sqlite"))


def membership_choices(sql, errors, schema, rules):
    if not schema or not rules.get("tuple_membership"):
        return ()
    active = [e for e in errors if e.error_type != "DIVISION_BY_ZERO_RISK"]
    if not active or any(
        e.error_type not in {"COLUMN_NOT_FOUND", "COLUMN_NOT_FOUND_NEEDS_JOIN"}
        or not e.context.get("edit_sites")
        or e.context.get("diagnostic_only")
        for e in active
    ):
        return ()
    if not any(("on", None) in addr for e in active for addr, _ in e.context["edit_sites"]):
        return ()
    try:
        tree = single(sql)
        require(not tree.find(exp.CTE))
        refs = list(_sites(tree, active, fold))
        require(len(refs) == sum(len(e.context["edit_sites"]) for e in active))
        units = defaultdict(list)
        labels = []
        for _, scope, _, bad in refs:
            require(plain_column(bad) and bad.table)
            block = at_path(tree, scope)
            roles = sources(block, schema)
            require(roles and len({fold(r.name) for r in roles}) == len(roles))
            missing = _target(roles, bad)
            names = fields(schema, missing.table)
            require(fold(bad.name) not in names)
            if bad.parent is block:
                stem = fold(missing.table) + "_"
                require(fold(bad.name).startswith(stem))
                labels.append((bad, names[fold(bad.name)[len(stem) :]]))
                continue
            eq = bad.parent
            require(isinstance(eq, exp.EQ))
            top = eq
            while isinstance(top.parent, (exp.And, exp.Paren)):
                top = top.parent
            join = top.parent
            require(
                isinstance(join, exp.Join) and join.parent is block and join.args.get("on") is top
            )
            require(join.side in ("", "LEFT") and join.kind in ("", "INNER", "OUTER"))
            peer = eq.left if bad is eq.right else eq.right
            require(plain_column(peer) and peer.table)
            provider = _target(roles, peer)
            require(
                provider != missing and max(provider.position, missing.position) == join.index + 1
            )
            good = (provider.table, fields(schema, provider.table)[fold(peer.name)])
            units[scope, missing].append((bad, peer, good))
        require(units and len(units) <= 4)
        # Repeated arms of a compound query must agree on the path for
        # the same physical demand, even when aliases differ.
        graph = _graph(schema)
        plans = []
        alternatives = {}
        for (_, role), tests in units.items():
            tests.sort(key=lambda x: x[0].this.meta["start"])
            require(len({id(c.find_ancestor(exp.Join)) for c, _, _ in tests}) == 1)
            signature = role.table, tuple((fold(c.name), good) for c, _, good in tests)
            alternatives.setdefault(signature, _paths(schema, graph, role, tests))
            plans.append((role, tests, signature))
        choices = []
        for combination in itertools.product(*alternatives.values()):
            require(len(choices) < 4)
            selected = dict(zip(alternatives, combination))
            script = Script(sql, tree)
            for col, name in labels:
                script.rename(col, name)
            for owner, tests, signature in plans:
                _replace(script, tests, _replacement(owner, tests, selected[signature]))
            via = ", ".join(x[0] for x in combination)
            direct = all(
                len(route[3]) == 1
                and all(good[0] != route[0] for _, _, good in tests)
                and (
                    not tests[0][0].find_ancestor(exp.Join).side
                    or _declared(schema, (role.table, route[1]), (route[0], route[3][0]))
                )
                for role, tests, key in plans
                for route in [selected[key]]
            )
            choices.append(
                LocalPatch(
                    sql,
                    script.finish(),
                    "tuple_membership",
                    0,
                    via,
                    "single" if direct else "choice",
                )
            )
        return tuple(choices)
    except (ValueError, SqlglotError, KeyError, IndexError, RecursionError):
        return ()
