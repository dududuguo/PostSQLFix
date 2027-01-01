"""One catalog relation for an equality or every arm of a membership test."""

from sqlglot import exp

from postsqlfix.repair.scoped_roles import sources
from postsqlfix.repair.structural_frame import at_path
from postsqlfix.validation.bindings import expression_path


def _comparisons(root):
    for eq in root.find_all(exp.EQ):
        parent = eq.parent
        while isinstance(parent, (exp.And, exp.Paren)):
            parent = parent.parent
        if isinstance(parent, exp.Join):
            yield eq.left.unnest(), [eq.right.unnest()]
    for test in root.find_all(exp.In):
        sub = test.args.get("query")
        if not isinstance(sub, exp.Subquery) or test.find_ancestor(exp.Select) is not root:
            continue
        pending, arms = [sub.this], []
        while pending:
            node = pending.pop()
            if isinstance(node, exp.Union) and not node.args.get("by_name"):
                pending.extend((node.left, node.right))
            elif isinstance(node, exp.Select) and len(node.expressions) == 1:
                arms.append(node.expressions[0].unalias())
            else:
                break
        else:
            yield test.this, arms


def _input(col, links, missing):
    if not isinstance(col, exp.Column) or col.is_star or len(col.parts) > 2:
        return None
    roles = sources(col.find_ancestor(exp.Select), links.schema)
    possible = [r for r in roles if not col.table or r.name == col.table]
    if len(possible) != 1:
        return None
    role = possible[0]
    if col.name in role.columns:
        return role, col.name
    return (role, None) if id(col) in missing else None


def constraints(root, sites, links):
    """Build menus from the input only. A valid endpoint is never a hole."""
    missing = {
        id(c)
        for _, _, kind, c in sites
        if kind in {"COLUMN_NOT_FOUND", "COLUMN_NOT_FOUND_NEEDS_JOIN"}
    }
    if not missing or root.find(exp.With):
        return
    for left, rights in _comparisons(root):
        if not any(id(c) in missing for c in (left, *rights)):
            continue
        lhs = _input(left, links, missing)
        if not lhs:
            continue
        menus = []
        for right in rights:
            rhs = _input(right, links, missing)
            if not rhs:
                break
            if (
                left.find_ancestor(exp.Select) is not right.find_ancestor(exp.Select)
                and not lhs[1]
                and not rhs[1]
                and left.name != right.name
            ):
                break
            pairs = links.equality(lhs[0], rhs[0], lhs[1], rhs[1])
            if not pairs:
                break
            menus.append((right, rhs[0], pairs))
        else:
            if menus:
                yield left, lhs[0], menus


def unique_keys(menus):
    """Find a sole common key and a sole partner per arm."""
    common = set.intersection(*({x for x, _ in pairs} for _, _, pairs in menus))
    if len(common) != 1:
        return None
    key = common.pop()
    partners = [{y for x, y in pairs if x == key} for _, _, pairs in menus]
    if any(len(p) != 1 for p in partners):
        return None
    return key, [p.pop() for p in partners]


def choose_keys(root, sites, links):
    result = {}
    for left, role, menus in constraints(root, sites, links):
        answer = unique_keys(menus)
        if answer is None:
            continue
        key, partners = answer
        slots = [(left, role, key), *((c, r, k) for (c, r, _), k in zip(menus, partners))]
        for col, source, name in slots:
            if col.name in source.columns:
                continue
            block = id(col.find_ancestor(exp.Select))
            grant = result.setdefault(block, {})
            pair = source.name, name
            if grant.setdefault((col.table, col.name), pair) != pair:
                return None
    return result


def compatible_keys(root, after, sites, links):
    """A partial repair must leave at least one common key possible."""

    def unchanged(col):
        new = at_path(after, expression_path(col))
        return (
            isinstance(new, exp.Column)
            and len(new.parts) == len(col.parts)
            and (new.table, new.name) == (col.table, col.name)
        )

    def permits(col, role, name):
        new = at_path(after, expression_path(col))
        return (
            isinstance(new, exp.Column)
            and (new.table or role.name) == role.name
            and (new.name == name or unchanged(col))
        )

    for left, role, menus in constraints(root, sites, links):
        if unchanged(left) and all(unchanged(r) for r, _, _ in menus):
            continue
        valid = [
            {x for x, y in pairs if permits(left, role, x) and permits(col, r, y)}
            for col, r, pairs in menus
        ]
        if not set.intersection(*valid):
            return False
    return True
