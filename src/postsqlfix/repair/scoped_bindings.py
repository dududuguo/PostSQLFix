"""Project binding choices onto diagnosed sites of the committed query."""

import re
from sqlglot import exp

from postsqlfix.repair.role_paths import column
from postsqlfix.repair.scoped_roles import owner, sources
from postsqlfix.repair.structural_frame import at_path
from postsqlfix.validation.bindings import expression_path


def _key(name):
    return re.sub(r"[ _-]", "", name).casefold()


def _ref(col):
    return col.table, col.name


def _spelling(roles, col, schema, names):
    """Exact names first. Punctuation folding is useful only on a unique hit."""
    eligible = [r for r in roles if not col.table or r.name == col.table]
    name = _key(col.name)
    normalized = {(r.name, c) for r in eligible for c in r.columns if name and _key(c) == name}
    if normalized:
        return normalized
    keys = set()
    explicit = names.get(col.name.lower())
    for r in eligible:
        if explicit:
            keys.update((r.name, c) for c in r.columns if c.lower() == explicit)
        pk = schema.primary_keys.get(r.table, ())
        if len(pk) == 1:
            key = next(iter(pk))
            if key in r.columns and _key(r.table + key) == name:
                keys.add((r.name, key))
    # Visible names have priority over indirect foreign key spellings.
    if keys:
        return keys
    for r in eligible:
        # A reference to a parent PK can denote the local referencing
        # field. Two roles or two FKs leave a choice, not a forced edit.
        for edge in schema.single_column_fks or ():
            (child, field), (parent, target) = edge
            if (
                child == r.table
                and field in r.columns
                and _key(parent + target) == name
                and schema.primary_keys.get(parent) == {target}
                and schema.has_column(parent, target)
                and schema.supports_fk(edge)
            ):
                keys.add((r.name, field))
    return keys


def _choice(col, hint, schema, roles):
    if hint is None:
        return None
    mate = at_path(hint, expression_path(col))
    if not isinstance(mate, exp.Column) or mate.is_star or len(mate.parts) > 2:
        return None
    other = mate.find_ancestor(exp.Select)
    if other is None:
        return None
    peers = sources(other, schema)
    chosen = owner(peers, mate)
    if not chosen:
        return None
    hits = [r for r in roles if r.table == chosen.table]
    if len(hits) > 1:
        hits = [r for r in hits if r.name == chosen.name]
    return (hits[0].name, mate.name) if len(hits) == 1 else None


def _capture_safe(block, roles, extra, sites, original_columns, choices):
    if not extra:
        return True
    if any(p.is_star for p in block.expressions) or any(
        j.side or j.kind not in ("", "INNER") or not j.args.get("on")
        for j in block.args.get("joins", ())
    ):
        return False
    for col in original_columns:
        if id(col) in sites:
            continue
        if col.table:
            if any(r.name == col.table for r in extra):
                return False
        elif any(col.name in r.columns or col.name == r.name for r in extra):
            # A bare sort key first names a unique SELECT output. Keep its
            # label when the input of that projection is being qualified.
            order = block.args.get("order")
            if order and any(x.this is col for x in order.expressions):
                projected = [p for p in block.expressions if p.output_name == col.name]
                if len(projected) == 1:
                    item = projected[0]
                    if item.alias or (id(item) in sites and choices[_ref(item)][1] == col.name):
                        continue
            # An added table can capture a correlated bare name or make a local
            # one ambiguous. Only pin a known local input, never an output alias.
            src = owner(roles, col)
            if (
                not src
                or col.find_ancestor(exp.Select) is not block
                or col.find_ancestor(exp.Order, exp.Group, exp.Distinct)
            ):
                return False
            col.set("table", exp.to_identifier(src.name, quoted=True))
    return True


def _edges(block, roles, sites, links, extra, choices, rules):
    """Solve all broken equalities together. Do not commit a partial chain."""
    pending = {
        id(c) for c in block.find_all(exp.Column) if id(c) in sites and c.find_ancestor(exp.Join)
    }
    if not pending:
        return True
    plan = []
    for pos, join in enumerate(block.args.get("joins", ()), 1):
        on = join.args.get("on")
        if not isinstance(on, exp.EQ) or not any(id(x) in pending for x in (on.left, on.right)):
            plan.append(join)
            continue
        if not all(
            isinstance(c, exp.Column) and len(c.parts) == 2 and not c.is_star
            for c in (on.left, on.right)
        ):
            return False
        left, right = on.left, on.right
        b = roles[pos]
        if left.table == b.name:
            left, right = right, left
        a = next((r for r in roles[:pos] if r.name == left.table), None)
        if not a or right.table != b.name or a.table == b.table:
            return False
        missing = [(c, r) for c, r in ((left, a), (right, b)) if c.name not in r.columns]
        if not missing or any(id(c) not in pending for c, _ in missing):
            return False
        pairs = links.equality(
            a,
            b,
            left.name if left.name in a.columns else None,
            right.name if right.name in b.columns else None,
        )
        if len(pairs) == 1:
            x, y = pairs.pop()
            for c, r in missing:
                target = r.name, x if r == a else y
                if choices.setdefault(_ref(c), target) != target:
                    return False
            plan.append(join)
        elif (
            not pairs
            and not join.side
            and join.kind in ("", "INNER")
            and not any(v for k, v in join.args.items() if k not in {"this", "kind", "on"})
        ):
            paths = set(links.bridges((*roles, *extra), a, b, left.name, right.name))
            if not paths and len(missing) == 1 and rules.get("translate_reference_key"):
                broken, child = missing[0]
                pinned, parent = (right, b) if broken is left else (left, a)
                if (
                    _key(broken.name) != _key(parent.table + pinned.name)
                    or sum(_ref(c) == _ref(broken) for c in block.find_all(exp.Column)) != 1
                ):
                    return False
                lookup = links.key_image(roles, child, parent, pinned.name)
                if lookup is None:
                    return False
                broken.replace(lookup)
                plan.append(join)
                pending.discard(id(broken))
                continue
            if len(paths) != 1:
                return False
            first, second = paths.pop()
            role = links.fresh((*roles, *extra), first.target)
            extra.append(role)
            plan.append(first.join(a.name))
            broken = missing[0][0]
            target = role.name, broken.name
            if choices.setdefault(_ref(broken), target) != target:
                return False
            # If the right column is missing the preserved equality goes on
            # the first edge. The second edge introduces the original table.
            join.set(
                "on",
                exp.EQ(
                    this=column(role.name, second.left), expression=column(b.name, second.right)
                ),
            )
            plan.append(join)
        else:
            return False
        pending.difference_update(id(c) for c, _ in missing)
    if pending:
        return False
    block.set("joins", plan)
    return True


def _dimensioned(block, col, roles, links):
    """Resolve a labelled output such as amount (USD) from a literal in the same block."""
    where = block.args.get("where")
    if not where or col.parent is not block or col.table or len(roles) != 1:
        return set()
    if sum(x.output_name == col.name for x in block.expressions) != 1:
        return set()
    choices = set()
    for term in where.this.flatten() if isinstance(where.this, exp.And) else [where.this]:
        if (
            isinstance(term, exp.EQ)
            and isinstance(term.this, exp.Column)
            and owner(roles, term.this)
            and isinstance(term.expression, exp.Literal)
            and term.expression.is_string
            and re.fullmatch(r"[\w -]{1,48}", term.expression.this)
        ):
            title = f"{col.name} ({term.expression.this})"
            choices.update(links.provider(roles, title, str.lower))
    return choices


def repair_block(block, sites, schema, links, hint, rules, choices, names):
    roles = sources(block, schema)
    if not roles:
        return False
    original_columns = list(block.find_all(exp.Column))
    refs = [col for col in original_columns if id(col) in sites]
    if not refs:
        return True
    extra = []
    labels = set()
    if not _edges(block, roles, sites, links, extra, choices, rules):
        return False
    refs = [c for c in refs if c.find_ancestor(exp.Select) is block]
    # Bind provider columns before dependent bare references. ON clauses
    # always use the prefix available at that specific join.
    refs.sort(key=lambda c: sites[id(c)] != "COLUMN_NOT_FOUND_NEEDS_JOIN")
    for col in refs:
        ref = _ref(col)
        if ref in choices:
            continue
        if len(col.parts) > 2 or col.is_star:
            return False
        kind = sites[id(col)]
        offered = _choice(col, hint, schema, (*roles, *extra))
        # The draft selects only a catalogued input. It never supplies
        # executable expressions, new predicates or a join condition.
        if kind == "COLUMN_AMBIGUOUS":
            if not offered or offered[1] != col.name:
                return False
            choices[ref] = offered
            continue
        if kind == "TABLE_NOT_IN_FROM":
            # Transposed role.column where the role is a declared table alias.
            matches = [
                r
                for r in roles
                if r.name == col.name and r.table == col.table and col.table in r.columns
            ]
            if len(matches) != 1:
                return False
            choices[ref] = (matches[0].name, col.table)
            continue
        if kind not in {"COLUMN_NOT_FOUND", "COLUMN_NOT_FOUND_NEEDS_JOIN"} or owner(roles, col):
            return False
        matches = _spelling((*roles, *extra), col, schema, names)
        if len(matches) == 1:
            choices[ref] = matches.pop()
            continue
        if (
            offered
            and (not col.table or offered[0] == col.table)
            and (not matches or offered in matches)
        ):
            choices[ref] = offered
            continue
        nearby = [
            (r, c)
            for r in (*roles, *extra)
            for c in r.columns
            if _key(col.name) and _key(c) == _key(col.name)
        ]
        if len(nearby) == 1:
            r, c = nearby[0]
            choices[ref] = (r.name, c)
            continue
        providers = links.provider(roles, col.name, _key)
        if not providers and rules.get("dimensioned_labels"):
            providers = _dimensioned(block, col, roles, links)
            if providers:
                labels.add(id(col))
        if matches or nearby or len(providers) != 1:
            return False
        anchor, link, name = providers.pop()
        if any(r.name == link.target for r in extra):
            return False
        extra.append(links.fresh((*roles, *extra), link.target))
        block.append("joins", link.join(anchor.name))
        choices[ref] = (link.target, name)
    if not _capture_safe(block, roles, extra, sites, original_columns, choices):
        return False
    for col in refs:
        role, name = choices[_ref(col)]
        bound = column(role, name)
        col.replace(exp.alias_(bound, col.name, quoted=True) if id(col) in labels else bound)
    return True
