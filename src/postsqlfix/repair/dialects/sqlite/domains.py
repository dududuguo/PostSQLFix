"""Extend a missing key through a single catalog domain in the same query block."""

import re
from collections import defaultdict

from sqlglot import exp
from sqlglot.errors import SqlglotError

from postsqlfix.core.cqs import sqlite_name as fold
from postsqlfix.repair.local_patch import LocalPatch
from postsqlfix.repair.scoped_roles import sources
from postsqlfix.repair.structural_frame import _sites

from .edits import Script, fields, plain_column, quote, require, single, unique, visible_star
from .keys import key_affinity
from .lookup import _key_name, _key_owner
from .paths import _anchor, _clean, _graph, bridge


def _input(sql, errors, schema):
    active = [e for e in errors if e.error_type != "DIVISION_BY_ZERO_RISK"]
    require(
        active
        and all(
            e.error_type in ("COLUMN_NOT_FOUND", "COLUMN_NOT_FOUND_NEEDS_JOIN")
            and not e.context.get("diagnostic_only")
            and e.context.get("edit_sites")
            for e in active
        )
    )
    tree = single(sql)
    roles = sources(tree, schema)
    require(roles and len(list(tree.find_all(exp.Select))) == 1 and not visible_star(tree))
    require(len({fold(r.name) for r in roles}) == len({fold(r.table) for r in roles}) == len(roles))
    sites = [c for *_, c in _sites(tree, active, fold)]
    require(len(sites) == sum(len(e.context["edit_sites"]) for e in active))
    require(all(plain_column(c) for c in sites))
    return tree, roles, sites


def _declared(schema, a, b):
    edge = (a, b)
    return edge in (schema.single_column_fks or ()) and edge in schema.foreign_keys


def _compatible(schema, a, b, *, total=False):
    meta = schema.dialect_metadata
    keys = meta.get("total_keys" if total else "comparison_keys", {})
    affinity = key_affinity(schema, a)
    return (
        a[0] in meta.get("comparison_keys", {})
        and b[1] in keys.get(b[0], ())
        and affinity
        and affinity == key_affinity(schema, b)
    )


def _family(schema, table, dst, key):
    """Only reuse a spelling already declared for this specific referenced key."""
    stem = _key_name(dst)
    labels = {s + _key_name(key) for s in (stem, stem.removesuffix("s")) if len(s) >= 3}
    peer = (dst, key)
    examples = {
        fold(field)
        for (owner, field), dest in schema.single_column_fks or ()
        if dest == peer
        and owner != table
        and _key_name(field) in labels
        and _declared(schema, (owner, field), peer)
        and _compatible(schema, (owner, field), peer)
    }
    local = unique(c for c in schema.columns[table] if fold(c) in examples)
    require(_compatible(schema, (table, local), peer))
    require(not any(a == (table, local) and b != peer for a, b in schema.foreign_keys))
    return local


def _target(roles, c):
    require(c.table)
    return unique(r for r in roles if fold(c.table) == fold(r.name))


def _edge(tree, roles, sites, schema):
    bad = unique(c for c in sites if c.find_ancestor(exp.Join))
    eq = bad.parent
    require(isinstance(eq, exp.EQ) and isinstance(eq.parent, exp.Join))
    join = eq.parent
    require(join.args.get("on") is eq and join.parent is tree)
    require(
        not join.args.get("method") and join.kind in ("", "INNER") and join.side in ("", "LEFT")
    )
    other = eq.right if bad is eq.left else eq.left
    require(plain_column(other) and other.table and bad.table)
    before = _target(roles, other)
    after = _target(roles, bad)
    require(before != after and max(before.position, after.position) == join.index + 1)
    require(fold(bad.name) not in fields(schema, after.table))
    return bad, after, before, fields(schema, before.table)[fold(other.name)]


def _key_spelling(script, tree, roles, bad, source, parent, key, schema):
    require(_clean(tree))
    candidates = [source]
    # Another provider must be joined already through the missing role's
    # own foreign key. No unrelated field with a similar name is in scope.
    for join in tree.args["joins"][: bad.parent.parent.index]:
        eq = join.args["on"]
        if not isinstance(eq, exp.EQ) or not all(
            plain_column(c) and c.table for c in (eq.left, eq.right)
        ):
            continue
        for a, b in ((eq.left, eq.right), (eq.right, eq.left)):
            if fold(a.table) != fold(source.name):
                continue
            owner = _target(roles, b)
            left = (source.table, fields(schema, source.table)[fold(a.name)])
            right = (owner.table, fields(schema, owner.table)[fold(b.name)])
            if _declared(schema, left, right) and _compatible(schema, left, right):
                candidates.append(owner)
    choices = []
    for role in candidates:
        try:
            field = _family(schema, role.table, parent.table, key)
        except ValueError:
            continue
        if _key_name(bad.name) in {_key_name(key), _key_name(field)}:
            choices.append((role, field))
    role, field = unique(choices)
    script.bind(bad, quote(role.name, field))
    return role.name, parent.name


def _image(script, tree, roles, sites, bad, source, other, key, schema):
    """Join the missing role to the key carrier before projecting the absent key.

    The outer equality, including its direction and the original bound
    operand, stays in the query. One matching carrier per key prevents
    additional copies of each pair of outer and inner rows.
    """
    join = bad.parent.parent
    require(source.position == join.index + 1 and fold(bad.name) == fold(key))
    aliases = {fold(e.alias) for e in tree.expressions if e.alias}
    for c in tree.find_all(exp.Column):
        require(plain_column(c))
        if not c.table:
            require(isinstance(c.parent, exp.Ordered) and c.parent.parent is tree.args.get("order"))
            require(fold(c.name) in aliases and fold(c.name) != fold(key))
            require(all(fold(c.name) not in fields(schema, r.table) for r in roles))
    require(not any(fold(c.name) in {"rowid", "oid", "_rowid_"} for c in tree.find_all(exp.Column)))
    origin = (other.table, key)
    carrier = (
        origin
        if _compatible(schema, origin, origin, total=True)
        else unique(
            b
            for a, b in schema.single_column_fks or ()
            if a == origin and _declared(schema, a, b) and _compatible(schema, a, b, total=True)
        )
    )
    table, ident = carrier
    require(table != source.table)
    options = []
    for a, b in schema.single_column_fks or ():
        if a[0] != source.table or b[0] in {source.table, table}:
            continue
        if not _declared(schema, a, b) or not _compatible(schema, a, b):
            continue
        try:
            name = _family(schema, table, *b)
        except ValueError:
            continue
        if name != ident and fold(a[1]) == fold(name):
            options.append((a[1], name))
    src, dst = unique(options)
    extra = {}
    for c in sites:
        if c is bad:
            continue
        r = _target(roles, c)
        require(r in (source, other) and not c.find_ancestor(exp.Join))
        require(r == source or not join.side)
        name = fold(c.name)
        require(name not in fields(schema, r.table) and name not in fields(schema, source.table))
        require(name != fold(key))
        column = fields(schema, table)[name]
        extra[name] = column
        if r != source:
            script.bind(c, quote(source.name, column))
    inner = exp.Table(this=exp.to_identifier(source.table, quoted=True))
    via = exp.Table(this=exp.to_identifier(table, quoted=True))
    outputs = [
        exp.Column(this=exp.Star(), table=inner.this.copy()),
        exp.alias_(quote(table, ident), bad.name, quoted=True),
        *(quote(table, name) for name in sorted(extra.values())),
    ]
    on = exp.EQ(this=quote(source.table, src), expression=quote(table, dst))
    block = exp.select(*outputs).from_(inner).join(via, on=on)
    script.derived(join.this, block)


def _filter_lookups(script, tree, roles, sites, schema):
    """Multiple unresolved literal filters, each with one key-preserving lookup."""
    base = unique(roles)
    require(not tree.args.get("joins"))
    joins = {}
    for c in sites:
        require(not c.table or fold(c.table) == fold(base.name))
        name = fold(c.name)
        require(name not in fields(schema, base.table))
        term = c.parent
        require(isinstance(term, exp.EQ) and c is term.left and isinstance(term.right, exp.Literal))
        while isinstance(term.parent, (exp.And, exp.Paren)):
            term = term.parent
        require(term.parent is tree.args.get("where"))
        dest = unique(t for t in schema.tables if name in fields(schema, t))
        _, left, right = _key_owner(roles, dest, schema)
        joins[dest] = exp.Join(
            this=exp.Table(this=exp.to_identifier(dest, quoted=True)),
            side="LEFT",
            on=exp.EQ(this=quote(base.name, left), expression=quote(dest, right)),
        )
        script.bind(c, quote(dest, fields(schema, dest)[name]))
    _anchor(script, tree, roles, list(joins), schema, {id(c) for c in sites})
    script.insert(tree, 0, list(joins.values()))


def domain_choices(sql, errors, schema, rules):
    """These plans require an explicit choice. Only the source defines the edits."""
    if not schema or not errors:
        return ()
    try:
        tree, roles, sites = _input(sql, errors, schema)
        script = Script(sql, tree)
        labels = ("", "")
        if any(c.find_ancestor(exp.Join) for c in sites):
            bad, source, other, key = _edge(tree, roles, sites, schema)
            if source.position == bad.parent.parent.index + 1 and fold(bad.name) == fold(key):
                require(rules.get("project_key_image"))
                _image(script, tree, roles, sites, bad, source, other, key, schema)
                action = "key_image"
            else:
                require(len(sites) == 1 and rules.get("domain_endpoint"))
                labels = _key_spelling(script, tree, roles, bad, source, other, key, schema)
                action = "domain_endpoint"
        else:
            require(rules.get("filter_lookups"))
            _filter_lookups(script, tree, roles, sites, schema)
            action = "filter_lookups"
        return (LocalPatch(sql, script.finish(), action, 0, *labels),)
    except (SqlglotError, ValueError, KeyError, IndexError, RecursionError):
        return ()


def _paired_fields(base, sites, schema, labels):
    require(len(sites) == len(labels) == 2)
    pair = {}
    for c in sites:
        require(c.table and fold(c.table) == fold(base.name) and isinstance(c.parent, exp.EQ))
        require(c.parent.left is c and isinstance(c.parent.right, exp.Literal))
        require(isinstance(c.find_ancestor(exp.Where, exp.Select), exp.Where))
        label, _, attr = fold(c.name).partition("_")
        require(attr and label in labels)
        pair[label] = (attr, c)
    require(len(pair) == 2 and len({a for a, _ in pair.values()}) == 1)
    return [(c, _key_name(labels[label] + attr)) for label, (attr, c) in pair.items()]


def _grouping_key(base, sites, schema, labels, script, tree):
    key = unique(c for c in sites if c.parent is tree.args.get("group"))
    require(len(tree.args["group"].expressions) == 1 and not key.table)
    stem = _key_name(base.table)
    require(
        _key_name(key.name) in {s + tag for tag in labels for s in (stem, stem.removesuffix("s"))}
    )
    name = unique(schema.primary_keys.get(base.table, ()))
    require(name in schema.dialect_metadata.get("total_keys", {}).get(base.table, ()))
    require(not any(fold(item.alias) == fold(key.name) for item in tree.expressions))
    values = [c for c in sites if c is not key]
    require(values and all(c.find_ancestor(exp.AggFunc) for c in values))
    script.bind(key, quote(base.name, name))
    return [(c, _key_name(c.name)) for c in values]


def combined_choices(sql, errors, schema, config):
    """Compile jointly constrained slots without granting either one in isolation."""
    if not schema or not config or not errors:
        return ()
    rules = config.structural_rules
    try:
        tree, roles, sites = _input(sql, errors, schema)
        require(len(sites) > 1 and _clean(tree))
        script = Script(sql, tree)
        if any(c.find_ancestor(exp.Join) for c in sites):
            require(rules.get("linked_predicate_label") and rules.get("joint_paths"))
            require(len(roles) == 2 and len(sites) == 2)
            bad = unique(c for c in sites if c.find_ancestor(exp.Join))
            read = unique(c for c in sites if c is not bad)
            require(
                isinstance(read.parent, exp.EQ)
                and read.parent.left is read
                and isinstance(read.parent.right, exp.Literal)
                and read.find_ancestor(exp.Where)
            )
            origin = _target(roles, read)
            dest = _target(roles, bad)
            require(origin != dest and fold(read.name) not in fields(schema, origin.table))
            label = fold(read.name)
            stem = fold(origin.table) + "_"
            require(label.startswith(stem) and len(label) - len(stem) >= 4)
            field = fields(schema, dest.table)[fold(dest.table) + "_" + label[len(stem) :]]
            script.bind(read, quote(dest.name, field))
            limit = rules.get("max_join_hops")
            require(type(limit) is int and 1 <= limit <= 3)
            bridge(script, tree, [bad], schema, limit)
            action = "linked_predicate"
        else:
            base = unique(roles)
            require(
                all(
                    (not c.table or fold(c.table) == fold(base.name))
                    and fold(c.name) not in fields(schema, base.table)
                    for c in sites
                )
            )
            if tree.args.get("group"):
                require(rules.get("entity_group_key"))
                wanted = _grouping_key(
                    base,
                    sites,
                    schema,
                    config.native_rules.get("identifier_labels", ()),
                    script,
                    tree,
                )
                action = "group_lookup"
            else:
                require(rules.get("paired_extrema"))
                wanted = _paired_fields(
                    base, sites, schema, config.native_rules.get("comparative_labels", {})
                )
                action = "paired_bounds"
            edge = unique(
                e
                for e in _graph(schema).get(base.table, ())
                if _compatible(schema, (e.source, e.left), (e.target, e.right))
                and all(
                    any(_key_name(n) == label for n in schema.columns[e.target])
                    for _, label in wanted
                )
            )
            _anchor(script, tree, roles, [edge.target], schema, {id(c) for c in sites})
            for c, label in wanted:
                field = unique(n for n in schema.columns[edge.target] if _key_name(n) == label)
                script.bind(c, quote(edge.target, field))
            lookup = edge.join(base.name)
            lookup.set("side", "LEFT")
            script.insert(tree, 0, [lookup])
        return (LocalPatch(sql, script.finish(), action, 0, "", ""),)
    except (SqlglotError, ValueError, KeyError, IndexError, RecursionError):
        return ()


def _slots(schema, table, owner, limit):
    entries = [
        (a[1], b[1])
        for a, b in schema.single_column_fks or ()
        if a[0] == table and b[0] == owner and _declared(schema, a, b)
    ]
    require(2 <= len(entries) <= limit)
    parent = unique({key for _, key in entries})
    groups = defaultdict(set)
    for role, key in entries:
        require(_compatible(schema, (table, role), (owner, key)))
        match = re.fullmatch(r"(.+?\D)([1-9][0-9]?)", role)
        require(match)
        groups[fold(match[1])].add(int(match[2]))
    require(all(len(s) > 1 and s == set(range(1, len(s) + 1)) for s in groups.values()))
    return sorted(f for f, _ in entries), parent


def dictionary(sql, errors, schema, rules):
    """A named dictionary may be stored directly on its owner.

    Reconstruct a single-column domain, or a projection of a total key
    and its dependent attribute. An unused missing input is insufficient.
    """
    if not schema or not rules.get("projected_dictionary") or len(errors) != 1:
        return ()
    error = errors[0]
    if (
        error.error_type != "TABLE_NOT_FOUND"
        or not error.target
        or error.context.get("diagnostic_only")
    ):
        return ()
    try:
        tree = single(sql)
        require(isinstance(tree, exp.Select) and not tree.find(exp.CTE) and _clean(tree))
        require(not visible_star(tree) and tree.args.get("joins"))
        join = tree.args["joins"][-1]
        missing = join.this
        require(isinstance(missing, exp.Table) and isinstance(missing.this, exp.Identifier))
        require(not any(v for k, v in missing.args.items() if k not in {"this", "alias"}))
        label = fold(missing.name)
        require(label == fold(error.target) and label not in {fold(t) for t in schema.tables})
        require(sum(fold(t.name) == label for t in tree.find_all(exp.Table)) == 1)
        role = fold(missing.alias_or_name)
        base = tree.copy()
        base.set("joins", base.args["joins"][:-1])
        roles = sources(base, schema)
        require(roles and len({role, *(fold(r.name) for r in roles)}) == 1 + len(roles))
        match = join.args["on"]
        require(
            isinstance(match, exp.EQ)
            and all(plain_column(c) and c.table for c in (match.left, match.right))
        )
        other, key = match.left, match.right
        if fold(other.table) == role:
            other, key = key, other
        owner = _target(roles, other)
        require(fold(key.table) == role)
        src = owner.table
        field = fields(schema, src)[fold(other.name)]
        require(src in schema.dialect_metadata.get("comparison_keys", {}))
        require(key_affinity(schema, (src, field)))
        reads = [c for c in tree.find_all(exp.Column) if c is not key and fold(c.table) == role]
        require(
            reads
            and all(
                plain_column(c)
                and c.find_ancestor(exp.Select) is tree
                and not c.find_ancestor(exp.Join)
                for c in reads
            )
        )
        exports = {fold(c.name) for c in reads}
        require(
            all(
                c.table or fold(c.name) not in exports | {fold(key.name)}
                for c in tree.find_all(exp.Column)
            )
        )
        cols = [exp.alias_(quote(src, field), key.name, quoted=True)]
        query = None
        if exports == {fold(key.name)}:
            # A dictionary of values, constrained by an actual predicate.
            require(_key_name(field) == _key_name(label))
            require(
                _key_name(key.name)
                in {_key_name(label) + x for x in rules.get("entity_labels", ())}
            )
            require(
                any(
                    isinstance(c.parent, exp.EQ)
                    and c.parent.left is c
                    and isinstance(c.parent.right, exp.Literal)
                    and c.find_ancestor(exp.Where) is tree.args.get("where")
                    and tree.args.get("where")
                    for c in reads
                )
            )
        else:
            require(field in schema.dialect_metadata.get("total_keys", {}).get(src, ()))
            require(fold(key.name) != label and fold(key.name) not in exports)
            require(
                _key_name(key.name)
                in {
                    s + _key_name(field) for s in {_key_name(src), _key_name(src).removesuffix("s")}
                }
            )
            if exports == {label}:
                cols.append(quote(src, fields(schema, src)[label]))
            else:
                from .exports import paired_projection

                query = paired_projection(
                    tree, src, cols[0], exports, schema.columns[src], rules.get("paired_slots")
                )
        if query is None:
            query = exp.select(*cols).from_(exp.Table(this=exp.to_identifier(src, quoted=True)))
            if len(cols) == 1:
                query = query.distinct()
        script = Script(sql, tree)
        script.derived(missing, query)
        return (LocalPatch(sql, script.finish(), "dictionary", 0, label, src),)
    except (SqlglotError, ValueError, KeyError, IndexError, RecursionError):
        return ()


def association(sql, errors, schema, rules):
    """Offer membership via repeated FK slots. A record count is a different plan."""
    limit = rules.get("association_slots")
    if not schema or type(limit) is not int or not 2 <= limit <= 32:
        return ()
    try:
        tree, roles, sites = _input(sql, errors, schema)
        require(len(sites) == 1 and _clean(tree))
        bad, left, right, key = _edge(tree, roles, sites, schema)
        require(left.position < right.position)
        require(not any(fold(c.name).startswith("_ps_") for c in tree.find_all(exp.Identifier)))
        require(
            not any(
                not c.table and fold(c.name) in {"rowid", "_rowid_", "oid"}
                for c in tree.find_all(exp.Column)
            )
        )
        require(not tree.find(exp.Window))
        # Find one relationship table. Each slot must point at the same
        # key of the left role, with the exact right endpoint still pinned.
        occupied = {r.table for r in roles}
        table, field = unique(
            a
            for a, b in schema.single_column_fks or ()
            if b == (right.table, key)
            and a[0] not in occupied
            and fold(a[1]) == fold(bad.name)
            and _declared(schema, a, b)
            and _compatible(schema, a, b)
            and any(x[0] == a[0] and y[0] == left.table for x, y in schema.single_column_fks)
        )
        slots, member = _slots(schema, table, left.table, limit)
        require(field not in slots)
        relation = exp.Table(this=exp.to_identifier(table, quoted=True))
        union = None
        for slot in slots:
            part = exp.select(
                exp.alias_(quote(table, slot), "_ps_member", quoted=True),
                exp.alias_(quote(table, field), "_ps_group", quoted=True),
            ).from_(relation)
            union = part if union is None else union.union(part, distinct=True)
        via = "_ps_pairs"
        sub = exp.Subquery(
            this=union, alias=exp.TableAlias(this=exp.to_identifier(via, quoted=True))
        )
        on = exp.EQ(this=quote(left.name, member), expression=quote(via, "_ps_member"))
        script = Script(sql, tree)
        script.bind(bad, quote(via, "_ps_group"))
        script.insert(tree, right.position - 1, [exp.Join(this=sub, on=on)])
        return (LocalPatch(sql, script.finish(), "membership", 0, table, field),)
    except (SqlglotError, ValueError, KeyError, IndexError, RecursionError):
        return ()
