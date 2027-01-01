"""Small, catalog-witnessed refinements of a SELECT's join graph.

A role is an occurrence, not a table name. No matching by SQL text, data
values, or candidate-supplied ON conditions. Only simple equality edges
with known endpoints can be introduced.
"""

from collections import defaultdict
from dataclasses import dataclass

from sqlglot import exp

from postsqlfix.repair.scoped_roles import Role


def column(role, name):
    return exp.Column(
        this=exp.to_identifier(name, quoted=True), table=exp.to_identifier(role, quoted=True)
    )


@dataclass(frozen=True)
class Link:
    source: str
    left: str
    target: str
    right: str

    def reverse(self):
        return Link(self.target, self.right, self.source, self.left)

    def join(self, role):
        return exp.Join(
            this=exp.Table(this=exp.to_identifier(self.target, quoted=True)),
            on=exp.EQ(this=column(role, self.left), expression=column(self.target, self.right)),
        )


class Links:
    def __init__(self, schema):
        self.schema = schema
        self.neighbors = defaultdict(set)
        self.parents = defaultdict(set)
        for edge in schema.single_column_fks or ():
            if edge not in schema.foreign_keys or not all(schema.has_column(*end) for end in edge):
                continue
            (a, x), (b, y) = edge
            if a == b:
                continue
            link = Link(a, x, b, y)
            self.neighbors[a].add(link)
            self.neighbors[b].add(link.reverse())
            self.parents[b, y].add((a, x))

    def domain(self, table):
        # Two FKs to the very same key support an equality between the
        # referencing columns. Neither side is assumed to be unique.
        for e in self.neighbors[table]:
            yield e
            if (table, e.left) in self.parents[e.target, e.right]:
                for other, name in self.parents[e.target, e.right]:
                    if other != table:
                        yield Link(table, e.left, other, name)

    def equality(self, a, b, left, right):
        # A present endpoint is pinned even if a different FK looks preferable.
        return {
            (e.left, e.right)
            for e in self.domain(a.table)
            if e.target == b.table
            and (left is None or e.left == left)
            and (right is None or e.right == right)
        }

    def bridges(self, roles, a, b, left, right):
        """Split a broken inner equality at its unique missing key provider."""
        occupied = {name for role in roles for name in (role.name, role.table)}
        for first in self.neighbors[a.table]:
            if first.target in occupied:
                continue
            for second in self.neighbors[first.target]:
                if second.target != b.table:
                    continue
                # One half must be the original equality with only its
                # unresolved qualifier changed, down to the original column.
                if left not in a.columns and right in b.columns:
                    if second.left == left and second.right == right:
                        yield first, second
                elif left in a.columns and right not in b.columns:
                    if first.left == left and first.right == right:
                        yield first, second

    def provider(self, roles, name, normalize):
        occupied = {x for r in roles for x in (r.name, r.table)}
        # Prefer a direct key. Only use a shared parent if no direct edge exists.
        for match in (str, normalize):
            for links in (lambda table: self.neighbors[table], self.domain):
                choices = {
                    (r, e, c)
                    for r in roles
                    for e in links(r.table)
                    if e.target not in occupied
                    for c in self.schema.columns[e.target]
                    if match(name) and match(name) == match(c)
                }
                if choices:
                    return choices
        return set()

    def fresh(self, roles, table):
        return Role(len(roles), table, table, frozenset(self.schema.columns[table]))

    def key_image(self, roles, child, parent, key):
        """Look up a pinned primary key via a declared alternate FK target.

        The scalar expression replaces the missing child operand only.
        A non-unique lookup fails in PostgreSQL instead of multiplying rows.
        """
        if set(self.schema.primary_keys.get(parent.table, ())) != {key}:
            return None
        fields = {
            (x, y)
            for (a, x), (b, y) in self.schema.single_column_fks or ()
            if (a, b) == (child.table, parent.table)
            and x in child.columns
            and y in parent.columns
            and ((a, x), (b, y)) in self.schema.foreign_keys
        }
        if len(fields) != 1:
            return None
        source, target = fields.pop()
        alias = "_lookup"
        if target == key or any(r.name == alias for r in roles):
            return None
        table = exp.Table(
            this=exp.to_identifier(parent.table, quoted=True),
            alias=exp.TableAlias(this=exp.to_identifier(alias, quoted=True)),
        )
        sub = (
            exp.select(column(alias, key))
            .from_(table)
            .where(exp.EQ(this=column(alias, target), expression=column(child.name, source)))
        )
        return exp.Subquery(this=sub)

    def supports_append(self, block, index):
        """An added equality must link the new role to an actual earlier key."""
        from postsqlfix.repair.scoped_roles import sources

        roles = sources(block, self.schema)
        if len(roles) <= index + 1:
            return False
        current = roles[index + 1]
        on = block.args["joins"][index].args.get("on")
        if not isinstance(on, exp.EQ):
            return False
        left, right = on.left.unnest(), on.right.unnest()
        if not all(isinstance(c, exp.Column) and len(c.parts) == 2 for c in (left, right)):
            return False
        if left.table == current.name:
            left, right = right, left
        anchor = next((r for r in roles[: index + 1] if r.name == left.table), None)
        return bool(
            anchor
            and right.table == current.name
            and self.equality(anchor, current, left.name, right.name)
        )
