"""Checked source splices for a single terminal SQLite proposal.

Only the original tree supplies coordinates. Independently edit a copy of
that tree, reparse the spliced text and compare every structural argument.
Neither the draft nor SQLite success supplies any writable positions.
"""

from sqlglot import Dialect, exp, parse

from postsqlfix.core.cqs import sqlite_name as fold
from postsqlfix.repair.local_patch import _span
from postsqlfix.repair.structural_frame import at_path, cells, first_denied
from postsqlfix.validation.bindings import expression_path


class Unsupported(ValueError):
    """Insufficient evidence to construct this operator."""


def require(test):
    if not test:
        raise Unsupported()


def single(sql):
    trees = parse(sql, read="sqlite")
    require(len(trees) == 1 and isinstance(trees[0], exp.Query))
    tree = trees[0]
    require(not tree.find(exp.Into, exp.DML, exp.DDL))
    return tree


def plain_column(c):
    return (
        isinstance(c, exp.Column)
        and len(c.parts) in (1, 2)
        and all(isinstance(p, exp.Identifier) for p in c.parts)
    )


def label(node):
    return node.args["alias"].this if node.alias else node.this


def visible_star(tree):
    return any(
        isinstance(e, exp.Star) or (isinstance(e, exp.Column) and e.is_star)
        for block in tree.find_all(exp.Select)
        for e in block.expressions
    )


def quote(role, name):
    return exp.column(name, table=role, quoted=True)


class Script:
    """SQL spans and AST addresses are valid for exactly one source."""

    def __init__(self, sql, tree):
        self.sql = sql
        self.expected = tree.copy()
        self.edits = {}
        self._tokens = None

    def _put(self, start, end, text):
        require(0 <= start <= end <= len(self.sql))
        require(self.edits.setdefault((start, end), text) == text)

    def span(self, identifier):
        span = _span(self.sql, identifier)
        require(span)
        return span

    def bind(self, old, new):
        require(plain_column(old) and plain_column(new))
        start, _ = self.span(old.parts[0])
        _, end = self.span(old.this)
        original = at_path(self.expected, expression_path(old))
        require(plain_column(original))
        original.replace(new.copy())
        self._put(start, end, new.sql("sqlite"))

    def rename(self, old, name):
        """Replace only the final identifier, keeping the original qualifier."""
        require(plain_column(old))
        start, end = self.span(old.this)
        fresh = exp.to_identifier(name, quoted=True)
        target = at_path(self.expected, expression_path(old))
        require(plain_column(target))
        target.set("this", fresh)
        self._put(start, end, fresh.sql("sqlite"))

    def expose(self, producer, col):
        last = producer.expressions[-1]
        require(isinstance(last, (exp.Column, exp.Alias)) and plain_column(col))
        _, pos = self.span(last.args["alias"] if last.alias else last.this)
        target = at_path(self.expected, expression_path(producer))
        target.append("expressions", col.copy())
        self._put(pos, pos, ", " + col.sql("sqlite"))

    def predicate(self, eq, new):
        require(isinstance(eq, exp.EQ) and all(plain_column(c) for c in (eq.left, eq.right)))
        start, _ = self.span(eq.left.parts[0])
        _, stop = self.span(eq.right.this)
        require(not any(mark in self.sql[start:stop] for mark in ("--", "/*")))
        at_path(self.expected, expression_path(eq)).replace(new.copy())
        self._put(start, stop, new.sql("sqlite"))

    def source(self, old, new):
        require(isinstance(old, exp.Table) and not old.alias)
        start, stop = self.span(old.this)
        at_path(self.expected, expression_path(old)).replace(new.copy())
        self._put(start, stop, new.sql("sqlite"))

    def derived(self, old, block):
        """Replace one physical input, preserving its alias and all outer references."""
        require(isinstance(old, exp.Table) and not old.db and not old.catalog)
        require(not old.alias_column_names and isinstance(block, (exp.Select, exp.Union)))
        sub = exp.Subquery(this=block)
        first, last = self.span(old.this)
        if old.alias:
            replacement = sub.sql("sqlite")
            sub.set("alias", old.args["alias"].copy())
        else:
            sub.set("alias", exp.TableAlias(this=old.this.copy()))
            replacement = sub.sql("sqlite")
        at_path(self.expected, expression_path(old)).replace(sub)
        self._put(first, last, replacement)

    def insert(self, block, index, joins):
        """Insert before one original JOIN or directly after the FROM role."""
        require(joins)
        old = block.args.get("joins") or []
        if index == 0:
            base = (block.args.get("from_") or block.args["from"]).this
            require(isinstance(base, exp.Table))
            _, pos = self.span(label(base))
        elif index == len(old):
            on = old[-1].args.get("on")
            require(isinstance(on, exp.EQ) and plain_column(on.right))
            _, pos = self.span(on.right.this)
        else:
            require(index < len(old))
            start, _ = self.span(old[index].this.this)
            if self._tokens is None:
                self._tokens = Dialect.get_or_raise("sqlite").tokenize(self.sql)
            prior = [t for t in self._tokens if t.end < start]
            require(prior and prior[-1].text.upper() == "JOIN")
            pos = prior[-2 if old[index].kind else -1].start
        target = at_path(self.expected, expression_path(block))
        existing = target.args.get("joins") or []
        target.set("joins", existing[:index] + [j.copy() for j in joins] + existing[index:])
        self._put(pos, pos, " " + " ".join(j.sql("sqlite") for j in joins) + " ")

    def finish(self):
        require(self.edits)
        sql = self.sql
        limit = len(sql)
        for (start, stop), replacement in sorted(self.edits.items(), reverse=True):
            require(stop <= limit)
            sql = sql[:start] + replacement + sql[stop:]
            limit = start
        parsed = single(sql)
        require(first_denied(cells(self.expected), cells(parsed), lambda *_: False) is None)
        return sql


def unique(items):
    it = iter(items)
    value = next(it, None)
    require(value is not None and next(it, None) is None)
    return value


def fields(schema, table):
    names = schema.columns[table]
    result = {fold(n): n for n in names}
    require(len(result) == len(names))
    return result
