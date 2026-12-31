"""Local rewrites for PostgreSQL engine hints with an unambiguous target."""

import re

import sqlglot
from sqlglot import exp
from sqlglot.errors import SqlglotError
from sqlglot.optimizer.scope import traverse_scope


def _name(identifier):
    if not isinstance(identifier, exp.Identifier):
        return ""
    return identifier.name if identifier.args.get("quoted") else identifier.name.lower()


def _catalog_name(column, catalog):
    logical = _name(column.this)
    if logical in catalog:
        return None

    def normalized(s):
        return re.sub(r"[\s_-]", "", s).casefold()

    names = [c for c in catalog if normalized(c) == normalized(logical)]
    return names[0] if len(names) == 1 else None


def fix_postgres_hint(sql, message, errors, schema):
    """Keep literals untouched. Defer ambiguous hints to the proposer."""
    if not message:
        return sql, 0
    message = message.removeprefix("Error executing SQL: ").removeprefix(
        "no such column or table: "
    )
    try:
        tree = sqlglot.parse_one(sql, read="postgres")
        if not isinstance(tree, exp.Query):
            return sql, 0
        if re.search(
            r"function\s+round\((double precision|real),\s*integer\) does not exist", message, re.I
        ):
            rounds = [r for r in tree.find_all(exp.Round) if r.args.get("decimals") is not None]
            if len(rounds) == 1:
                r = rounds[0]
                r.set("this", exp.Cast(this=r.this.copy(), to=exp.DataType.build("NUMERIC")))
                return tree.sql(dialect="postgres"), 1

        entries = []
        for scope in traverse_scope(tree):
            sources = {}
            for _, (_, source) in scope.selected_sources.items():
                if isinstance(source, exp.Table):
                    base = _name(source.this)
                    alias = source.args.get("alias")
                    sources[_name(alias.this) if alias else base] = base
            for col in scope.columns:
                if col.find_ancestor(exp.Query) is scope.expression:
                    entries.append((scope, sources, col))

        alias_hint = re.search(
            r'invalid reference to FROM-clause entry for table "([^"]+)".*?'
            r'Perhaps you meant to reference the table alias "([^"]+)"',
            message,
            re.I | re.S,
        )
        if alias_hint:
            old, alias = alias_hint.groups()
            refs = [
                (s, c)
                for s, src, c in entries
                if _name(c.args.get("table")) == old
                and old not in src
                and src.get(alias) == old
                and list(src.values()).count(old) == 1
            ]
            if refs and len({id(scope) for scope, _ in refs}) == 1:
                for _, col in refs:
                    col.set("table", exp.to_identifier(alias, quoted=True))
                return tree.sql(dialect="postgres"), len(refs)

        hint = re.search(r"column\s+(.+?)\s+does not exist[^\n]*", message, re.I)
        suggested = re.findall(r'\bthe column "([^"]+)"', message.split("HINT:", 1)[-1], re.I)
        if hint and len(suggested) == 1 and "." in suggested[0]:
            qualifier, target = suggested[0].rsplit(".", 1)
            missing = hint.group(1).rsplit(".", 1)[-1].strip('"')
            refs = [
                c
                for _, src, c in entries
                if _name(c.this) == missing
                and (not c.table or _name(c.args.get("table")) == qualifier)
                and target in schema.columns.get(src.get(qualifier), ())
            ]
            if len(refs) == 1:
                refs[0].set("this", exp.to_identifier(target, quoted=True))
                refs[0].set("table", exp.to_identifier(qualifier, quoted=True))
                return tree.sql(dialect="postgres"), 1

        targets = {e.target for e in errors if e.error_type == "COLUMN_NOT_FOUND"}
        replacements = []
        for _, src, col in entries:
            qualified = f"{col.table}.{col.name}"
            if col.table and qualified in targets:
                catalog = schema.columns.get(src.get(_name(col.args.get("table"))), ())
                replacement = _catalog_name(col, catalog)
                if replacement:
                    replacements.append((col, replacement))
        if len(replacements) == 1:
            col, replacement = replacements[0]
            col.set("this", exp.to_identifier(replacement, quoted=True))
            return tree.sql(dialect="postgres"), 1

        if "operator does not exist: date ~~ unknown" in message.lower():
            matches = [
                node
                for node in tree.find_all(exp.Like)
                if isinstance(node.this, exp.Column)
                and isinstance(node.expression, exp.Literal)
                and node.expression.is_string
                and re.fullmatch(r"\d{4}-(?:0[1-9]|1[0-2])%", node.expression.this)
            ]
            if len(list(tree.find_all(exp.Like))) == 1 and matches:
                node = matches[0]
                date = exp.Anonymous(
                    this="TO_CHAR", expressions=[node.this.copy(), exp.Literal.string("YYYY-MM")]
                )
                node.replace(
                    exp.EQ(this=date, expression=exp.Literal.string(node.expression.this[:-1]))
                )
                return tree.sql(dialect="postgres"), 1
    except (SqlglotError, ValueError):
        pass
    return sql, 0
