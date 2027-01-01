"""SQLite alignment for a single case or padding mismatch in a text equality."""

import re

from sqlglot import exp
from sqlglot.errors import SqlglotError

from postsqlfix.repair.feedback import EMPTY, observe
from postsqlfix.repair.repair_executor import SQLiteExecutor
from postsqlfix.repair.scoped_roles import owner, sources
from postsqlfix.repair.structural_frame import at_path
from postsqlfix.validation.bindings import expression_path

from .edits import Script, plain_column, quote, require, single, unique


def _stored(executor, table, field, old, limit):
    """Count distinct bytes in SQLite, even when the executor returns only one row."""
    key = old.strip(" ").lower()
    if not key or not old.isascii() or not old.isprintable() or len(old) > limit:
        return None
    relation = exp.to_identifier(table, quoted=True).sql("sqlite")
    col = quote("_v", field).sql("sqlite")
    rhs = exp.Literal.string(key).sql("sqlite")
    probe = (
        f"SELECT COUNT(*), MIN(v) FROM (SELECT DISTINCT {col} COLLATE BINARY AS v "
        f"FROM main.{relation} AS \"_v\" WHERE typeof({col}) = 'text' "
        f"AND lower(trim({col})) = {rhs} LIMIT 2)"
    )
    rows, error = executor.execute(probe, timeout=2)
    require(error is None and rows and len(rows) == 1)
    n, value = rows[0]
    require(type(n) is int and n in (0, 1))
    if not n or value == old:
        return None
    require(isinstance(value, str) and value.isascii() and value.isprintable())
    # Search the whole spelling class, including padded variants. Only
    # remove input padding. Never copy stored padding into the predicate.
    require(len(value) <= limit and value == value.strip(" ") and value.lower() == key)
    return value


def align_spelling(sql, executor, validator, limit):
    """Keep the original SQL unless exactly one literal has a unique stored form."""
    if type(executor) is not SQLiteExecutor or not executor.connection_config.get(
        "read_only", True
    ):
        return None
    try:
        tree = single(sql)
        schema = validator.schema
        roles = sources(tree, schema)
        require(roles and tree.args.get("where") and len(list(tree.find_all(exp.Select))) == 1)
        require(observe(executor, sql)[1] == EMPTY)
        condition = tree.args["where"].this.unnest()
        terms = list(condition.flatten()) if isinstance(condition, exp.And) else [condition]
        require(len(terms) <= 8 and not condition.find(exp.Or, exp.Not))
        options = []
        for term in terms:
            term = term.unnest()
            if not isinstance(term, exp.EQ) or not plain_column(term.left):
                continue
            col, literal = term.left, term.right
            if not isinstance(literal, exp.Literal) or not literal.is_string:
                continue
            role = owner(roles, col)
            require(role and role.table in schema.dialect_metadata.get("comparison_keys", {}))
            key = role.table, col.name
            if col.name in schema.primary_keys.get(role.table, ()) or any(
                key in edge for edge in schema.foreign_keys
            ):
                continue
            if not re.match(r"^(?:TEXT|(?:VAR)?CHAR|CLOB)\b", schema.types.get(key) or "", re.I):
                continue
            value = _stored(executor, *key, literal.this, limit)
            if value is not None:
                options.append((col, literal, value))
        col, literal, value = unique(options)
        script = Script(sql, tree)
        _, pos = script.span(col.this)
        token = literal.sql("sqlite")
        match = re.match(r"\s*==?\s*" + re.escape(token), sql[pos:])
        require(match)
        end = pos + match.end()
        new = exp.Literal.string(value)
        at_path(script.expected, expression_path(literal)).replace(new)
        script._put(end - len(token), end, new.sql("sqlite"))
        candidate = script.finish()
        require(not validator.validate_sql(candidate).errors)
        require(observe(executor, candidate, candidate=True)[1] is None)
        return candidate
    except (ValueError, KeyError, IndexError, SqlglotError, RecursionError):
        return None
