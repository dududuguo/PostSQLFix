"""Recover one malformed literal, never an existing value or SQL fragment."""

import re

from sqlglot import exp, tokenize
from sqlglot.errors import SqlglotError, TokenError
from sqlglot.tokens import TokenType

from postsqlfix.repair.scoped_roles import owner, sources


def _numeric_siblings(tree, schema, types):
    """A cast on one scalar supplies the type for the same field in its arithmetic peers."""
    if not isinstance(tree, exp.Select) or len(tree.expressions) != 1 or tree.find(exp.With):
        return False
    arithmetic = (exp.Add, exp.Sub, exp.Mul, exp.Div)
    pending = [tree.expressions[0].unalias()]
    fields = set()
    bare = []
    declared = False
    while pending:
        term = pending.pop()
        while isinstance(term, exp.Paren):
            term = term.this
        if isinstance(term, arithmetic):
            pending.extend((term.left, term.right))
            continue
        if isinstance(term, exp.Literal) and not term.is_string:
            continue
        if isinstance(term, exp.Cast) and term.is_type("decimal") and not term.to.expressions:
            declared = True
            term = term.this
        else:
            bare.append(term)
        if not isinstance(term, exp.Subquery) or not isinstance(term.this, exp.Select):
            return False
        q = term.this
        if len(q.expressions) != 1 or q.find(*arithmetic):
            return False
        col = q.expressions[0].unalias()
        if not isinstance(col, exp.Column):
            return False
        role = owner(sources(q, schema), col)
        if not role or schema.get_column_type(role.table, col.name) not in types:
            return False
        fields.add((role.table, col.name))
    if not declared or len(fields) != 1 or not bare:
        return False
    for node in bare:
        node.replace(exp.Cast(this=node.copy(), to=exp.DataType.build("NUMERIC")))
    return True


def close_numeric(sql, schema, config):
    """Close one missing scalar delimiter at a declared type boundary."""
    from postsqlfix.repair.frame import _query
    from postsqlfix.repair.postgres_plan import render

    if "::" not in sql:
        return None
    tokens = tokenize(sql, read="postgres")
    depth = 0
    for token in tokens:
        depth += (token.token_type == TokenType.L_PAREN) - (token.token_type == TokenType.R_PAREN)
        if depth < 0:
            return None
    if depth != 1:
        return None
    targets = config.native_rules["repair"].get("numeric_casts", ())
    positions = [
        t.start
        for t, n in zip(tokens, tokens[1:])
        if t.token_type == TokenType.DCOLON and n.text.lower() in targets
    ]
    if not 0 < len(positions) <= 8:
        return None
    candidates = set()
    for pos in positions:
        try:
            tree = _query(sql[:pos] + ")" + sql[pos:], "postgres").copy()
            if _numeric_siblings(tree, schema, config.native_rules["families"]["text"]):
                fixed = render(tree)
                if fixed:
                    candidates.add(fixed)
        except (ValueError, SqlglotError):
            continue
    return next(iter(candidates)) if len(candidates) == 1 else None


def evidence(question):
    parts = re.split(r"(?im)^Evidence:[ \t]*", question or "")
    return parts[1] if len(parts) == 2 else ""


def complete_literal(sql, question, schema, rules):
    from postsqlfix.repair.frame import _query

    if any(s in sql for s in (";", "--", "/*", "$", "\\", '"')):
        return None
    try:
        tokenize(sql, read="postgres")
        return None
    except TokenError:
        pass

    # One unescaped apostrophe within a word. Both neighboring characters
    # and the inserted quote must be inside the same resulting string token.
    inside = list(re.finditer(r"(?<=\w)'(?=\w)", sql))
    if len(inside) == 1:
        i = inside[0].start()
        candidate = sql[:i] + "'" + sql[i:]
        if any(
            t.token_type == TokenType.STRING and t.start < i - 1 and i + 2 < t.end
            for t in tokenize(candidate, read="postgres")
        ):
            _query(candidate, "postgres")
            return candidate

    # A dangling opening quote at the end of a filter has no payload to
    # preserve. Require one explicit, unqualified equality from the input.
    if not question or not sql.endswith("'") or not rules.get("complete_literal"):
        return None
    text = evidence(question)
    if not text:
        return None
    probe = _query(sql + "'", "postgres")
    if not isinstance(probe, exp.Select) or probe.find(exp.Subquery, exp.With):
        return None
    where = probe.args.get("where")
    term = where.this if where else None
    while isinstance(term, exp.And):
        term = term.right
    if not isinstance(term, exp.EQ) or not isinstance(term.this, exp.Column):
        return None
    right = term.expression
    if not isinstance(right, exp.Literal) or not right.is_string or right.this:
        return None
    col = term.this
    end = col.this.meta.get("end")
    if end is None or not re.fullmatch(r"\s*=\s*'", sql[end + 1 :]):
        return None
    roles = sources(probe, schema)
    role = owner(roles, col)
    if not role or sum(col.name in r.columns for r in roles) != 1:
        return None
    if schema.get_column_type(role.table, col.name) not in rules.get("literal_types", ()):
        return None
    pattern = rf"(?<![\w.]){re.escape(col.name)}\s*=\s*"
    hits = list(re.finditer(pattern, text, re.I | re.ASCII))
    values = set()
    for hit in hits:
        match = re.match(r"'([^'\\;\x00-\x1f]{1,128})'(?=$|[.,;\s])", text[hit.end() :])
        if not match:
            return None
        values.add(match[1])
    if len(values) != 1:
        return None
    candidate = sql + values.pop() + "'"
    _query(candidate, "postgres")
    return candidate
