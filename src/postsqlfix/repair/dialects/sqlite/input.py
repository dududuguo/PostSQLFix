"""Recover one SQL payload from an incomplete generation envelope."""

import re

from sqlglot import exp
from sqlglot.errors import SqlglotError

from postsqlfix.core.cqs import sqlite_name as fold

from .edits import require, single, unique


def unwrap(raw: str) -> str:
    """Accept one SQL block, including a generation stopped before the closing fence."""
    if not raw.lstrip().startswith("```"):
        return raw
    header, _, body = raw.strip().partition("\n")
    if header.strip().lower() not in {"```sql", "```sqlite"}:
        raise ValueError("Expected a SQL or SQLite code block")
    prefix, _, last = body.rpartition("\n")
    if last.strip() == "```":
        body = prefix
    if "```" in body:
        raise ValueError("Expected one fenced SQLite SELECT query")
    return body.strip()


_FENCE = "```"
_OPEN = re.compile(r"(?i)sql(?:ite)?\s+")
_INTRO = re.compile(r"(?i)\bSQL\s+query(?:\s+(?:should|would)\s+be)?\s*:\s*$")
_PROSE = re.compile(r"(?i)^\s*(?:explanation\s*:|this query\b|this will\b)")


def _one_body(text):
    text = text.strip()
    if not re.match(r"(?i)^(select|with)\b", text):
        return None
    try:
        single(text)
    except (SqlglotError, ValueError, RecursionError):
        return None
    return text


def _introduction(text):
    if not _INTRO.search(text) or re.search(r";|--|/\*|\x00", text):
        return False
    # A generated instruction can itself start with "select the ...".
    # Reject a competing query, including a second query in the prose.
    rest = re.sub(r"(?i)^\s*select\s+the\s+", "", text)
    return not re.search(r"(?i)\b(?:SELECT|WITH\s+\w+\s+AS\s*\(|DELETE|UPDATE|INSERT|DROP)\b", rest)


def _explanation(text):
    return bool(_PROSE.match(text) and not re.search(r";|--|/\*|\x00", text))


def serialized_payload(raw):
    """A serialized one-message list is not SQL. Reject multiple alternatives."""
    text = raw.strip()
    if (
        not text.startswith(("['", '["'))
        or not text.endswith(text[1] + "]")
        or text.count(text[1]) != 2
        or text.count(_FENCE) != 2
        or len(text) > 65536
        or "\\" in text
    ):
        return None
    return recover_body(text[2:-2], extended=True)


def recover_body(raw, *, extended=False):
    count = raw.count(_FENCE)
    if count != 1 and not (extended and count in (2, 3)):
        return None
    from postsqlfix.repair.frame import _query

    try:
        _query(raw, "sqlite")
        return None
    except (SqlglotError, ValueError, RecursionError):
        pass
    if count == 3:
        # Orphan closing fence and a restatement. Never pick a winner.
        first, between, second, tail = raw.split(_FENCE)
        header = _OPEN.match(second)
        if not header or not _explanation(between):
            return None
        if tail.strip() not in ("", '"]', "']") and not _explanation(tail):
            return None
        if first.strip() != second[header.end() :].strip():
            return None
        return _one_body(first)
    if count == 2:
        intro, block, tail = raw.split(_FENCE)
        header = _OPEN.match(block)
        if not header or not _introduction(intro) or (tail.strip() and not _explanation(tail)):
            return None
        return _one_body(block[header.end() :])
    prefix, _, suffix = raw.partition("```")
    # A partial opening fence after a prose introduction, or an orphan
    # closing fence after the query. Never pick between two SQL blocks.
    opening = _OPEN.match(suffix)
    if opening:
        if not prefix.rstrip().endswith(":") or re.search(r";|--|/\*", prefix):
            return None
        if re.search(r"""['"\[]""", prefix) and not (extended and _introduction(prefix)):
            return None
        # A complete statement before the delimiter competes with the payload.
        try:
            _query(prefix.rstrip()[:-1], "sqlite")
            return None
        except (SqlglotError, ValueError):
            pass
        body = suffix[opening.end() :].strip()
    else:
        if not prefix.endswith((" ", "\n", "\t", "\r")):
            return None
        if re.search(
            r"(?i);|--|/\*|^\s*(?:select|with|union|where|join|and|or|order|group|limit|having|from)\b",
            suffix,
        ):
            return None
        if suffix.strip() and not re.fullmatch(r"""(?s)\s*(?:[\w*#-].*?)?["']\]\s*""", suffix):
            return None
        body = prefix.strip()
    return _one_body(body)


def restore_cte_header(sql, schema):
    """Infer a missing leading WITH name AS ( from the only unbound source."""
    if not schema or ")" not in sql or not re.match(r"(?i)^\s*SELECT\b", sql):
        return None
    try:
        single(sql)
        return None
    except (SqlglotError, ValueError, RecursionError):
        pass
    try:
        tree = single('WITH "__header" AS (' + sql)
        clause = tree.args.get("with")
        require(isinstance(tree, exp.Select) and isinstance(clause, exp.With))
        require(len(list(tree.find_all(exp.With))) == 1)
        head, *rest = clause.expressions
        require(isinstance(head.this, exp.Select))
        physical = {fold(t) for t in schema.tables}
        declared = [fold(t.alias) for t in rest]
        require(len(set(declared)) == len(declared) and not physical.intersection(declared))
        sources = list(tree.find_all(exp.Table))
        require(
            all(isinstance(t.this, exp.Identifier) and not t.catalog and not t.db for t in sources)
        )
        first = {fold(t.name) for t in head.this.find_all(exp.Table)}
        require(first <= physical)
        identifiers = {fold(t.name): t.name for t in sources}
        missing = unique(set(identifiers) - physical - set(declared))
        # Only backward references, with every recovered CTE on a path to the result.
        needed = {fold(t.name) for t in sources if t.find_ancestor(exp.CTE) is None}
        for cte in reversed(rest):
            name = fold(cte.alias)
            require(name in needed)
            needed.remove(name)
            needed.update(fold(t.name) for t in cte.this.find_all(exp.Table))
        require(needed - physical == {missing})
        name = exp.to_identifier(identifiers[missing], quoted=True).sql("sqlite")
        fixed = f"WITH {name} AS (" + sql
        single(fixed)
        return fixed
    except (SqlglotError, KeyError, ValueError, RecursionError):
        return None


def scalar_list(sql):
    """Restore parentheses around a list of one-column, LIMIT 1 subqueries."""
    from sqlglot import Dialect
    from sqlglot.tokens import TokenType as T

    try:
        tokens = Dialect.get_or_raise("sqlite").tokenize(sql)
        n = unique(
            i
            for i in range(len(tokens) - 2)
            if [t.token_type for t in tokens[i : i + 3]] == [T.IN, T.L_PAREN, T.SELECT]
        )
        depth = 0
        start = n + 2
        parts = []
        for i in range(start, len(tokens)):
            token = tokens[i]
            if depth == 0 and token.token_type in (T.COMMA, T.R_PAREN):
                if token.token_type == T.COMMA and tokens[i + 1].token_type != T.SELECT:
                    continue
                segment = sql[tokens[start].start : tokens[i - 1].end + 1]
                item = single(segment)
                require(isinstance(item, exp.Select) and len(item.expressions) == 1)
                require(not item.args.get("offset") and not item.find(exp.Star))
                limit = item.args.get("limit")
                require(limit and limit.expression == exp.Literal.number(1))
                parts.append((tokens[start].start, tokens[i - 1].end + 1))
                if token.token_type == T.R_PAREN:
                    break
                start = i + 1
            elif token.token_type == T.L_PAREN:
                depth += 1
            elif token.token_type == T.R_PAREN:
                depth -= 1
        else:
            return None
        require(2 <= len(parts) <= 8)
        for a, b in reversed(parts):
            sql = sql[:a] + "(" + sql[a:b] + ")" + sql[b:]
        tree = single(sql)
        require(
            any(
                len(term.expressions) == len(parts)
                and all(isinstance(t, exp.Subquery) for t in term.expressions)
                for term in tree.find_all(exp.In)
            )
        )
        return sql
    except (SqlglotError, ValueError, IndexError, RecursionError):
        return None
