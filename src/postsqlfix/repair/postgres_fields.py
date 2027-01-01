"""Small, closed expressions for explicitly defined but unbound fields.

The SQL must diagnose the slots. Input evidence can resolve a label or an
ordering; no snippet from it is ever inserted as executable SQL.
"""

import re

from sqlglot import exp

from postsqlfix.repair.postgres_literals import evidence
from postsqlfix.repair.role_paths import column
from postsqlfix.repair.scoped_roles import owner, sources


def vocabulary(question, rules):
    """Only complete name-to-name assertions can select an input field."""
    if not rules.get("explicit_names"):
        return {}
    facts = {}
    for statement in evidence(question).split(";"):
        match = re.fullmatch(
            r"([a-z_]\w*)\s+(?:means|refers to)\s+([a-z_]\w*)", statement.strip(), re.I | re.ASCII
        )
        if match:
            facts.setdefault(match[1].lower(), set()).add(match[2].lower())
    return {name: next(iter(values)) for name, values in facts.items() if len(values) == 1}


def _missing(col, sites, roles):
    return (
        isinstance(col, exp.Column)
        and sites.get(id(col)) in {"COLUMN_NOT_FOUND", "COLUMN_NOT_FOUND_NEEDS_JOIN"}
        and len(col.parts) <= 2
        and not owner(roles, col)
    )


def _sole_use(block, col):
    return sum((c.table, c.name) == (col.table, col.name) for c in block.find_all(exp.Column)) == 1


def _comparison(term, sites, roles, block, schema, fields, text, types):
    # A selector and a measured value on one row are one named slot.
    # Both source attributes must be absent and have no other use.
    if not isinstance(term, exp.And):
        return None
    tag, measure = term.left, term.right
    if not isinstance(tag, exp.EQ) or not isinstance(
        measure, (exp.EQ, exp.GT, exp.GTE, exp.LT, exp.LTE)
    ):
        return None
    k, v = tag.this, measure.this
    label, value = tag.expression, measure.expression
    if not all(_missing(c, sites, roles) and _sole_use(block, c) for c in (k, v)):
        return None
    if (
        not k.table
        or k.table != v.table
        or k.name.split("_")[-1] not in fields["label_suffixes"]
        or v.name.split("_")[-1] not in fields["value_suffixes"]
        or not isinstance(label, exp.Literal)
        or not label.is_string
        or not re.fullmatch(r"[\w -]{1,128}", label.this)
        or not isinstance(value, exp.Literal)
        or value.is_string
    ):
        return None
    role = next((r for r in roles if r.name == k.table), None)
    if not role:
        return None
    op = {exp.EQ: "=", exp.GT: ">", exp.LT: "<", exp.GTE: ">=", exp.LTE: "<="}[type(measure)]
    # Require a single explicit comparison for this label. The operator and
    # numeric threshold must already be identical in the source.
    claims = [
        part.strip()
        for part in text.split(";")
        if re.match(re.escape(label.this) + r"\b", part.strip(), re.I)
    ]
    if len(claims) != 1:
        return None
    match = re.fullmatch(
        re.escape(label.this)
        + r"(?: [\w -]+)? (?:refers to|means|is) (\w+)\s*"
        + op
        + r"\s*('?)"
        + re.escape(value.this)
        + r"\2",
        claims[0],
        re.I | re.ASCII,
    )
    if not match:
        return None
    names = [c for c in role.columns if c.lower() == match[1].lower()]
    if len(names) != 1 or schema.get_column_type(role.table, names[0]) not in types:
        return None
    return type(measure)(this=column(role.name, names[0]), expression=value.copy())


def _rank(term, sites, roles, block, schema, fields, text):
    # Global numeric rank 1, preserving ties. No partitions, additional
    # filters, existing window, or other ranking convention is inferred.
    if not isinstance(term, exp.EQ) or not _missing(term.this, sites, roles):
        return None
    rank = term.this
    if not (
        _sole_use(block, rank)
        and rank.name.endswith("_rank")
        and isinstance(term.expression, exp.Literal)
        and term.expression.is_int
        and term.expression.this == "1"
    ):
        return None
    metric = rank.name[:-5]
    if not re.fullmatch(r"[a-z_][a-z_0-9]*", metric):
        return None
    if rank.table and not any(r.name == rank.table for r in roles):
        return None
    if any(rank.name in r.columns for r in roles):
        return None
    opts = [r for r in roles if metric in r.columns]
    if len(opts) != 1 or schema.get_column_type(opts[0].table, metric) not in fields["rank_types"]:
        return None
    declarations = [
        p.strip()
        for p in text.split(";")
        if p.strip()
        and not re.fullmatch(r"(?:[\w -]+ (?:refers to|means) )?rank\s*=\s*1", p.strip(), re.I)
    ]
    if len(declarations) != 1:
        return None
    m = re.fullmatch(
        r"(?:[\w -]+ (?:refers to|means) )?rank (?:by|based on) (?:the )?"
        + re.escape(metric)
        + r" (?:in )?(asc(?:ending)?|desc(?:ending)?)(?: order)?",
        declarations[0],
        re.I,
    )
    if (
        not m
        or len(sites) != 1
        or block.find(exp.AggFunc, exp.Window, exp.Subquery)
        or block.args.get("group")
    ):
        return None
    if any(
        j.side or j.kind not in ("", "INNER") or not j.args.get("on")
        for j in block.args.get("joins", ())
    ):
        return None
    agg = exp.Max if m[1].lower().startswith("desc") else exp.Min
    field = column(opts[0].name, metric)
    # Use the very same FROM and JOIN domain, not a different base table.
    query = exp.Select(expressions=[agg(this=field.copy())])
    for key in ("from", "from_", "joins"):
        if block.args.get(key):
            query.set(key, block.copy().args[key])
    return exp.EQ(this=field, expression=exp.Subquery(this=query))


def join_identifier(sql, block, sites, schema):
    """Repair a split identifier only if neither operand can be read."""
    roles = sources(block, schema)
    if not roles or block.parent is not None:
        return
    for node in list(block.find_all(exp.Sub)):
        left, right = node.left, node.right
        if (
            not _missing(left, sites, roles)
            or not _missing(right, sites, roles)
            or right.table
            or not left.table
            or left.this.quoted
            or right.this.quoted
        ):
            continue
        start = left.this.meta.get("start")
        end = right.this.meta.get("end")
        if start is None or end is None:
            continue
        name = sql[start : end + 1]
        if name.lower() != left.name + "-" + right.name:
            continue
        role = next((r for r in roles if r.name == left.table), None)
        if role and name in role.columns:
            node.replace(column(role.name, name))


def derive(block, sites, schema, config, question):
    text = evidence(question)
    fields = config.native_rules.get("repair", {}).get("virtual_fields")
    clause = block.args.get("where")
    if not fields or not text or not clause or block.parent is not None:
        return False
    roles = sources(block, schema)
    if not roles:
        return False
    args = (clause.this, sites, roles, block, schema, fields, text)
    replaced = _rank(*args) or _comparison(*args, config.native_rules["families"]["numeric"])
    if replaced is None:
        return False
    clause.set("this", replaced)
    return True
