"""Dialect-local operator templates. Arguments always come from the source tree."""

import re

from sqlglot import exp, tokenize
from sqlglot.tokens import TokenType

from postsqlfix.repair.scoped_roles import owner, sources
from postsqlfix.repair.structural_frame import at_path


def preserves_call_names(sql, tree):
    """A normalized built-in cannot stand in for a quoted user function."""
    if '"' not in sql:
        return True
    quoted = {
        (node.meta.get("start"), node.name) for node in tree.find_all(exp.Identifier) if node.quoted
    }
    tokens = tokenize(sql, read="postgres")
    return all(
        (head.start, head.text) in quoted
        for head, tail in zip(tokens, tokens[1:])
        if head.token_type == TokenType.IDENTIFIER and tail.token_type == TokenType.L_PAREN
    )


def _type(node, schema):
    if not isinstance(node, exp.Column):
        return None
    block = node.find_ancestor(exp.Select)
    role = owner(sources(block, schema), node)
    if role:
        return (schema.get_column_type(role.table, node.name) or "").lower()
    return None


def _calendar(arg, schema, rules):
    typ = _type(arg, schema)
    if typ in rules.get("calendar_types", ()):
        return arg.copy()
    if typ in rules.get("calendar_text_inputs", ()):
        return exp.cast(arg.copy(), "date")
    if isinstance(arg, (exp.CurrentDate, exp.CurrentTimestamp)):
        return arg.copy()
    return None


def _rewrite(node, name, operation, schema, rules):
    args = node.expressions if isinstance(node, exp.Anonymous) else [node.this]
    if operation == "extract" and len(args) == 1 and name in ("YEAR", "MONTH"):
        value = _calendar(args[0], schema, rules)
        if value is not None:
            return exp.Extract(this=exp.Var(this=name), expression=value)
    if operation == "calendar_text" and len(args) == 2:
        fmt, value = args
        if (
            isinstance(fmt, exp.Literal)
            and fmt.is_string
            and fmt.this in rules.get("calendar_formats", ())
        ):
            value = _calendar(value, schema, rules)
            if value is not None:
                return exp.TimeToStr(this=value, format=fmt.copy())
    if len(args) == 2 and operation in ("divide", "subtract"):
        left, right = (
            a.copy() if isinstance(a, (exp.Subquery, exp.Paren)) else exp.Paren(this=a.copy())
            for a in args
        )
        if operation == "divide":
            return exp.Paren(this=exp.Div(this=left, expression=right, typed=True, safe=False))
        return exp.Paren(this=exp.Sub(this=left, expression=right))
    return None


def apply_operators(tree, errors, schema, config):
    rules = config.native_rules.get("repair", {})
    changed = False
    if any(e.context.get("dialect_rule", e.error_type) == "FUNCTION_FLOAT_CAST" for e in errors):
        rounds = [n for n in tree.find_all(exp.Round) if n.args.get("decimals") is not None]
        if len(rounds) == 1:
            node = rounds[0]
            node.set("this", exp.Cast(this=node.this.copy(), to=exp.DataType.build("NUMERIC")))
            changed = True
    if any(e.context.get("dialect_rule", e.error_type) == "FUNCTION_INCOMPATIBLE" for e in errors):
        installed = (schema.dialect_metadata or {}).get("overloads", {})
        # Bottom-up so a parent consumes the already checked child term.
        for node in reversed(list(tree.find_all(exp.Anonymous, exp.Year, exp.Month))):
            if isinstance(node.parent, exp.Dot) or isinstance(node.this, exp.Identifier):
                continue
            name = node.name.upper() if isinstance(node, exp.Anonymous) else node.sql_name()
            operation = rules.get("operators", {}).get(name)
            if (
                not operation
                or not config.get_incompatible_function_info(name)
                or name.lower() in installed
                or name.lower() in (schema.functions or ())
            ):
                continue
            target = _rewrite(node, name, operation, schema, rules)
            if target is not None:
                node.replace(target)
                changed = True
    fmt = rules.get("date_like_format")
    for error in errors:
        if error.error_type != "TYPE_MISMATCH" or "operator_path" not in error.context:
            continue
        node = at_path(tree, error.context["operator_path"])
        kind = error.context["operands"]
        if (
            kind == "calendar"
            and isinstance(node, exp.Column)
            and node.name == error.target
            and _type(node, schema) in rules.get("calendar_text_inputs", ())
        ):
            node.replace(exp.cast(node.copy(), "date"))
            changed = True
            continue
        if (
            kind == "interval_ratio"
            and rules.get("interval_ratio") == "epoch"
            and isinstance(node, exp.Div)
        ):
            if node.sql(dialect="postgres") != error.target:
                continue
            for slot in ("this", "expression"):
                node.set(
                    slot, exp.Extract(this=exp.Var(this="EPOCH"), expression=node.args[slot].copy())
                )
            changed = True
        elif (
            isinstance(node, (exp.Avg, exp.Sum))
            and kind == node.key
            and kind in rules.get("numeric_inputs", ())
        ):
            if (
                isinstance(node.this, exp.Column)
                and node.this.name == error.target
                and _type(node.this, schema) in config.native_rules["families"]["text"]
            ):
                node.set("this", exp.Cast(this=node.this.copy(), to=exp.DataType.build("NUMERIC")))
                changed = True
        elif fmt and isinstance(node, (exp.Like, exp.ILike)) and kind == node.key:
            col, pattern = node.this, node.expression
            if (
                isinstance(col, exp.Column)
                and col.name == error.target
                and _type(col, schema) == "date"
                and isinstance(pattern, exp.Literal)
                and pattern.is_string
                and re.fullmatch(r"\d{4}(?:-\d{2}){0,2}-?%", pattern.this)
            ):
                node.set("this", exp.TimeToStr(this=col.copy(), format=exp.Literal.string(fmt)))
                changed = True
    return changed
