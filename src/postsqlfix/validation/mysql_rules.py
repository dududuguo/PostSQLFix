"""MySQL 8 diagnostics with source-local edits. Never regenerate the entire SQL."""

import re

from sqlglot import Dialect, exp, parse_one
from sqlglot.errors import SqlglotError

from postsqlfix.diagnostics.error_model import ValidationError
from postsqlfix.validation.mysql_blocks import block_issues


def _quoted(name, config):
    q = config.identifier_quote
    return q + name.replace(q, q + q) + q


def _span(sql, node):
    start, end = node.meta.get("start"), node.meta.get("end")
    if start is None or end is None or sql[start : end + 1].casefold() != node.name.casefold():
        return None
    return start, end + 1


def _issue(kind, component, name, message, hint, edit=None):
    return ValidationError(
        layer="beta",
        error_type=kind,
        component=component,
        target=name,
        message=message,
        suggestion=hint,
        fix_action="REPLACE" if edit else "MANUAL_FIX",
        context={"mysql_edit": edit} if edit else {},
    )


# Aggregates whose MySQL 8.0 signature admits DISTINCT. The variance family does not.
DISTINCT_AGGREGATES = {"AVG", "COUNT", "GROUP_CONCAT", "MAX", "MIN", "SUM"}


def _rename_obstacle(target, gap, argument):
    """Why replacing the name alone would not call the built-in target, if so."""
    if gap.strip():
        return f"Write {target} directly before its opening parenthesis, without a comment."
    try:
        query = parse_one("SELECT " + argument, read="mysql")
    except SqlglotError:
        query = None
    parts = {k for k, v in query.args.items() if v} if isinstance(query, exp.Select) else set()
    if "distinct" in parts and target.upper() not in DISTINCT_AGGREGATES:
        return (
            f"{target} does not accept DISTINCT. Preserve DISTINCT. "
            "No local rename is authorized for this call."
        )
    if (
        not parts
        or parts - {"expressions", "distinct"}
        or len(query.expressions) != 1
        or isinstance(query.expressions[0], exp.Alias)
        or query.expressions[0].is_star
        and (
            target.upper() != "COUNT"
            or "distinct" in parts
            or not isinstance(query.expressions[0], exp.Star)
        )
    ):
        return f"{target} takes a single expression."
    return None


def _renames(tree, sql, config):
    # SQLGlot drops source locations for some normalized aggregates. Check raw
    # function tokens, including arity, without matching strings or qualified UDFs.
    names = {k: v["rename"] for k, v in config.function_rewrites.items() if "rename" in v}
    upper = sql.upper()
    if not any(name in upper for name in names):
        return
    identifiers = {ident.meta.get("start") for ident in tree.find_all(exp.Identifier)}
    tokens = Dialect.get_or_raise(config.sqlglot_dialect).tokenize(sql)
    for i, token in enumerate(tokens[:-1]):
        name = token.text.upper()
        if (
            name not in names
            or token.start in identifiers
            or token.token_type.name != "VAR"
            or tokens[i + 1].token_type.name != "L_PAREN"
            or (i and tokens[i - 1].token_type.name in {"DOT", "PARAMETER", "SESSION_PARAMETER"})
        ):
            continue
        depth = 0
        for j in range(i + 2, len(tokens)):
            kind = tokens[j].token_type.name
            if depth == 0 and kind in ("COMMA", "R_PAREN"):
                if j > i + 2 and kind == "R_PAREN":
                    target, opening = names[name], tokens[i + 1].start
                    obstacle = _rename_obstacle(
                        target, sql[token.end + 1 : opening], sql[opening + 1 : tokens[j].start]
                    )
                    # MySQL only reads an aggregate name that touches its parenthesis.
                    yield _issue(
                        "MYSQL_STATISTIC",
                        "EXPRESSION",
                        name,
                        f"{name} has a configured MySQL substitution.",
                        obstacle or f"Use {target}.",
                        None if obstacle else (token.start, opening, target),
                    )
                break
            depth += (kind == "L_PAREN") - (kind == "R_PAREN")


def mysql_issues(tree, sql, config, *, schema=None):
    rules = config.structural_rules
    # SQLGlot also constructs Select nodes for incomplete projections.
    if rules.get("require_select_items") and any(
        not q.expressions for q in tree.find_all(exp.Select)
    ):
        yield ValidationError(
            "alpha", "SYNTAX_ERROR", "SELECT", "MySQL requires a nonempty SELECT list.",
            context={"diagnostic_only": True},
        )
        return
    yield from _renames(tree, sql, config)
    yield from block_issues(tree, rules, schema, sql)
    for node in tree.walk():
        if (
            rules.get("quote_reserved_identifiers")
            and isinstance(node, exp.Identifier)
            and not node.quoted
            and config.is_reserved_keyword(node.name)
        ):
            # A word following a dot is already interpreted as an identifier by MySQL.
            if isinstance(node.parent, exp.Column) and node.parent.table and node.arg_key == "this":
                continue
            if isinstance(node.parent, exp.Table):
                if (node.arg_key != "this" or node.parent.db or node.parent.catalog
                        or schema is None or not schema.has_table(node.name)):
                    continue
            elif not isinstance(node.parent, (exp.Alias, exp.Column, exp.TableAlias)):
                continue
            span = _span(sql, node)
            if span:
                yield _issue(
                    "MYSQL_RESERVED_NAME",
                    "IDENTIFIER",
                    node.name.lower(),
                    f"MySQL reserves {node.name} in this identifier position.",
                    "Quote the identifier and leave function calls intact.",
                    (*span, _quoted(node.name, config)),
                )
        elif (
            rules.get("global_set_order")
            and isinstance(node, exp.SetOperation)
            and node.args.get("order")
        ):
            yield from _global_order(node, sql, config)
        elif rules.get("reject_full_join") and isinstance(node, exp.Join) and node.side == "FULL":
            yield _issue(
                "MYSQL_FULL_JOIN",
                "JOIN",
                "FULL JOIN",
                "MySQL 8 does not implement FULL OUTER JOIN.",
                "Preserve unmatched rows on both sides and duplicate multiplicities.",
            )
        elif rules.get("reject_limit_membership") and isinstance(node, (exp.In, exp.Any, exp.All)):
            query = node.args.get("query") if isinstance(node, exp.In) else node.this
            if isinstance(query, exp.Subquery):
                query = query.this
            if isinstance(query, exp.Query) and query.args.get("limit"):
                yield _issue(
                    "MYSQL_LIMIT_MEMBERSHIP",
                    "SUBQUERY",
                    node.key,
                    f"MySQL does not support LIMIT directly in a {node.key.upper()} subquery.",
                    "Keep ORDER BY and LIMIT together inside a derived table. Preserve correlation.",
                )
        elif (
            isinstance(node, exp.Anonymous)
            and not isinstance(node.parent, exp.Dot)
            and len(node.expressions) == 1
            and not isinstance(node.this, exp.Identifier)
        ):
            # Anonymous keeps an Identifier only for a quoted name, a stored function.
            name = node.name.upper()
            if config.function_rewrites.get(name, {}).get("operator") != "max_minus_min":
                continue
            span = _span(sql, node)
            edit = None
            if (
                span
                and isinstance(node.expressions[0], exp.Column)
                and not node.expressions[0].is_star
                and not isinstance(node.parent, exp.Window)
            ):
                # Only duplicate a plain column, never a volatile expression or a window.
                part = node.expressions[0].sql(dialect="mysql")
                match = re.match(r"\s*\(\s*" + re.escape(part) + r"\s*\)", sql[span[1] :])
                if match:
                    edit = (span[0], span[1] + match.end(), f"(MAX({part}) - MIN({part}))")
            yield _issue(
                "MYSQL_STATISTIC",
                "EXPRESSION",
                name,
                f"{name} is not a built-in MySQL aggregate.",
                "Use MAX minus MIN with the same grouping or window for both.",
                edit,
            )


def _global_order(operation, sql, config):
    outputs = [item.alias_or_name.casefold() for item in operation.left.selects]
    for key in operation.args["order"].expressions:
        for col in key.walk(prune=lambda n: isinstance(n, exp.Query)):
            if not isinstance(col, exp.Column) or not col.table:
                continue
            edit = None
            qualifier = col.args["table"]
            span = _span(sql, qualifier)
            start = col.this.meta.get("start")
            if (
                span
                and start is not None
                and not col.db
                and not col.catalog
                and re.fullmatch(r"\s*\.\s*", sql[span[1] : start])
                and "*" not in outputs
            ):
                aliases = [
                    item.alias
                    for item in operation.left.selects
                    if isinstance(item, exp.Alias) and item.this == col
                ]
                output = None
                if not aliases and outputs.count(col.name.casefold()) == 1:
                    output = sql[start : col.this.meta["end"] + 1]
                    if config.is_reserved_keyword(col.name) and not col.this.quoted:
                        output = _quoted(col.name, config)
                elif (
                    len(aliases) == 1
                    and outputs.count(aliases[0].casefold()) == 1
                    and col.name.casefold() not in outputs
                ):
                    output = _quoted(aliases[0], config)
                if output is not None:
                    edit = (span[0], col.this.meta["end"] + 1, output)
            yield _issue(
                "MYSQL_SET_ORDER",
                "ORDER BY",
                col.sql(dialect="mysql"),
                "A global ORDER BY cannot reference a table from one UNION branch.",
                "Sort by a unique output name from the first SELECT.",
                edit,
            )


def apply_mysql_edits(sql, errors):
    edits = {e.context["mysql_edit"] for e in errors if e.context.get("mysql_edit")}
    limit = len(sql)
    for start, end, replacement in sorted(edits, reverse=True):
        if not 0 <= start < end <= limit:
            return None
        sql = sql[:start] + replacement + sql[end:]
        limit = start
    return sql if edits else None
