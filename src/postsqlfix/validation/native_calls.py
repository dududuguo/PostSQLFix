"""Validate source calls without granting edit rights to normalized AST nodes."""

from sqlglot import exp

from postsqlfix.diagnostics.dialect.loader import load_dialect_config
from postsqlfix.diagnostics.error_model import ValidationError


def _error(code, target, message):
    return ValidationError(
        "beta", code, "SELECT", message, target=target, context={"diagnostic_only": True}
    )


def _prefix_conflict(block):
    distinct = block.args.get("distinct")
    keys = distinct and distinct.args.get("on")
    order = block.args.get("order")
    if not keys or not order:
        return False
    terms = [x.this for x in order.expressions]
    # Positional references, aliases and expressions require target-list resolution.
    if not all(isinstance(x, exp.Column) and not x.table for x in [*keys.expressions, *terms]):
        return False
    remaining = {x.name for x in keys.expressions}
    if remaining.intersection(x.alias for x in block.expressions):
        return False
    seen = set()
    for term in terms:
        if not remaining:
            break
        if term.name in seen:
            continue
        if term.name not in remaining:
            return True
        remaining.remove(term.name)
        seen.add(term.name)
    return False


def native_issues(tree, schema, dialect):
    native_rules_config = getattr(schema, "dialect_config", None)
    if getattr(native_rules_config, "sqlglot_dialect", None) != dialect:
        native_rules_config = load_dialect_config(dialect)
    rules = native_rules_config.native_rules
    installed = {s.lower() for s in (getattr(schema, "functions", None) or ())}
    metadata = getattr(schema, "dialect_metadata", {})
    installed.update(metadata.get("overloads", ()))
    issues = []
    if rules.get("families"):
        from .postgres import family_errors

        issues.extend(family_errors(tree, schema, rules, installed))
    version = metadata.get("server_version")
    if isinstance(version, (tuple, list)) and len(version) >= 3 and all(
        isinstance(n, int) for n in version[:3]
    ):
        for op in tree.find_all(exp.SetOperation):
            minimum = rules.get("set_min_version", {}).get(op.key)
            if minimum and tuple(version[:3]) < tuple(minimum):
                issues.append(
                    _error(
                        "SET_OPERATOR_UNSUPPORTED",
                        op.key,
                        f"{op.key.upper()} requires {dialect} {'.'.join(map(str, minimum))} or later.",
                    )
                )
    for block in tree.find_all(exp.Select):
        if rules.get("distinct_order_prefix") and _prefix_conflict(block):
            issues.append(
                _error(
                    "DISTINCT_ORDER_MISMATCH",
                    "ORDER BY",
                    "The initial ORDER BY expressions must match DISTINCT ON.",
                )
            )
        for node in block.walk(prune=lambda n: n is not block and isinstance(n, exp.Query)):
            if not isinstance(node, exp.Func) or isinstance(node.parent, (exp.Table, exp.Dot)):
                continue
            name = node.meta.get(
                "name", node.name if isinstance(node, exp.Anonymous) else ""
            ).lower()
            if not name or name in installed:
                continue
            if name in metadata.get("absent_functions", ()) and name in rules.get(
                "require_catalog", ()
            ):
                issues.append(
                    _error("FUNCTION_INCOMPATIBLE", name, f"No visible function named {name}.")
                )
                continue
            argc = node.meta.get(
                "source_argc", len(node.expressions) if isinstance(node, exp.Anonymous) else None
            )
            limits = rules.get("arities", {}).get(name)
            fixed = native_rules_config.native_call_arity.get(name.upper())
            if fixed is not None:
                limits = (fixed, fixed)
            minimum = rules.get("minimum_args", {}).get(name, 0)
            if argc is not None and (
                argc < minimum or (limits and not limits[0] <= argc <= limits[1])
            ):
                issues.append(
                    _error(
                        "NATIVE_FUNCTION_ARITY", name, f"{name} does not accept {argc} arguments."
                    )
                )
                continue
            site = node
            while site.parent is not block and site.parent is not None:
                site = site.parent
            call = (
                node.parent
                if isinstance(node.parent, exp.Filter) and node.parent.this is node
                else node
            )
            window = isinstance(call.parent, exp.Window) and call.parent.this is call
            if isinstance(node, exp.AggFunc) and "window_clauses" in rules:
                node.meta["call_phase"] = "window" if window else "grouped"
            if window:
                if "window_clauses" in rules and (
                    site.arg_key not in rules["window_clauses"]
                    or isinstance(node.this, exp.Distinct)
                    or name in rules["no_window"]
                ):
                    issues.append(
                        _error(
                            "INVALID_WINDOW_CALL",
                            name,
                            f"Invalid use of {name} OVER in {site.arg_key}.",
                        )
                    )
                continue
            if name in rules.get("requires_over", ()) or (
                name in rules.get("ordered_rank", ())
                and not isinstance(node.parent, exp.WithinGroup)
            ):
                issues.append(_error("WINDOW_REQUIRED", name, f"{name} requires OVER."))
            elif (
                isinstance(node, exp.AggFunc)
                and site.arg_key in rules.get("forbidden_aggregate_clauses", ())
                and not block.find_ancestor(exp.Select)
            ):
                issues.append(
                    _error(
                        "INVALID_AGGREGATE_USAGE", name, f"{name} is not allowed in {site.arg_key}."
                    )
                )
    return issues
