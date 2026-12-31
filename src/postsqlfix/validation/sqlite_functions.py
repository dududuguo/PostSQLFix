"""Classify a call using the overloads available on the source connection."""

from sqlglot import exp

from postsqlfix.core.cqs import sqlite_name
from postsqlfix.diagnostics.dialect.loader import native_rules
from postsqlfix.diagnostics.error_model import ValidationError


def _calls(block):
    for node in block.walk(prune=lambda n: n is not block and isinstance(n, exp.Query)):
        if not isinstance(node, exp.Func) or isinstance(node.parent, exp.Table):
            continue
        if isinstance(node, exp.Anonymous):
            yield node, sqlite_name(node.name), len(node.expressions)
        elif "sqlite_argc" in node.meta and "name" in node.meta:
            yield node, sqlite_name(node.meta["name"]), node.meta["sqlite_argc"]


def _clause(node, block):
    while node.parent is not None and node.parent is not block:
        node = node.parent
    return node.arg_key


def _issue(code, node, name, message):
    return ValidationError(
        "beta",
        code,
        "FUNCTION",
        message,
        target=node.sql(dialect="sqlite"),
        context={"function": name, "diagnostic_only": True},
    )


def overloads(options, argc):
    matches = [v for v in options if v[1] == argc] or [v for v in options if v[1] == -1]
    return [v for v in matches if not v[2]] or matches


def grouping_roles(block, schema):
    """Prefer this connection's overloads. Keep the AST fallback for unknown calls."""
    signatures = schema.dialect_metadata.get("signatures", {})
    scalar_from = native_rules(schema, "sqlite").get("scalar_from_arity", {})
    for node, name, argc in _calls(block):
        matches = overloads(signatures.get(name, ()), argc)
        if matches:
            yield id(node), all(kind != "s" for kind, _, _ in matches)
        elif name in scalar_from:
            yield id(node), argc < scalar_from[name]


def check_functions(tree, schema, unused=()):
    signatures = getattr(schema, "dialect_metadata", {}).get("signatures", {})
    rules = native_rules(schema, "sqlite")
    if not signatures:
        return []
    errors = []
    for block in tree.find_all(exp.Select):
        if unused:
            cte = block.find_ancestor(exp.CTE)
            if cte and cte.parent.parent is tree and sqlite_name(cte.alias) in unused:
                continue
        aggregate = False
        for node, name, argc in _calls(block):
            options = signatures.get(name)
            if not options:
                if isinstance(node, exp.Anonymous):
                    errors.append(
                        _issue(
                            "SQLITE_UNKNOWN_FUNCTION",
                            node,
                            name,
                            f"No registered function named {name}",
                        )
                    )
                continue
            matches = overloads(options, argc)
            if not matches or (
                argc < rules.get("minimum_args", {}).get(name, 0) and all(v[2] for v in matches)
            ):
                errors.append(
                    _issue(
                        "SQLITE_FUNCTION_ARITY",
                        node,
                        name,
                        f"{name} has no overload with {argc} arguments",
                    )
                )
                continue
            kinds = {v[0] for v in matches}
            owner = node.parent
            filtered = isinstance(owner, exp.Filter) and owner.this is node
            if filtered:
                owner = owner.parent
            window = isinstance(owner, exp.Window) and (
                owner.this is node or owner.this is node.parent
            )
            needs_over = name in rules.get("requires_over", ()) and all(v[2] for v in matches)
            clause = _clause(node, block)
            # The same AST class can denote scalar, grouped and window calls.
            node.meta["call_phase"] = (
                "window" if window else ("scalar" if "s" in kinds else "grouped")
            )
            if filtered and ("s" in kinds or needs_over):
                errors.append(
                    _issue("SQLITE_FILTER_CALL", node, name, f"{name} does not accept FILTER")
                )
            if window:
                if (
                    "w" not in kinds
                    or isinstance(node.this, exp.Distinct)
                    or clause not in rules.get("window_clauses", (clause,))
                ):
                    errors.append(
                        _issue(
                            "SQLITE_WINDOW_CALL", node, name, f"Invalid window invocation of {name}"
                        )
                    )
                continue
            if needs_over:
                errors.append(_issue("SQLITE_WINDOW_REQUIRED", node, name, f"{name} requires OVER"))
                continue
            if "s" not in kinds:
                if clause == "expressions":
                    aggregate = True
                if clause in rules.get("forbidden_aggregate_clauses", ()):
                    # An aggregate over outer columns may belong to the enclosing block.
                    if not block.find_ancestor(exp.Select) or not node.find(exp.Column):
                        errors.append(
                            _issue(
                                "INVALID_AGGREGATE_USAGE",
                                node,
                                name,
                                f"Aggregate {name} is not allowed in {clause}",
                            )
                        )
        for window in block.walk(prune=lambda n: n is not block and isinstance(n, exp.Query)):
            if not isinstance(window, exp.Window) or window.arg_key == "windows":
                continue
            parent = window.parent
            while parent is not None and parent is not block:
                if isinstance(parent, exp.Window) or parent.meta.get("call_phase") == "grouped":
                    errors.append(
                        _issue(
                            "SQLITE_WINDOW_CALL",
                            window,
                            "OVER",
                            "A window result cannot feed another window or aggregate in the same query block",
                        )
                    )
                    break
                parent = parent.parent
        if block.args.get("having") and not block.args.get("group") and not aggregate:
            errors.append(
                _issue(
                    "SQLITE_HAVING",
                    block.args["having"],
                    "HAVING",
                    "HAVING needs a grouped or aggregate query",
                )
            )
    return errors
