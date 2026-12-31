"""Logical diagnostic identity shared by the acceptance gate and the trace."""

import re
from typing import Optional

from postsqlfix.diagnostics.error_model import ValidationError


class ViolationIdentity:
    @staticmethod
    def _normalize_signature_text(value: Optional[str]) -> Optional[str]:
        if not value:
            return None
        return re.sub(r"\s+", " ", str(value).strip().lower())

    @classmethod
    def _extract_dialect_issue_identity(cls, error: ValidationError) -> Optional[str]:
        """
        Build a stable identity for dialect/function issues.

        YAML dialect rules are intentionally fine-grained by function_name/rule_id.
        By the time they reach ValidationError, only message/suggestion typically
        remain, and target is often None. We reconstruct a stable identity from the
        rendered templates so MONTH()/YEAR() do not collapse into the same bucket.
        """
        texts = [
            getattr(error, "target", None),
            getattr(error, "message", None),
            getattr(error, "suggestion", None),
            getattr(error, "fix_action", None),
        ]

        function_name = None
        expression = None

        for text in texts:
            if not text:
                continue

            if function_name is None:
                function_patterns = (
                    r"\b([A-Z_][A-Z0-9_]*)\(\)\s+function\s+is\s+not\s+supported",
                    r"\bReplace\s+([A-Z_][A-Z0-9_]*)\s*\(",
                    r"\b([A-Z_][A-Z0-9_]*)\s*\(\{arg\}\)",
                )
                for pattern in function_patterns:
                    match = re.search(pattern, text, re.IGNORECASE)
                    if match:
                        function_name = match.group(1).upper()
                        break

            if expression is None:
                expr_match = re.search(r":\s*'([^']+)'", text)
                if expr_match:
                    expression = expr_match.group(1)

        if function_name or expression:
            signature_parts = []
            if function_name:
                signature_parts.append(function_name)
            if expression:
                signature_parts.append(cls._normalize_signature_text(expression))
            return "::".join(signature_parts)

        fallback = cls._normalize_signature_text(
            getattr(error, "message", None)
        ) or cls._normalize_signature_text(getattr(error, "suggestion", None))
        return fallback

    @classmethod
    def _build_error_signature(cls, error: ValidationError) -> tuple:
        """
        Build a stable verification signature.

        Keep existing behavior for most errors, but normalize dialect/function
        issues so cross-layer representations (FUNCTION_INCOMPATIBLE vs
        DIALECT_ISSUE) compare correctly and target=None does not collapse
        distinct functions.
        """
        error_type = getattr(error, "error_type", None)
        component = getattr(error, "component", None)
        target = getattr(error, "target", None)

        context = error.context or {}
        if "recursive_slot" in context:
            return ("RECURSIVE_SLOT", context["recursive_slot"])
        if "binding_key" in context:
            return ("BINDING", context["binding_key"])
        if error_type == "GROUP_BY_INCONSISTENCY":
            return (
                error_type,
                component,
                context.get("table"),
                context.get("column", target),
                context.get("scope_path"),
            )
        if error_type in {"DIALECT_ISSUE", "FUNCTION_INCOMPATIBLE"}:
            identity = cls._extract_dialect_issue_identity(error)
            return ("DIALECT_FUNCTION", "DialectChecker", identity)

        message = getattr(error, "message", "") or ""
        scopes = tuple(re.findall(r"(?:^|: )In CTE '([^']+)':", message))
        scope = context.get("scope_path", scopes or context.get("scope_index"))
        return (error_type, component, target or cls._normalize_signature_text(message), scope)


violation_key = ViolationIdentity._build_error_signature


def block_label(key):
    """Describe a nested binding in SQL order, using one-based list positions."""
    if key[0] != "BINDING":
        return ""
    path = key[1][0]
    if not path:
        return ""
    parts = [name if index is None else f"{name}[{index + 1}]" for name, index in path]
    return "Query block " + ".".join(parts) + " — "
