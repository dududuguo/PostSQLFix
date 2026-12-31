"""Preserve SQLite call signatures before SQLGlot rewrites function aliases."""

from sqlglot import exp
from sqlglot.dialects.sqlite import SQLite
from sqlglot.tokens import TokenType

from .loader import native_rules


class _SignatureParser(SQLite.Parser):
    def _parse_id_var(self, any_token=True, tokens=None):
        # A frame without ORDER BY starts where the optional base name would be.
        if (
            tokens is self.WINDOW_ALIAS_TOKENS
            and self._curr
            and self._next
            and self._curr.token_type != TokenType.IDENTIFIER
            and self._curr.text.upper() in self.dialect.frame_units
            and self._next.token_type != TokenType.R_PAREN
        ):
            return None
        return super()._parse_id_var(any_token, tokens)

    def _parse_partition_and_order(self):
        result = super()._parse_partition_and_order()
        # GROUPS shares the frame grammar. Keep its spelling on the AST.
        if (
            self._curr
            and self._curr.token_type == TokenType.VAR
            and self._curr.text.upper() in self.dialect.frame_units
        ):
            self._curr.token_type = TokenType.ROWS
        return result

    def _parse_window(self, this, alias=False):
        node = super()._parse_window(this, alias)
        if isinstance(node, exp.Window) and node is not this and self._prev:
            node.meta["window_copy"] = self._prev.token_type == TokenType.R_PAREN
        return node

    def _parse_function_call(self, *args, **kwargs):
        previous = getattr(self, "_call_name", "")
        self._call_name = self._curr.text if self._curr else ""
        try:
            return super()._parse_function_call(*args, **kwargs)
        finally:
            self._call_name = previous

    def validate_expression(self, expression, args=None):
        if args is not None and isinstance(expression, exp.Func):
            # Some native overloads have fewer arguments than the generic AST.
            if expression.error_messages(args):
                name = getattr(self, "_call_name", "")
                signatures = self.dialect.signatures.get(name.lower(), ())
                minimum = self.dialect.minimum_args.get(name.lower(), 0)
                if any(
                    n in (len(args), -1) and kind == "s" and (not builtin or len(args) >= minimum)
                    for kind, n, builtin in signatures
                ):
                    expression = exp.Anonymous(this=name, expressions=args)
            expression.meta["sqlite_argc"] = len(args)
        return super().validate_expression(expression, args)


def sqlite_reader(schema):
    instance = SQLite()
    instance.frame_units = native_rules(schema, "sqlite").get("frame_units", ())
    instance.minimum_args = native_rules(schema, "sqlite").get("minimum_args", {})
    instance.PRESERVE_ORIGINAL_NAMES = True
    instance.parser_class = _SignatureParser
    instance.signatures = getattr(schema, "dialect_metadata", {}).get("signatures", {})
    return instance
