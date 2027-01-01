from dataclasses import replace
from typing import List, Optional

from postsqlfix.core.alias_normalizer import AliasNormalizer
from postsqlfix.core.cqs import CQS, FormalSchema
from postsqlfix.core.sql_parser import DEPTH_LIMIT, SQLParser, sqlglot_dialect
from postsqlfix.diagnostics.dialect.loader import load_dialect_config
from postsqlfix.diagnostics.dialect.mysql import MySQLChecker
from postsqlfix.diagnostics.dialect.postgresql import PostgreSQLChecker
from postsqlfix.diagnostics.dialect.sqlite import SQLiteChecker
from postsqlfix.diagnostics.error_model import ErrorLevel, ValidationError, ValidationResult
from postsqlfix.validation.layers.alpha import SyntaxValidator
from postsqlfix.validation.layers.beta import StructureValidator
from postsqlfix.validation.layers.gamma import SchemaValidator


class HierarchicalValidator:
    """层次化验证器 - 协调四层验证流程"""

    def __init__(
        self,
        schema: FormalSchema,
        dialect: Optional[str] = None,
        *,
        dialect_config=None,
        execution_only=False,
    ):
        # Repair needs every edit site, including those in dormant definitions.
        self.execution_only = execution_only
        self.dialect = sqlglot_dialect(dialect)
        if self.dialect == "sqlite" and isinstance(schema, FormalSchema):
            dialect_config = dialect_config or schema.dialect_config
            if dialect_config is not None and dialect_config is not schema.dialect_config:
                schema = replace(schema, dialect_config=dialect_config)
        # The repair ledger and edit grants refer to the caller's snapshot.
        # Only diagnostic checks may use the extra MySQL grouping facts.
        self.schema = schema
        if self.dialect == "mysql" and isinstance(schema, FormalSchema):
            from postsqlfix.analysis.mysql_catalog import validation_schema

            schema = validation_schema(schema)
        self.syntax_validator = SyntaxValidator(self.dialect, schema=schema)
        self.structure_validator = StructureValidator()
        from postsqlfix.diagnostics.type_checker import TypeMismatchChecker

        self.type_checker = TypeMismatchChecker(schema, self.dialect or "postgres")
        self.dialect_config = dialect_config
        if dialect_config and dialect_config.sqlglot_dialect != self.dialect:
            raise ValueError("Dialect configuration does not match the SQL parser")
        if dialect and not dialect_config:
            try:
                self.dialect_config = load_dialect_config(dialect)
            except (FileNotFoundError, ValueError):
                self.dialect_config = None
        self.schema_validator = SchemaValidator(
            self.dialect, schema, config=self.dialect_config, execution_only=execution_only
        )
        self.dialect_checker = None
        if dialect:
            if dialect.lower() == "sqlite":
                self.dialect_checker = SQLiteChecker(
                    config=self.dialect_config,
                    signatures=getattr(schema, "dialect_metadata", {}).get("signatures", {}),
                )
            elif dialect.lower() == "mysql":
                self.dialect_checker = MySQLChecker(config=self.dialect_config)
            elif dialect.lower() in ["postgresql", "postgres"]:
                self.dialect_checker = PostgreSQLChecker(config=self.dialect_config)
            else:
                self.dialect_checker = None

    def validate_sql(self, sql: str) -> ValidationResult:
        """执行完整的层次化验证

        验证顺序: α → 解析 → 规范化 → β → γ → 方言验证
        """
        result = ValidationResult()
        if (
            self.dialect_config
            and self.dialect not in ("mysql", "postgres")
            and not (self.dialect == "sqlite" and self.schema.sqlite_dqs)
        ):
            sql = self.dialect_config.normalize_identifier_quotes(sql)
            sql = self._escape_reserved_keywords(sql)
        try:
            syntax_errors = self.syntax_validator.validate(sql)
        except RecursionError:
            return self.depth_limit()
        if syntax_errors:
            for error in syntax_errors:
                result.add_error(error)
            return result  # 语法错误则终止
        parser = SQLParser(self.dialect, schema=self.schema)
        cqs, parse_error = parser.parse(sql)
        if parse_error == DEPTH_LIMIT:
            return self.depth_limit()
        if parse_error:
            result.add_error(
                ValidationError(
                    layer="alpha",
                    error_type="PARSE_ERROR",
                    component="PARSER",
                    message=f"SQL parsing failed: {parse_error}",
                )
            )
            return result

        if cqs is None:
            result.add_error(
                ValidationError(
                    layer="alpha",
                    error_type="PARSE_ERROR",
                    component="PARSER",
                    message="Failed to parse SQL into CQS",
                )
            )
            return result
        return self.validate_parsed(cqs, sql)

    @staticmethod
    def depth_limit():
        return ValidationResult(
            errors=[
                ValidationError(
                    layer="alpha",
                    error_type="ANALYSIS_DEPTH_LIMIT",
                    component="ANALYZER",
                    message=DEPTH_LIMIT,
                )
            ]
        )

    def validate_parsed(self, cqs: CQS, sql: str) -> ValidationResult:
        try:
            return self._check_parsed(cqs, sql)
        except RecursionError:
            return self.depth_limit()

    def _check_parsed(self, cqs: CQS, sql: str) -> ValidationResult:
        """Use the same schema and dialect checks for input and candidate queries."""
        result = self.validate_cqs(cqs, sql)
        if self.dialect_checker:
            dialect_results = self.dialect_checker.check(sql, include_structure=False)

            for diagnostic_result in dialect_results:
                message_with_location = diagnostic_result.message
                if diagnostic_result.location:
                    message_with_location += f" ({diagnostic_result.location})"

                validation_error = ValidationError(
                    layer="dialect",
                    error_type=diagnostic_result.issue_type,
                    component="DIALECT",
                    message=message_with_location,
                    suggestion=diagnostic_result.suggestion,
                    level=ErrorLevel(diagnostic_result.severity.value),
                )
                result.add_error(validation_error)

        return result

    def validate_cqs(self, cqs: CQS, sql_string: Optional[str] = None) -> ValidationResult:
        """直接验证CQS对象( 跳过解析 )"""
        result = ValidationResult()
        cqs = AliasNormalizer.normalize(cqs)
        structure_validator = StructureValidator(
            self.schema, sql_string, self.dialect, execution_only=self.execution_only
        )
        structure_errors = structure_validator.validate(cqs)
        for error in structure_errors:
            result.add_error(error)
        if (
            self.dialect_checker
            and sql_string
            and (self.dialect_config.structural_rules or self.dialect_config.function_rewrites)
        ):
            options = {"schema": self.schema_validator.schema} if self.dialect == "mysql" else {}
            tree = structure_validator._ast()
            if self.dialect == "postgres":
                from postsqlfix.validation.postgres import operand_errors

                for error in operand_errors(
                    tree, self.schema, self.dialect_config.structural_rules
                ):
                    result.add_error(error)
            for error in self.dialect_checker.structural_issues(tree, sql_string, **options):
                result.add_error(error)
            if self.dialect == "mysql":
                from postsqlfix.validation.mysql_functions import hints

                result.warnings.extend(hints(sql_string, self.dialect_config, tree))

        schema_errors = self.schema_validator.validate(cqs, sql_string)
        for error in schema_errors:
            result.add_error(error)

        # Only reconstructed CTEs need shadow deduplication. Whole-tree binding
        # already visits each site once, even when two scopes use identical text.
        if self.dialect not in ("mysql", "sqlite", "postgres"):
            result.errors = self._deduplicate_cte_shadow_errors(result.errors)

        return result

    @staticmethod
    def _deduplicate_cte_shadow_errors(errors: List[ValidationError]) -> List[ValidationError]:
        """
        Drop top-level duplicates when the same fault is already attributed to a CTE.

        Example:
        - "Column 'atom_id' found in table 'connected' which requires a JOIN."
        - "In CTE 'common_bonds': Column 'atom_id' found in table 'connected' which requires a JOIN."

        Keeping the CTE-scoped version is more actionable and avoids re-triggering
        repair on a stale top-level shadow copy of the same error.
        """
        import re

        def normalize(msg: str) -> str:
            return re.sub(r"^In CTE '[^']+':\s*", "", msg or "")

        cte_scoped_signatures = {
            (e.error_type, e.component, normalize(e.message))
            for e in errors
            if e.message and e.message.startswith("In CTE '")
        }

        filtered = []
        for error in errors:
            signature = (error.error_type, error.component, normalize(error.message))
            if (
                signature in cte_scoped_signatures
                and error.message
                and not error.message.startswith("In CTE '")
            ):
                continue
            filtered.append(error)

        return filtered

    def _escape_reserved_keywords(self, sql: str) -> str:
        """
        Escape reserved keywords used as identifiers (table names, column names)

        Args:
            sql: Original SQL string

        Returns:
            SQL with reserved keywords properly quoted
        """
        if not self.dialect_config:
            return sql

        try:
            import re

            import sqlglot
            from sqlglot import exp

            sql_keywords = {
                "SELECT",
                "FROM",
                "WHERE",
                "GROUP",
                "ORDER",
                "LIMIT",
                "HAVING",
                "UNION",
                "JOIN",
                "INNER",
                "LEFT",
                "RIGHT",
                "CROSS",
                "FULL",
                "OUTER",
                "NATURAL",
                "ON",
                "AND",
                "OR",
                "NOT",
                "IN",
                "AS",
                "SET",
                "INTO",
                "VALUES",
                "INSERT",
                "UPDATE",
                "DELETE",
                "CREATE",
                "DROP",
                "ALTER",
                "TABLE",
                "INDEX",
                "VIEW",
                "BETWEEN",
                "LIKE",
                "IS",
                "NULL",
                "EXISTS",
                "CASE",
                "WHEN",
                "THEN",
                "ELSE",
                "END",
                "ASC",
                "DESC",
                "DISTINCT",
                "ALL",
                "ANY",
                "WITH",
                "RECURSIVE",
            }

            def _fix_multiword_alias(m):
                word2 = m.group(2)
                if m.start() not in alias_offsets or word2.upper() in sql_keywords:
                    return m.group(0)  # Don't modify — second word is a keyword
                return f'AS "{m.group(1)} {m.group(2)}" '

            try:
                ast = sqlglot.parse_one(sql, read=self.dialect_config.sqlglot_dialect)
            except sqlglot.errors.ParseError:
                # Recover a two-word alias only at an actual AS token.
                alias_offsets = {
                    t.start
                    for t in sqlglot.tokenize(sql, read=self.dialect_config.sqlglot_dialect)
                    if t.token_type == sqlglot.tokens.TokenType.ALIAS
                }
                amended = re.sub(
                    r"\bAS\s+([A-Za-z_]\w*)\s+([A-Za-z_]\w*)\s+(?=FROM|WHERE|GROUP|ORDER|LIMIT|HAVING|UNION|JOIN|INNER|LEFT|RIGHT|CROSS|FULL|OUTER|NATURAL|ON|,|\)|$)",
                    _fix_multiword_alias,
                    sql,
                    flags=re.IGNORECASE,
                )
                if amended == sql:
                    return sql
                ast = sqlglot.parse_one(amended, read=self.dialect_config.sqlglot_dialect)
                sql = amended

            reserved_keywords = self.dialect_config.reserved_keywords
            changed = False
            for node in ast.walk():
                if isinstance(node, exp.Identifier):
                    if not node.quoted:
                        needs_quote = (
                            node.this.upper() in reserved_keywords
                            or " " in node.this  # Contains space
                            or "-" in node.this  # Contains hyphen (also needs quoting)
                        )

                        if needs_quote:
                            node.set("quoted", True)
                            changed = True
            return ast.sql(dialect=self.dialect_config.sqlglot_dialect) if changed else sql

        except Exception:
            return sql
