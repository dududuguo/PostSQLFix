import re
from dataclasses import replace
from typing import Dict, List, Optional, Set, Tuple

import sqlglot
import sqlglot.errors
import sqlglot.expressions as exp

from postsqlfix.analysis.fk_path_finder import ForeignKeyPathFinder
from postsqlfix.analysis.mysql_lookup import SITE_WIDTH, LookupPlan, independent_spellings, plans_for
from postsqlfix.analysis.similarity import SimilarityMatcher
from postsqlfix.core.cqs import CQS, FormalSchema, sqlite_name
from postsqlfix.core.mysql_reference import column_key
from postsqlfix.core.sql_parser import fold_postgres_names
from postsqlfix.diagnostics.dialect.loader import reader
from postsqlfix.diagnostics.error_model import ErrorLevel, ValidationError
from postsqlfix.validation import sqlite_sources
from postsqlfix.validation.bindings import (
    binding_key,
    block_path,
    common_join_sources,
    exported_names,
    expression_path,
    invalid_join_reference,
    output_alias_visible,
    preceding_alias,
    scope_sources,
    unused_cte_scopes,
    visible_entries,
)
from postsqlfix.validation.mysql_exports import declared_fields


class SchemaValidator:
    """Layer γ: 上下文敏感验证 - 对应原_validate_column, _validate_join等"""

    def __init__(self, dialect, schema: FormalSchema, *, config=None, execution_only=False):
        self.execution_only = execution_only
        self.schema = (
            replace(schema, sqlite_names=True)
            if dialect == "sqlite" and isinstance(schema, FormalSchema)
            else schema
        )
        self.structural_rules = {}
        self.native_rules = {}
        self.alias_sites = None
        self.sql_mode = None
        self.dialect = dialect
        self.identifier_quote = '"'  # Default to double quotes
        if dialect:
            try:
                from postsqlfix.diagnostics.dialect.loader import load_dialect_config

                dialect_config = config or load_dialect_config(dialect)
                self.identifier_quote = dialect_config.identifier_quote
                self.structural_rules = dialect_config.structural_rules
                self.native_rules = dialect_config.native_rules
                self.alias_sites = self.native_rules.get("alias_sites")
                self.sql_mode = dialect_config.sql_mode
            except Exception:
                pass  # Use default if loading fails

    def _has_column_dialect_aware(self, table: str, column: str) -> bool:
        if self.dialect == "sqlite" and sqlite_name(column) in sqlite_sources.rules(
            self.schema
        ).get("rowid_names", ()):
            if self.schema.table_key(table) in self.schema.dialect_metadata.get("rowid_tables", ()):
                return True
        if self.dialect == "mysql":
            return any(
                c.casefold() == column.casefold()
                for c in self.schema.columns.get(self.schema.table_key(table), ())
            )
        return self.schema.has_column(table, column)

    def _ordered_names(self, names):
        """Stabilize MySQL ties without changing scores or schema ordinals."""
        if self.dialect == "mysql":
            return sorted(names, key=lambda n: (n.casefold(), n))
        return list(names)

    def _path_order(self, sql):
        return (len(sql), sql.casefold(), sql) if self.dialect == "mysql" else len(sql)

    def _local_candidate(self, name, tables):
        best, score = None, 0.7
        for table in self._ordered_names(tables):
            columns = self._ordered_names(self.schema.columns.get(table, ()))
            match = SimilarityMatcher.find_best_match(name, columns, threshold=0.7)
            if match and match[1] > score:
                score = match[1]
                best = (table, match[0], score)
        return best

    def _column_sources(self, scope, sources, name, column=None):
        """Search the nearest visible block first. A local match shadows outer matches."""
        for block, entries in visible_entries(
            scope,
            column,
            sources,
            self.schema.lower_case_table_names,
            mysql=self.dialect == "mysql",
        ):
            matches = []
            implicit = []
            for alias, source in entries.items():
                if isinstance(source, exp.Table):
                    if self.dialect == "sqlite":
                        key = sqlite_name(name)
                        if self.schema.has_column(
                            source.name, name
                        ) or key in sqlite_sources.builtin_columns(source, self.schema):
                            matches.append(alias)
                        elif key in sqlite_sources.rules(self.schema).get(
                            "rowid_names", ()
                        ) and sqlite_sources.implicit_rowid(source, self.schema):
                            implicit.append(alias)
                    elif (
                        self.dialect == "mysql" and (fields := declared_fields(source)) is not None
                    ):
                        if name.casefold() in map(str.casefold, fields):
                            matches.append(alias)
                    elif self._has_column_dialect_aware(source.name, name):
                        matches.append(alias)
                elif any(
                    c.casefold() == name.casefold()
                    for c in exported_names(source, self.schema, sources)
                ):
                    matches.append(alias)
            if not matches and implicit:
                return implicit
            if matches:
                if (
                    len(matches) > 1
                    and block in sources.merged
                    and sources.merged[block][
                        name if self.dialect == "postgres" else name.casefold()
                    ]
                    == 1
                ):
                    return matches[:1]
                return matches
            if self.dialect == "mysql" and column is not None and block is not scope:
                exposed = preceding_alias(block, column)
                if exposed is not None:
                    return [name] if exposed else []
            if self.dialect == "sqlite" and column is not None and block is not scope:
                from postsqlfix.validation.sqlite_blocks import alias_visible

                if self._is_column_alias_in_scope(block, name) and alias_visible(
                    block, column, sqlite_sources.rules(self.schema)
                ):
                    return [name]
        return []

    def validate(self, cqs: CQS, sql_string: Optional[str] = None) -> List[ValidationError]:
        """
        Executes Schema-aware validation. Now handles UNION queries as a special case.
        """
        errors = []
        if not sql_string:
            return errors

        try:
            if self.dialect == "mysql":
                from postsqlfix.validation.mysql_exports import parse_interfaces

                ast = parse_interfaces(sql_string)
            else:
                ast = sqlglot.parse_one(sql_string, read=reader(self.dialect, self.schema))
                if self.dialect == "postgres":
                    fold_postgres_names(ast)
                elif self.dialect == "sqlite":
                    sqlite_sources.prepare(ast, self.schema)
        except sqlglot.errors.ParseError as e:
            return [
                ValidationError(
                    layer="gamma",
                    error_type="SQL_PARSE_ERROR",
                    component="SQL",
                    message=f"SQL syntax could not be parsed. Error: {e}",
                    suggestion="Please check the basic SQL syntax near the error location.",
                )
            ]
        sources_by_scope, scope_error = scope_sources(ast, self.schema.lower_case_table_names)
        if scope_error:
            return [scope_error]
        if self.dialect == "mysql":
            from postsqlfix.validation.mysql_cte import (
                bind_single_member_ctes,
                recursive_issues,
                slot_issues,
            )
            from postsqlfix.validation.mysql_exports import inspect_exports

            if self.structural_rules.get("check_recursive_union"):
                bind_single_member_ctes(sources_by_scope, self.schema.lower_case_table_names)
            interfaces = inspect_exports(
                sources_by_scope,
                self.schema,
                duplicates=self.structural_rules.get("check_duplicate_exports", True),
                trim_headers=self.structural_rules.get("trim_cte_column_list", False),
            )
            if self.structural_rules.get("check_recursive_union"):
                interfaces.extend(
                    recursive_issues(sources_by_scope, self.schema.lower_case_table_names)
                )
            from postsqlfix.validation.mysql_grouping import group_issues

            if self.sql_mode is None or "ONLY_FULL_GROUP_BY" in self.sql_mode:
                for block, entries in sources_by_scope.items():
                    interfaces.extend(group_issues(block, entries, self.schema))
            if ast.args.get("with") or ast.args.get("with_"):
                slots = slot_issues(
                    ast,
                    sql_string,
                    self.schema.lower_case_table_names,
                    self.structural_rules.get("repair_recursive_qualifier"),
                )
                if slots is not None:
                    return interfaces + slots
            unreachable = unused_cte_scopes(sources_by_scope)
            for block in sources_by_scope:
                if block not in unreachable or not block.is_cte:
                    continue
                name = block.expression.parent.alias
                interfaces.append(
                    ValidationError(
                        layer="beta",
                        error_type="CTE_UNUSED",
                        component="WITH",
                        target=name,
                        level=ErrorLevel.WARNING,
                        message=f"CTE {name!r} is not reachable from the result query.",
                        context={"scope_path": block_path(block)},
                    )
                )
            unused = (
                unreachable if self.structural_rules.get("unused_cte_diagnostics_only") else set()
            )
            tables, inactive = set(), set()
            for scope, entries in sources_by_scope.items():
                dest = inactive if scope in unused else tables
                query = scope.expression
                if (
                    isinstance(query, exp.Select)
                    and scope not in unused
                    and any(isinstance(item, exp.Star) for item in query.expressions)
                    and not query.find_ancestor(exp.Exists)
                    and all(
                        isinstance(source, exp.Table) and self._mysql_dual(source)
                        for source in entries.values()
                    )
                ):
                    interfaces.append(
                        ValidationError(
                            "gamma",
                            "MYSQL_NO_TABLES",
                            "SELECT",
                            "SELECT * requires a row source with columns.",
                            context={"diagnostic_only": True},
                        )
                    )
                for source in entries.values():
                    if (
                        isinstance(source, exp.Table)
                        and not self._mysql_dual(source)
                        and declared_fields(source) is None
                    ):
                        dest.add(source.name)
            table_errors = self._check_table_names(tables)
            inactive_errors = self._check_table_names(inactive - tables)
            for error in inactive_errors:
                error.level = ErrorLevel.WARNING
                error.context["unused_cte"] = True
            checks = interfaces + inactive_errors + table_errors
            checks += self._validate_columns(
                sources_by_scope, sql_string, known_only=bool(table_errors)
            )
            if unused:
                inactive_paths = {block_path(s) for s in unused}
                for issue in checks:
                    if issue.context.get("scope_path") in inactive_paths:
                        issue.level = ErrorLevel.WARNING
                        issue.context["unused_cte"] = True
            return checks
        if self.dialect == "sqlite":
            errors.extend(
                sqlite_sources.resolve_outputs(
                    sources_by_scope, self.schema, execution_only=self.execution_only
                )
            )
        if self.dialect == "postgres":
            from postsqlfix.validation.outputs import resolve_outputs
            from postsqlfix.validation.postgres import grouping_errors

            errors.extend(resolve_outputs(sources_by_scope, self.schema, self.dialect))
            errors.extend(grouping_errors(sources_by_scope, self.schema, self.native_rules))
        scoped_tables = self.dialect in ("sqlite", "postgres") and (
            isinstance(ast, exp.SetOperation) or ast.find(exp.CTE) is not None
        )
        if scoped_tables:
            # SQLGlot resolves CTEs to scopes even when their body is a set
            # operation. Only physical references need a schema lookup.
            physical = {
                node.name
                for entries in sources_by_scope.values()
                for node in entries.values()
                if isinstance(node, exp.Table) and isinstance(node.this, exp.Identifier)
            }
            missing = self._check_table_names(physical)
            if missing:
                return missing
        if isinstance(ast, exp.Union):
            return errors + self._validate_columns(sources_by_scope, sql_string)
        alias_map = cqs.get_alias_map()
        from_clause = ast.args.get("from") or ast.args.get("from_")
        sources = [join.this for join in ast.args.get("joins", ())]
        if from_clause:
            sources.extend([from_clause.this, *from_clause.expressions])
        derived = {
            s.alias for s in sources if isinstance(s, (exp.Subquery, exp.Lateral)) and s.alias
        }
        table_errors = [] if scoped_tables else self._validate_tables(cqs, derived)
        if table_errors:
            return table_errors
        errors.extend(self._validate_columns(sources_by_scope, sql_string))

        errors.extend(self._validate_order_by_columns(cqs, sql_string, alias_map))
        seen = {}
        unique_errors = []
        for e in errors:
            key = (e.error_type, getattr(e, "target", None), getattr(e, "component", None))
            if self.dialect == "sqlite":
                key += (e.context.get("scope_path", ()),)
            elif e.error_type == "GROUP_BY_INCONSISTENCY":
                from postsqlfix.temporal.identity import violation_key

                key = violation_key(e)
            if key not in seen:
                seen[key] = e
                unique_errors.append(e)
            elif sites := e.context.get("edit_sites"):
                # Keep the same number and identity of diagnostics. A repeated
                # name in a different block is never a grant for every use.
                seen[key].context.setdefault("edit_sites", []).extend(sites)
        errors = unique_errors

        return errors

    @staticmethod
    def _mysql_dual(table):
        """Only a bare FROM DUAL is MySQL's optional dummy source."""
        return (
            isinstance(table.this, exp.Identifier)
            and table.name.casefold() == "dual"
            and not table.this.quoted
            and not (table.db or table.catalog or table.alias)
            and isinstance(table.parent, exp.From)
            and isinstance(table.parent.parent, exp.Select)
            and not table.parent.parent.args.get("joins")
        )

    def _validate_tables(self, cqs: CQS, derived) -> List[ValidationError]:
        """验证表存在性 - CTE aware with enhanced context"""
        if self.dialect == "sqlite":
            local = {sqlite_name(n) for n in derived | set(cqs.ctes)}
            return self._check_table_names({t for t in cqs.tables if sqlite_name(t) not in local})
        return self._check_table_names(cqs.tables - derived - set(cqs.ctes))

    def _check_table_names(self, tables):
        if self.dialect == "sqlite":
            tables = {
                t for t in tables if not sqlite_sources.is_native(sqlite_name(t), self.schema)
            }
        errors = []
        catalog = None
        validation_context = [f"Validating {len(tables)} table(s)"]
        for table in sorted(tables):
            table_context = []
            table_context.append(f"Checking table: '{table}'")

            table_context.append("Checking in schema tables")
            if not self.schema.has_table(table):
                if catalog is None and self.dialect == "mysql":
                    catalog = tuple(sorted(self.schema.tables))
                available = self._ordered_names(self.schema.tables)
                best_match, score = SimilarityMatcher.find_best_match(table, available) or (None, 0)

                thought_chain = " → ".join(validation_context + table_context)

                suggestion_parts = [
                    f"Validation path: {thought_chain}",
                    f"Available tables in schema: {', '.join(available[:10])}",
                ]

                if best_match and score > 0.6:
                    suggestion_parts.append(
                        f"Did you mean '{best_match}'? (similarity: {score:.2f})"
                    )
                else:
                    suggestion_parts.append("Check spelling or verify table exists in database")

                errors.append(
                    ValidationError(
                        layer="gamma",
                        error_type="TABLE_NOT_FOUND",
                        component="FROM",
                        message=f"Table '{table}' does not exist in database schema. Context: {thought_chain}",
                        suggestion=" | ".join(suggestion_parts),
                        fix_action="REPLACE" if best_match and score > 0.7 else "MANUAL_FIX",
                        target=table,
                        context={
                            "catalog_tables": catalog,
                            "fold_aliases": bool(self.schema.lower_case_table_names),
                        }
                        if catalog is not None
                        else {},
                        replacement=best_match if best_match and score > 0.7 else None,
                        candidates=available[:20],  # 限制候选数量
                    )
                )
            else:
                table_context.append("Found in schema - OK")

        return errors

    def _create_table_not_in_scope_error(
        self, table_identifier: str, column_name: str, available_sources
    ) -> ValidationError:
        """Creates a detailed error for a table/alias not found in the current scope."""
        best_match, _ = SimilarityMatcher.find_best_match(table_identifier, available_sources) or (
            None,
            0,
        )
        suggestion = (
            f"Did you mean '{best_match}'?" if best_match else "Check the table name or alias."
        )

        return ValidationError(
            layer="gamma",
            error_type="TABLE_NOT_IN_FROM",
            component="COLUMN",
            message=f"In expression '{table_identifier}.{column_name}', the table or alias '{table_identifier}' is not defined in the FROM clause of the current query scope.",
            suggestion=f"The available tables/aliases in this scope are: {', '.join(available_sources)}. {suggestion}",
            fix_action="REPLACE",
            target=table_identifier,
            replacement=best_match,
            candidates=available_sources,
        )

    def _checked_columns(self, scope, sources, errors):
        columns = [*scope.columns, *scope.stars]
        if self.alias_sites is not None and isinstance(scope.expression, exp.Select):
            # Scope.columns can omit HAVING references matching SELECT labels.
            known = {id(c) for c in columns}
            having = scope.expression.args.get("having")
            if having:
                columns.extend(
                    c
                    for c in having.find_all(exp.Column)
                    if id(c) not in known and c.find_ancestor(exp.Select) is scope.expression
                )
        for column in columns:
            start = len(errors)
            yield column
            if self.dialect != "mysql" and len(errors) > start:
                path = expression_path(column)
                cte = scope.expression.find_ancestor(exp.CTE) if self.dialect == "sqlite" else None
                owner = block_path(scope) if cte else ()
                for error in errors[start:]:
                    if cte:
                        error.context["scope_path"] = owner
                        error.message = f"In CTE '{cte.alias}': {error.message}"
                    # The edit frame follows scope_path before resolving a site.
                    if path[: len(owner)] == owner:
                        error.context["edit_sites"] = [
                            (path[len(owner) :], tuple(part.name for part in column.parts))
                        ]
            if self.dialect == "mysql" and len(errors) > start:
                identity = binding_key(scope, column, sources, self.schema)
                for error in errors[start:]:
                    error.context["binding_key"] = identity
                    error.context["reference"] = column_key(column)
                    if (
                        column.table
                        and identity[1] != "unresolved"
                        and identity[0] != identity[1]
                        and error.error_type in {"COLUMN_NOT_FOUND", "COLUMN_NOT_FOUND_NEEDS_JOIN"}
                    ):
                        # Alternatives must be visible at this site and belong
                        # to the same outer block. A closer alias shadows them.
                        fold = self.schema.lower_case_table_names
                        qualifier = column.table.lower() if fold else column.table
                        hidden = set()
                        for _, entries in visible_entries(scope, column, sources, fold):
                            if qualifier not in entries:
                                hidden.update(entries)
                                continue
                            error.context["qualifier_owners"] = tuple(
                                name
                                for name, node in entries.items()
                                if name != qualifier
                                and name not in hidden
                                and isinstance(node, exp.Table)
                                and self._has_column_dialect_aware(node.name, column.name)
                            )
                            error.context["fold_aliases"] = bool(fold)
                            break

    def _exclude_join_peers(self, scope, errors):
        """Rebinding x.k to y.k in ON x.k=y.k would erase the relationship."""
        if not any(e.context.get("qualifier_owners") for e in errors):
            return
        peers = {}
        norm = str.lower if self.schema.lower_case_table_names else str
        for eq in scope.find_all(exp.EQ):
            if not isinstance(eq.find_ancestor(exp.Join, exp.Select), exp.Join):
                continue
            a, b = eq.left.unnest(), eq.right.unnest()
            if (
                isinstance(a, exp.Column)
                and isinstance(b, exp.Column)
                and a.table
                and b.table
                and a.name.casefold() == b.name.casefold()
            ):
                peers.setdefault(column_key(a), set()).add(norm(b.table))
                peers.setdefault(column_key(b), set()).add(norm(a.table))
        for error in errors:
            omit = peers.get(error.context.get("reference"))
            if omit and error.error_type == "COLUMN_NOT_FOUND":
                owners = tuple(
                    a for a in error.context.get("qualifier_owners", ()) if a not in omit
                )
                error.context["qualifier_owners"] = owners
                error.context["keep_role"] = not owners
                error.context["fold_aliases"] = bool(self.schema.lower_case_table_names)

    def _validate_columns(
        self, sources_by_scope, sql_string, *, known_only=False
    ) -> List[ValidationError]:
        errors = []
        for i, (scope, sources) in enumerate(sources_by_scope.items()):
            first_error = len(errors)
            shared = self.dialect == "mysql" and self.structural_rules.get("shared_binding_scope")
            fold = self.schema.lower_case_table_names if shared else False
            prefixes = common_join_sources(scope, fold) if shared else {}
            pinned = set()
            scope_context = []
            scope_context.append(f"Scope #{i + 1}: {type(scope.expression).__name__}")
            scope_context.append(f"Available sources: {list(sources)}")

            for column in self._checked_columns(scope, sources_by_scope, errors):
                if column.find_ancestor(exp.Select) is not scope.expression:
                    continue
                column_context = [f"Checking column: '{column}'"]
                table_identifier_in_query = column.table
                if known_only and not table_identifier_in_query:
                    continue  # A missing input could provide this unqualified name.
                if table_identifier_in_query:
                    qualifier = (
                        column.table.lower() if self.schema.lower_case_table_names else column.table
                    )
                    visible = visible_entries(
                        scope,
                        column,
                        sources_by_scope,
                        self.schema.lower_case_table_names,
                        mysql=self.dialect == "mysql",
                    )
                    available = []
                    source_node = None
                    for _, entries in visible:
                        if qualifier in entries:
                            provider = entries[qualifier]
                            if self.dialect == "sqlite" and not column.is_star:
                                # SQLite looks for a matching qualifier AND field
                                # together at each visible level of a correlated read.
                                if source_node is None:
                                    source_node = provider
                                if isinstance(provider, exp.Table):
                                    found = self._has_column_dialect_aware(
                                        provider.name, column.name
                                    ) or sqlite_name(column.name) in sqlite_sources.builtin_columns(
                                        provider, self.schema
                                    )
                                else:
                                    found = sqlite_name(column.name) in map(
                                        sqlite_name,
                                        exported_names(provider, self.schema, sources_by_scope),
                                    )
                                if not found:
                                    continue
                            source_node = provider
                            break
                        available.extend(entries)
                    if known_only:
                        # Record independent faults before the table edit. Do
                        # not give column-edit rights until that edit commits.
                        if (
                            isinstance(source_node, exp.Table)
                            and not column.is_star
                            and not source_node.db
                            and not source_node.catalog
                            and self.schema.has_table(source_node.name)
                            and not self._has_column_dialect_aware(source_node.name, column.name)
                        ):
                            errors.append(
                                ValidationError(
                                    layer="gamma",
                                    error_type="COLUMN_NOT_FOUND",
                                    component="COLUMN",
                                    target=column.sql(dialect="mysql"),
                                    context={"diagnostic_only": True},
                                    message=f"Column {column.name!r} does not exist in table {source_node.name!r}.",
                                    suggestion="Keep this reference unchanged until the missing tables are resolved.",
                                )
                            )
                        continue
                    if source_node is None:
                        errors.append(
                            self._create_table_not_in_scope_error(
                                table_identifier_in_query, column.name, available
                            )
                        )
                        continue
                    if self.dialect == "mysql" and invalid_join_reference(
                        column, scope, self.schema.lower_case_table_names
                    ):
                        errors.append(
                            ValidationError(
                                layer="gamma",
                                error_type="JOIN_SOURCE_NOT_VISIBLE",
                                component="JOIN",
                                target=f"{column.table}.{column.name}",
                                message=f"JOIN predicate references {column.table!r} before its introduction.",
                                suggestion="Introduce the source before using it in ON.",
                            )
                        )
                        continue
                    if column.is_star:
                        continue
                    column_context.append(f"Resolved to: {type(source_node).__name__}")

                    if isinstance(source_node, exp.Table):
                        real_table_name = self.schema.table_key(source_node.name)
                        column_name = column.this.name
                        if (
                            self.dialect == "mysql"
                            and (fields := declared_fields(source_node)) is not None
                        ):
                            if column_name.casefold() not in map(str.casefold, fields):
                                errors.append(
                                    ValidationError(
                                        "gamma",
                                        "COLUMN_NOT_FOUND",
                                        "COLUMN",
                                        f"{qualifier} does not export {column_name}.",
                                        target=column.sql(),
                                        context={"diagnostic_only": True},
                                    )
                                )
                            continue
                        if self.dialect == "sqlite" and (
                            sqlite_name(column_name)
                            in sqlite_sources.builtin_columns(source_node, self.schema)
                            or (
                                sqlite_name(column_name)
                                in sqlite_sources.rules(self.schema).get("rowid_names", ())
                                and sqlite_sources.implicit_rowid(source_node, self.schema)
                            )
                        ):
                            continue
                        column_context.append(f"Physical table: {real_table_name}")

                        if not self._has_column_dialect_aware(real_table_name, column_name):
                            available_cols = self._ordered_names(
                                self.schema.columns.get(real_table_name, ())
                            )
                            best_col, col_score = SimilarityMatcher.find_best_match(
                                column_name, available_cols
                            ) or (None, 0)

                            thought_chain = " → ".join(scope_context + column_context)
                            is_in_join_condition = (
                                isinstance(column.find_ancestor(exp.Join, exp.Select), exp.Join)
                                if shared
                                else column.find_ancestor(exp.Join) is not None
                            )
                            in_scope_match = None
                            exact_owners = ()
                            if (
                                self.dialect == "mysql"
                                and not is_in_join_condition
                                and qualifier in sources
                            ):
                                exact_owners = tuple(
                                    a
                                    for a, node in sources.items()
                                    if isinstance(node, exp.Table)
                                    and a != qualifier
                                    and self._has_column_dialect_aware(node.name, column_name)
                                )
                                # Screen before issuing any qualifier permission.
                                # A later table cannot serve an earlier ON site.
                                key = (qualifier, column_name.casefold())
                                if exact_owners and key in prefixes:
                                    exact_owners = tuple(
                                        a for a in exact_owners if a in prefixes[key]
                                    )
                                    if not exact_owners:
                                        pinned.add(
                                            binding_key(
                                                scope, column, sources_by_scope, self.schema
                                            )
                                        )
                                        is_in_join_condition = True
                                if exact_owners:
                                    alias = exact_owners[0]
                                    in_scope_match = (alias, sources[alias].name)
                            if (
                                not is_in_join_condition
                                and not in_scope_match
                                and (self.dialect != "mysql" or qualifier in sources)
                            ):
                                for src_name, src_node in sources.items():
                                    if isinstance(src_node, exp.Table):
                                        src_table = self.schema.table_key(src_node.name)
                                        if src_table.lower() != real_table_name.lower():
                                            if self._has_column_dialect_aware(
                                                src_table, column_name
                                            ):
                                                in_scope_match = (src_name, src_table)
                                                break
                                            src_cols = self._ordered_names(
                                                self.schema.columns.get(src_table, ())
                                            )
                                            fuzzy_result = SimilarityMatcher.find_best_match(
                                                column_name, src_cols, threshold=0.7
                                            )
                                            if fuzzy_result:
                                                fuzzy_col, fuzzy_score = fuzzy_result
                                                if fuzzy_score >= 0.7:
                                                    in_scope_match = (
                                                        src_name,
                                                        src_table,
                                                        fuzzy_col,
                                                    )
                                                    break

                            if in_scope_match:
                                if len(in_scope_match) == 2:
                                    match_alias, match_table = in_scope_match
                                    matched_col = column_name
                                else:
                                    match_alias, match_table, matched_col = in_scope_match

                                quoted_col = (
                                    f"{self.identifier_quote}{matched_col}{self.identifier_quote}"
                                )
                                replacement_ref = f"{match_alias}.{quoted_col}"

                                suggestion_parts = [
                                    f"Validation path: {thought_chain}",
                                    f"Column '{column_name}' not in '{real_table_name}', but found in already-joined table '{match_table}'.",
                                    f"Fix: Change '{table_identifier_in_query}.{column_name}' → '{replacement_ref}'",
                                ]

                                errors.append(
                                    ValidationError(
                                        layer="gamma",
                                        error_type="COLUMN_NOT_FOUND",
                                        component="COLUMN",
                                        message=f"Column '{column_name}' does not exist in table '{real_table_name}', "
                                        f"but exists in already-joined table '{match_table}'.",
                                        suggestion=" | ".join(suggestion_parts),
                                        fix_action="REPLACE",
                                        target=f"{table_identifier_in_query}.{column_name}",
                                        replacement=replacement_ref,
                                        context={"qualifier_owners": exact_owners}
                                        if exact_owners
                                        else {},
                                    )
                                )
                                continue
                            current_tables_in_scope = {
                                self.schema.table_key(node.name)
                                for node in sources.values()
                                if isinstance(node, exp.Table)
                            }
                            cross_table_result = self._find_column_in_other_tables(
                                column_name,
                                current_tables_in_scope,
                                preferred_source_table=real_table_name,
                                sql_string=sql_string,
                            )
                            if cross_table_result and (
                                cross_table_result["is_exact"]
                                or cross_table_result["similarity"] >= 0.7
                            ):
                                target_table = cross_table_result["table"]
                                target_column = cross_table_result["column"]
                                all_matching_tables = cross_table_result.get(
                                    "all_tables", [target_table]
                                )

                                all_join_paths = self._find_all_join_paths(
                                    current_tables_in_scope, target_table
                                )

                                if all_join_paths:
                                    primary_suggestion = all_join_paths[0]
                                    other_tables = [
                                        t for t in all_matching_tables if t != target_table
                                    ]
                                    also_in = (
                                        f" (also in: {', '.join(other_tables)})"
                                        if other_tables
                                        else ""
                                    )
                                    suggestion_parts = [
                                        f"Validation path: {thought_chain}",
                                        f"Column '{column_name}' not in table '{real_table_name}', but found in table '{target_table}'{also_in}.",
                                        f"A JOIN is required. Recommended fix: {primary_suggestion}",
                                        f"Then use: {target_table}.{target_column}",
                                    ]
                                    quoted_column = f"{self.identifier_quote}{target_column}{self.identifier_quote}"
                                    replacement = f"{target_table}.{quoted_column}"
                                    msg = f"Column '{column_name}' not in '{real_table_name}', but found in '{target_table}'{also_in} which requires a JOIN."

                                    errors.append(
                                        ValidationError(
                                            layer="gamma",
                                            error_type="COLUMN_NOT_FOUND_NEEDS_JOIN",
                                            component="COLUMN",
                                            message=msg,
                                            suggestion=" | ".join(suggestion_parts),
                                            fix_action="ADD_JOIN",
                                            target=f"{table_identifier_in_query}.{column_name}",
                                            replacement=replacement,
                                            candidates=all_join_paths,
                                            context=self._fk_context(
                                                all_join_paths,
                                                target_table,
                                                target_column,
                                                current_tables_in_scope
                                                if cross_table_result["is_exact"]
                                                else (),
                                            ),
                                        )
                                    )
                                    continue  # Skip the regular COLUMN_NOT_FOUND error
                            suggestion_parts = [
                                f"Validation path: {thought_chain}",
                                f"Available columns in '{real_table_name}': {', '.join(available_cols[:8])}",
                            ]

                            if best_col and col_score > 0.6:
                                suggestion_parts.append(
                                    f"Did you mean '{best_col}'? (similarity: {col_score:.2f})"
                                )

                            replacement = None
                            if best_col and col_score > 0.6:
                                quoted_col = (
                                    f"{self.identifier_quote}{best_col}{self.identifier_quote}"
                                )
                                replacement = f"{real_table_name}.{quoted_col}"

                            errors.append(
                                ValidationError(
                                    layer="gamma",
                                    error_type="COLUMN_NOT_FOUND",
                                    component="COLUMN",
                                    message=f"Column '{column_name}' does not exist in table '{real_table_name}'. Context: {thought_chain}",
                                    suggestion=" | ".join(suggestion_parts),
                                    fix_action="REPLACE",
                                    target=f"{table_identifier_in_query}.{column_name}",  # Use original alias
                                    replacement=replacement,
                                    candidates=[
                                        f"{table_identifier_in_query}.{col}"
                                        for col in available_cols
                                    ],
                                )
                            )
                        else:
                            column_context.append("Column exists - OK")

                    else:
                        column_name = column.this.name
                        column_context.append(
                            f"Derived table: checking projection for '{column_name}'"
                        )

                        projected_cols = exported_names(source_node, self.schema, sources_by_scope)
                        found_in_derived = any(
                            c.casefold() == column_name.casefold() for c in projected_cols
                        )
                        if found_in_derived:
                            column_context.append("Column found in derived table projection - OK")
                        else:
                            thought_chain = " → ".join(scope_context + column_context)
                            proj_str = (
                                ", ".join(projected_cols[:10])
                                if projected_cols
                                else "(unable to determine)"
                            )
                            errors.append(
                                ValidationError(
                                    layer="gamma",
                                    error_type="COLUMN_NOT_FOUND",
                                    component="COLUMN",
                                    message=f"Column '{column_name}' does not exist in derived table '{table_identifier_in_query}'. "
                                    f"The subquery only projects: [{proj_str}]. Context: {thought_chain}",
                                    suggestion=f"Add '{column_name}' to the subquery's SELECT list, or use one of the projected columns: {proj_str}",
                                    fix_action="MANUAL_FIX",
                                    target=f"{table_identifier_in_query}.{column_name}",
                                    replacement=None,
                                    candidates=[
                                        f"{table_identifier_in_query}.{c}" for c in projected_cols
                                    ],
                                )
                            )

                else:
                    column_name_str = column.name
                    visible_alias = output_alias_visible(scope, column, self.dialect)
                    if self.dialect == "sqlite":
                        from postsqlfix.validation.sqlite_blocks import alias_visible

                        visible_alias = alias_visible(
                            scope, column, sqlite_sources.rules(self.schema)
                        )
                    if self.alias_sites is not None:
                        parent = column.parent
                        if isinstance(parent, exp.Ordered):
                            parent = parent.parent
                        visible_alias = (
                            parent is not None
                            and parent.parent is scope.expression
                            and parent.arg_key in self.alias_sites
                        )
                    if visible_alias and self._is_column_alias_in_scope(scope, column_name_str):
                        continue
                    possible_tables = self._column_sources(
                        scope, sources_by_scope, column_name_str, column
                    )
                    if not possible_tables:
                        # SQLite DQS only applies to unresolved, unqualified
                        # double-quoted references, never [name] or `name`.
                        start = column.this.meta.get("start")
                        if (
                            self.dialect == "sqlite"
                            and self.schema.sqlite_dqs
                            and column.this.quoted
                            and start is not None
                            and sql_string[start : start + 1] == '"'
                        ):
                            errors.append(
                                ValidationError(
                                    layer="gamma",
                                    error_type="SQLITE_DQS_LITERAL",
                                    component="COLUMN",
                                    level=ErrorLevel.WARNING,
                                    message=f'SQLite treats "{column_name_str}" as a string literal',
                                    suggestion="Use single quotes for a string literal.",
                                )
                            )
                            continue
                        # Hidden row identifiers belong only to visible sources.
                        # A match elsewhere in the catalog cannot authorize a JOIN.
                        if self.dialect == "sqlite" and sqlite_name(
                            column_name_str
                        ) in sqlite_sources.rules(self.schema).get("rowid_names", ()):
                            errors.append(
                                ValidationError(
                                    "gamma",
                                    "COLUMN_NOT_FOUND",
                                    "COLUMN",
                                    f"No visible source exposes {column_name_str}.",
                                    target=column_name_str,
                                    context={"diagnostic_only": True},
                                )
                            )
                            continue
                        current_tables_in_scope = {
                            self.schema.table_key(node.name)
                            for node in sources.values()
                            if isinstance(node, exp.Table)
                        }
                        local = self._local_candidate(column_name_str, current_tables_in_scope)
                        if local:
                            best_local_table, best_local_match, best_local_similarity = local
                            thought_chain = " → ".join(scope_context + column_context)
                            quoted_col = (
                                f"{self.identifier_quote}{best_local_match}{self.identifier_quote}"
                            )

                            errors.append(
                                ValidationError(
                                    layer="gamma",
                                    error_type="COLUMN_NOT_FOUND",
                                    component="COLUMN",
                                    message=f"Column '{column_name_str}' does not exist in any table in the current scope or the entire schema.",
                                    suggestion=f"Did you mean '{best_local_table}.{quoted_col}'? (similarity: {best_local_similarity:.2f}) | Validation path: {thought_chain}",
                                    fix_action="REPLACE",
                                    target=column_name_str,
                                    replacement=quoted_col,
                                    candidates=[best_local_match],
                                )
                            )
                            continue  # Skip cross-table search
                        cross_table_result = self._find_column_in_other_tables(
                            column_name_str, current_tables_in_scope
                        )

                        thought_chain = " → ".join(scope_context + column_context)
                        suggestion_parts = [f"Validation path: {thought_chain}"]

                        if cross_table_result:
                            target_table = cross_table_result["table"]
                            target_column = cross_table_result["column"]
                            is_exact = cross_table_result["is_exact"]
                            all_join_paths = self._find_all_join_paths(
                                current_tables_in_scope, target_table
                            )
                            fk_target_table = self._get_fk_target_table(target_table, target_column)
                            if fk_target_table:
                                all_tables_in_sql = self._get_all_tables_in_sql(
                                    sql_string, self.dialect
                                )
                                if fk_target_table.lower() in {
                                    t.lower() for t in all_tables_in_sql
                                }:
                                    extended_paths = self._find_all_join_paths(
                                        current_tables_in_scope, fk_target_table
                                    )
                                    paths_through_target = [
                                        p
                                        for p in extended_paths
                                        if target_table.lower() in p.lower()
                                    ]
                                    other_complete_paths = [
                                        p
                                        for p in extended_paths
                                        if target_table.lower() not in p.lower()
                                    ]
                                    all_join_paths = (
                                        paths_through_target + other_complete_paths + all_join_paths
                                    )
                                    seen = set()
                                    all_join_paths = [
                                        x for x in all_join_paths if not (x in seen or seen.add(x))
                                    ]
                                    all_join_paths = sorted(all_join_paths, key=self._path_order)
                                    complete_paths = [
                                        p
                                        for p in all_join_paths
                                        if target_table.lower() in p.lower()
                                        and fk_target_table.lower() in p.lower()
                                    ]
                                    if complete_paths:
                                        all_join_paths = complete_paths
                                        all_join_paths = all_join_paths[:2]

                            if all_join_paths:
                                primary_suggestion = all_join_paths[0]

                                match_type = (
                                    "Found"
                                    if is_exact
                                    else f"Found similar column '{target_column}' in"
                                )
                                suggestion_parts.append(
                                    f"Column '{column_name_str}' not in current tables. {match_type} table '{target_table}'."
                                )
                                suggestion_parts.append(
                                    f"A JOIN is required. Recommended fix: {primary_suggestion}"
                                )
                                if len(all_join_paths) > 1:
                                    suggestion_parts.append(
                                        f"Other possible JOINs: {'; '.join(all_join_paths[1:])}"
                                    )
                                is_in_subquery = scope.parent is not None
                                error_context = {
                                    "is_subquery": is_in_subquery,
                                    "scope_index": i,
                                    **self._fk_context(
                                        all_join_paths,
                                        target_table,
                                        target_column,
                                        current_tables_in_scope if is_exact else (),
                                    ),
                                }

                                errors.append(
                                    ValidationError(
                                        layer="gamma",
                                        error_type="COLUMN_NOT_FOUND_NEEDS_JOIN",
                                        component="FROM",
                                        message=f"Column '{column_name_str}' found in table '{target_table}' which requires a JOIN.",
                                        suggestion=" | ".join(suggestion_parts),
                                        fix_action="ADD_JOIN",
                                        target=self._ordered_names(current_tables_in_scope)[0]
                                        if current_tables_in_scope
                                        else "FROM",
                                        replacement=primary_suggestion,
                                        candidates=all_join_paths,
                                        context=error_context,
                                    )
                                )
                            else:
                                heuristic_join_paths = self._infer_same_name_join_paths(
                                    current_tables_in_scope,
                                    target_table,
                                )
                                if heuristic_join_paths:
                                    primary_suggestion = heuristic_join_paths[0]
                                    suggestion_parts.append(
                                        f"Column '{column_name_str}' not in current tables. Found table '{target_table}'."
                                    )
                                    suggestion_parts.append(
                                        f"No foreign-key path found, but a shared key suggests this JOIN: {primary_suggestion}"
                                    )
                                    if len(heuristic_join_paths) > 1:
                                        suggestion_parts.append(
                                            f"Other possible JOINs: {'; '.join(heuristic_join_paths[1:])}"
                                        )

                                    is_in_subquery = scope.parent is not None
                                    error_context = {
                                        "is_subquery": is_in_subquery,
                                        "scope_index": i,
                                        "heuristic_join": True,
                                    }

                                    errors.append(
                                        ValidationError(
                                            layer="gamma",
                                            error_type="COLUMN_NOT_FOUND_NEEDS_JOIN",
                                            component="FROM",
                                            message=f"Column '{column_name_str}' found in table '{target_table}' which requires a JOIN.",
                                            suggestion=" | ".join(suggestion_parts),
                                            fix_action="ADD_JOIN",
                                            target=self._ordered_names(current_tables_in_scope)[0]
                                            if current_tables_in_scope
                                            else "FROM",
                                            replacement=primary_suggestion,
                                            candidates=heuristic_join_paths,
                                            context=error_context,
                                        )
                                    )
                                else:
                                    suggestion_parts.append(
                                        f"Column '{target_column}' exists in table '{target_table}', but a foreign key path could not be found to join it."
                                    )
                                    errors.append(
                                        ValidationError(
                                            layer="gamma",
                                            error_type="COLUMN_NOT_FOUND",
                                            component="COLUMN",
                                            message=f"Column '{column_name_str}' not in scope, but found in unjoinable table '{target_table}'.",
                                            suggestion=" | ".join(suggestion_parts),
                                            fix_action="MANUAL_FIX",
                                            target=column_name_str,
                                        )
                                    )
                        else:
                            suggestion_parts.append(
                                f"Searched in sources: {list(sources)} and across the entire schema."
                            )
                            errors.append(
                                ValidationError(
                                    layer="gamma",
                                    error_type="COLUMN_NOT_FOUND",
                                    component="COLUMN",
                                    message=f"Column '{column_name_str}' does not exist in any table in the current scope or the entire schema.",
                                    suggestion=" | ".join(suggestion_parts),
                                    fix_action="MANUAL_FIX",
                                    target=column_name_str,
                                )
                            )
                    elif len(possible_tables) > 1:
                        merged = sum(
                            any(
                                c.name.casefold() == column_name_str.casefold()
                                for c in (j.args.get("using") or ())
                            )
                            for j in scope.expression.args.get("joins", ())
                        )
                        if self.dialect != "mysql" and merged == len(possible_tables) - 1:
                            continue
                        if (
                            self.dialect == "mysql"
                            and output_alias_visible(scope, column, self.dialect)
                            and any(
                                isinstance(e, exp.Column)
                                and e.name.casefold() == column.name.casefold()
                                for e in scope.expression.expressions
                            )
                        ):
                            continue
                        thought_chain = " → ".join(scope_context + column_context)
                        errors.append(
                            ValidationError(
                                layer="gamma",
                                error_type="COLUMN_AMBIGUOUS",
                                component="COLUMN",
                                message=f"Column '{column.this.name}' is ambiguous - exists in multiple tables: {', '.join(possible_tables)}. Context: {thought_chain}",
                                suggestion=f"Qualify the column, e.g., '{possible_tables[0]}.{column.this.name}'",
                                fix_action="REPLACE",
                                target=column.this.name,
                                replacement=f"{possible_tables[0]}.{column.this.name}",
                                candidates=[f"{t}.{column.this.name}" for t in possible_tables],
                                context={"qualifier_owners": tuple(possible_tables)}
                                if self.dialect == "mysql"
                                else {},
                            )
                        )

            if self.dialect == "mysql":
                cte = scope.expression.find_ancestor(exp.CTE)
                self._exclude_join_peers(scope, errors[first_error:])
                if (
                    not known_only
                    and self.structural_rules.get("fk_plan_recovery")
                    and len(errors) > first_error
                ):
                    from postsqlfix.validation.fk_recovery import supplement

                    supplement(scope, sources, errors[first_error:], self.schema, pinned)
                local_sites = None
                for error in errors[first_error:]:
                    error.context.setdefault("scope_index", i)
                    error.context["scope_path"] = block_path(scope)
                    if (
                        pinned
                        and error.error_type == "COLUMN_NOT_FOUND"
                        and error.context.get("binding_key") in pinned
                    ):
                        error.context.update(keep_role=True, fold_aliases=bool(fold))
                    if error.context.get("fk_paths") or error.context.get("fk_extra"):
                        if local_sites is None:
                            from postsqlfix.validation.bindings import local_column_sites

                            local_sites = local_column_sites(scope, sources_by_scope, self.schema)
                        if local_sites:
                            error.context["fk_local_sites"] = local_sites
                    if error.context.get("qualifier_owners"):
                        error.context["fold_aliases"] = bool(self.schema.lower_case_table_names)
                    if not known_only and self.schema.lookup_edges and not self.schema.foreign_keys:
                        plans = plans_for(scope, i, sources, self.schema, error, limit=None)
                        if plans:
                            error.context["lookup_plans"] = plans
                            adding = isinstance(plans[0], LookupPlan)
                            error.error_type = (
                                "COLUMN_NOT_FOUND_NEEDS_JOIN" if adding else "COLUMN_NOT_FOUND"
                            )
                            error.target = error.context["reference"]
                            error.fix_action = "ADD_JOIN" if adding else "REPLACE"
                            error.replacement = None
                            error.candidates = [p.describe() for p in plans[:SITE_WIDTH]]
                            error.message = f"{error.target} needs a source in query block {i + 1}."
                            error.suggestion = "\n".join(p.describe() for p in plans)
                    if cte:
                        error.message = f"In CTE '{cte.alias}': {error.message}"
        if (
            self.dialect == "mysql"
            and not known_only
            and self.schema.lookup_edges
            and not self.schema.foreign_keys
            and self.structural_rules.get("independent_lookup_spelling")
        ):
            for error, plan in independent_spellings(errors, sources_by_scope, self.schema):
                error.context["independent_spelling"] = plan
        return errors

    def _validate_column_list(
        self,
        columns: List[Tuple[Optional[str], str]],
        component: str,
        from_tables: Set[str],
        sql_string: Optional[str],
    ) -> List[ValidationError]:
        """验证列列表( 复用原_validate_column逻辑 )"""
        errors = []

        for table, column in columns:
            if column == "*" or self._is_aggregate_function(column) or self._is_expression(column):
                continue
            if sql_string and table is None:
                alias_pattern = rf'\bAS\s+["\']?{re.escape(column)}["\']?\b'
                if re.search(alias_pattern, sql_string, re.IGNORECASE):
                    continue
            if table is not None:
                if not self.schema.has_table(table):
                    errors.append(
                        ValidationError(
                            layer="gamma",
                            error_type="TABLE_NOT_FOUND",
                            component=component,
                            message=f"Table '{table}' does not exist",
                            candidates=list(self.schema.tables),
                        )
                    )
                    continue

                if not self.schema.has_column(table, column):
                    errors.append(self._create_column_not_found_error(table, column, component))
            else:
                exact_tables = [t for t in from_tables if self.schema.has_column(t, column)]

                if not exact_tables:
                    errors.append(
                        self._create_column_ambiguous_error(column, component, from_tables)
                    )
                elif len(exact_tables) > 1:
                    errors.append(
                        ValidationError(
                            layer="gamma",
                            error_type="COLUMN_AMBIGUOUS",
                            component=component,
                            message=f"Column '{column}' exists in multiple tables",
                            suggestion=f"Specify table: {', '.join(f'{t}.{column}' for t in exact_tables)}",
                            fix_action="REPLACE",
                            target=column,
                            candidates=[f"{t}.{column}" for t in exact_tables],
                        )
                    )

        return errors

    def _create_column_not_found_error(
        self, table: str, column: str, component: str
    ) -> ValidationError:
        """创建列不存在错误( 保留原逻辑的详细建议 )"""
        available_columns = self.schema.columns.get(table, set())
        match_result = SimilarityMatcher.find_best_match(column, available_columns, threshold=0.7)

        if match_result:
            best_column, score = match_result
            quoted_column = f"{self.identifier_quote}{best_column}{self.identifier_quote}"
            suggestion = f"Did you mean '{table}.{quoted_column}'?"
            replacement = f"{table}.{quoted_column}"

            return ValidationError(
                layer="gamma",
                error_type="COLUMN_NOT_FOUND",
                component=component,
                message=f"Column '{column}' does not exist in table '{table}'",
                suggestion=suggestion,
                fix_action="REPLACE",
                target=f"{table}.{column}",
                replacement=replacement,
            )
        else:
            return ValidationError(
                layer="gamma",
                error_type="COLUMN_NOT_FOUND",
                component=component,
                message=f"Column '{column}' does not exist in table '{table}'",
                suggestion=f"Available columns in '{table}': {', '.join(list(available_columns)[:5])}",
                candidates=list(available_columns),
            )

    def _create_column_ambiguous_error(
        self, column: str, component: str, search_tables: Set[str], cqs: Optional[CQS] = None
    ) -> ValidationError:
        """创建列推断失败错误"""
        best_match = None
        best_similarity = 0

        for table in search_tables:
            if cqs and table in cqs.ctes:
                cte_cqs = cqs.ctes[table]
                table_columns = {col for _, col in cte_cqs.columns}
            else:
                table_columns = self.schema.columns.get(table, set())

            for col in table_columns:
                similarity = SimilarityMatcher.calculate(column, col)
                if similarity > best_similarity:
                    best_similarity = similarity
                    best_match = (table, col)

        if best_match and best_similarity > 0.7:
            table, col = best_match
            quoted_col = f"{self.identifier_quote}{col}{self.identifier_quote}"
            suggestion = f"Did you mean '{table}.{quoted_col}'?"
            replacement = f"{table}.{quoted_col}"

            return ValidationError(
                layer="gamma",
                error_type="COLUMN_NOT_FOUND",
                component=component,
                message=f"Column '{column}' does not exist in any table",
                suggestion=suggestion,
                fix_action="REPLACE",
                target=column,
                replacement=replacement,
            )
        else:
            return ValidationError(
                layer="gamma",
                error_type="COLUMN_NOT_FOUND",
                component=component,
                message=f"Column '{column}' does not exist in any table",
                suggestion="Check column name spelling",
            )

    def _validate_order_by_columns(
        self, cqs: CQS, sql_string: Optional[str], alias_map: Dict[str, str]
    ) -> List[ValidationError]:
        """验证ORDER BY列 with enhanced context tracking"""
        errors = []

        validation_context = []
        validation_context.append(f"Validating {len(cqs.order_by)} ORDER BY item(s)")
        validation_context.append(f"SELECT columns: {[c for _, c in cqs.columns]}")
        validation_context.append(f"GROUP BY columns: {[c for _, c in cqs.group_by]}")

        select_columns = {column for _, column in cqs.columns}
        group_by_columns = {column for _, column in cqs.group_by}

        for idx, order_item in enumerate(cqs.order_by):
            if not isinstance(order_item, tuple) or len(order_item) < 2:
                continue

            try:
                item_context = []
                item_context.append(f"ORDER BY item #{idx + 1}: {order_item}")

                table_or_alias = order_item[0]
                column = order_item[1]

                item_context.append(f"Parsed as: table='{table_or_alias}', column='{column}'")
                real_table = self.schema.table_key(alias_map.get(table_or_alias, table_or_alias))
                if real_table != table_or_alias:
                    item_context.append(f"Resolved alias '{table_or_alias}' -> '{real_table}'")
                is_aggregate = (
                    table_or_alias and isinstance(table_or_alias, str) and "(" in table_or_alias
                )

                if is_aggregate:
                    item_context.append("Identified as aggregate function - skipping")
                    continue
                if real_table and column:
                    item_context.append(f"Checking column '{column}' in table '{real_table}'")
                    is_subquery_or_cte = real_table not in self.schema.tables
                    if is_subquery_or_cte:
                        item_context.append(
                            f"Skipping validation - '{real_table}' is a subquery/CTE, not a schema table"
                        )
                        continue

                    if not self._has_column_dialect_aware(real_table, column):
                        available_cols = list(self.schema.columns.get(real_table, set()))
                        best_col, col_score = SimilarityMatcher.find_best_match(
                            column, available_cols
                        ) or (None, 0)

                        thought_chain = " → ".join(validation_context + item_context)

                        suggestion_parts = [
                            f"Validation path: {thought_chain}",
                            f"Available columns in '{real_table}': {', '.join(available_cols[:8])}",
                        ]

                        if best_col and col_score > 0.6:
                            suggestion_parts.append(
                                f"Did you mean '{best_col}'? (similarity: {col_score:.2f})"
                            )
                        replacement = None
                        if best_col and col_score > 0.6:
                            quoted_col = f"{self.identifier_quote}{best_col}{self.identifier_quote}"
                            replacement = f"{real_table}.{quoted_col}"

                        errors.append(
                            ValidationError(
                                layer="gamma",
                                error_type="COLUMN_NOT_FOUND",
                                component="ORDER_BY",
                                message=f"ORDER BY column '{column}' does not exist in table '{real_table}'. Context: {thought_chain}",
                                suggestion=" | ".join(suggestion_parts),
                                level=ErrorLevel.ERROR,
                                fix_action="REPLACE"
                                if best_col and col_score > 0.6
                                else "MANUAL_FIX",
                                target=f"{real_table}.{column}",
                                replacement=replacement,
                                candidates=[f"{real_table}.{c}" for c in available_cols],
                            )
                        )
                elif column:
                    item_context.append("Unqualified column - searching in all tables")

                    found_in_tables = [t for t in cqs.tables if self.schema.has_column(t, column)]
                    item_context.append(f"Found in tables: {found_in_tables}")

                    if not found_in_tables:
                        thought_chain = " → ".join(validation_context + item_context)

                        errors.append(
                            ValidationError(
                                layer="gamma",
                                error_type="COLUMN_NOT_FOUND",
                                component="ORDER_BY",
                                message=f"ORDER BY column '{column}' does not exist in any table. Context: {thought_chain}",
                                suggestion=f"Validation path: {thought_chain} | Available tables: {', '.join(cqs.tables)}",
                                level=ErrorLevel.WARNING,
                                fix_action="MANUAL_FIX",
                                target=column,
                                candidates=[],
                            )
                        )
                if (
                    not is_aggregate
                    and column not in select_columns
                    and column not in group_by_columns
                ):
                    thought_chain = " → ".join(validation_context + item_context)

                    errors.append(
                        ValidationError(
                            layer="beta",
                            error_type="ORDER_BY_REFERENCE",
                            component="ORDER_BY",
                            message=f"ORDER BY column '{column}' not in SELECT or GROUP BY. Context: {thought_chain}",
                            suggestion=f"Validation path: {thought_chain} | Add '{column}' to SELECT clause or use a column that is already selected",
                            level=ErrorLevel.WARNING,
                            fix_action="ADD",
                            target="SELECT",
                            replacement=f"SELECT ..., {column}",
                            candidates=list(select_columns),
                        )
                    )

            except Exception as e:
                thought_chain = " → ".join(
                    validation_context + [f"Error processing item #{idx + 1}: {str(e)}"]
                )

                errors.append(
                    ValidationError(
                        layer="gamma",
                        error_type="ORDER_BY_PARSE",
                        component="ORDER_BY",
                        message=f"Error processing ORDER BY item: {str(e)}. Context: {thought_chain}",
                        suggestion=f"Validation path: {thought_chain} | Check ORDER BY syntax",
                        level=ErrorLevel.WARNING,
                        fix_action="MANUAL_FIX",
                    )
                )

        return errors

    @staticmethod
    def _is_aggregate_function(expression: str) -> bool:
        """判断是否是聚合函数"""
        if not isinstance(expression, str):
            return False

        aggregate_funcs = ["SUM(", "COUNT(", "AVG(", "MAX(", "MIN(", "ABS("]
        return any(expression.upper().startswith(func) for func in aggregate_funcs)

    @staticmethod
    def _is_expression(column_text: str) -> bool:
        """判断是否是表达式或函数"""
        if not isinstance(column_text, str):
            return False

        return "(" in column_text and ")" in column_text

    @staticmethod
    def _is_simple_column(col_name: str) -> bool:
        """判断是否是简单列名( 非子查询/表达式 )"""
        if not isinstance(col_name, str):
            return False

        col_name_norm = col_name.strip().upper()
        return (
            not (col_name_norm.startswith(("(", "SELECT", "CASE", "CAST"))) and "." not in col_name
        )

    def _validate_subquery_references(
        self, cqs: CQS, sql_string: Optional[str]
    ) -> List[ValidationError]:
        """Validate subquery-specific reference issues"""
        errors = []

        if not sql_string:
            return errors
        sql_lower = sql_string.lower()

        import re

        if "where" in sql_lower and "select" in sql_lower:
            ambiguous_pattern = r"where\s+(?:.*\s+and\s+)?(\w+)\s*=\s*\w+\.\w+"
            matches = re.findall(ambiguous_pattern, sql_lower)

            for column in matches:
                tables_with_column = [
                    table for table in self.schema.tables if self.schema.has_column(table, column)
                ]

                if len(tables_with_column) > 1:
                    errors.append(
                        ValidationError(
                            layer="gamma",
                            error_type="AMBIGUOUS_COLUMN_REFERENCE",
                            component="WHERE",
                            message=f"Column '{column}' is ambiguous - exists in multiple tables: {', '.join(tables_with_column)}",
                            suggestion=f"Qualify the column reference, e.g., table_name.{column}",
                            candidates=[f"{table}.{column}" for table in tables_with_column],
                        )
                    )
        invalid_alias_pattern = r"(\w+)\.(\w+)"
        alias_refs = re.findall(invalid_alias_pattern, sql_string)

        for alias, column in alias_refs:
            if alias not in self.schema.tables:
                subquery_pattern = rf"\(\s*select.*?\)\s+{re.escape(alias)}"
                subquery_match = re.search(subquery_pattern, sql_lower, re.DOTALL)

                if subquery_match:
                    subquery_content = subquery_match.group(0)
                    select_pattern = r"select\s+(.*?)\s+from"
                    select_match = re.search(
                        select_pattern, subquery_content, re.DOTALL | re.IGNORECASE
                    )

                    if select_match:
                        select_clause = select_match.group(1)
                        if column not in select_clause:
                            errors.append(
                                ValidationError(
                                    layer="gamma",
                                    error_type="INVALID_COLUMN",
                                    component="SELECT",
                                    message=f"Column '{column}' not found in subquery alias '{alias}'",
                                    suggestion="Check the subquery SELECT clause for available columns",
                                    candidates=[],
                                )
                            )

        return errors

    def _validate_table_references_sqlglot(
        self, dialect: str, sql_string: str
    ) -> List[ValidationError]:
        """Use SQLGlot API to validate all table references in column expressions"""
        errors = []

        try:
            import sqlglot
            from sqlglot import exp

            ast = sqlglot.parse_one(sql_string, read=dialect)
            if not ast:
                return errors
            tables_in_from = set()
            for table_node in ast.find_all(exp.Table):
                table_name = str(table_node.name)
                tables_in_from.add(table_name)
                if hasattr(table_node, "alias") and table_node.alias:
                    alias_name = str(table_node.alias)
                    tables_in_from.add(alias_name)
            for subquery_node in ast.find_all(exp.Subquery):
                if subquery_node.alias:
                    alias_name = str(subquery_node.alias)
                    tables_in_from.add(alias_name)
            for column_node in ast.find_all(exp.Column):
                if column_node.table:  # Only check qualified column references
                    table_ref = str(column_node.table)
                    column_name = str(column_node.name)
                    if table_ref not in tables_in_from:
                        found_in_schema = self.schema.has_table(table_ref)

                        errors.append(
                            ValidationError(
                                layer="gamma",
                                error_type="TABLE_NOT_IN_FROM",
                                component="COLUMN_REFERENCE",
                                message=f"Table '{table_ref}' in '{table_ref}.{column_name}' is not in FROM clause",
                                suggestion=f"Add '{table_ref}' to FROM clause or use correct table alias",
                                candidates=[f"JOIN {table_ref} ON ..."]
                                if found_in_schema
                                else list(tables_in_from),
                            )
                        )

        except Exception:
            pass

        return errors

    def _validate_column_references_by_scope(
        self, dialect: str, sql_string: str
    ) -> List[ValidationError]:
        """Use SQLGlot scope API to validate column references in all scopes (including subqueries)"""
        errors = []

        try:
            import sqlglot
            from sqlglot import exp
            from sqlglot.optimizer.scope import traverse_scope

            ast = sqlglot.parse_one(sql_string, read=dialect)
            if not ast:
                return errors
            for scope in traverse_scope(ast):
                for column_node in scope.expression.find_all(exp.Column):
                    column_name = str(column_node.name)
                    table_name = str(column_node.table) if column_node.table else None
                    if column_name == "*" or self._is_aggregate_function(column_name):
                        continue
                    if table_name:
                        self._validate_qualified_column_in_scope(
                            scope, table_name, column_name, errors
                        )
                    else:
                        self._validate_unqualified_column_in_scope(scope, column_name, errors)

        except Exception:
            pass

        return errors

    def _validate_qualified_column_in_scope(
        self, scope, table_name: str, column_name: str, errors: List[ValidationError]
    ) -> None:
        """Validate a qualified column reference (table.column) within a specific scope"""
        scope_sources = getattr(scope, "sources", {})
        table_found = False
        for source_alias, source_table in scope_sources.items():
            actual_table_name = str(source_table) if hasattr(source_table, "name") else source_alias

            if source_alias == table_name or actual_table_name == table_name:
                table_found = True
                if hasattr(source_table, "name") and self.schema.has_table(actual_table_name):
                    if not self.schema.has_column(actual_table_name, column_name):
                        errors.append(
                            ValidationError(
                                layer="gamma",
                                error_type="COLUMN_NOT_FOUND",
                                component="COLUMN_REFERENCE",
                                message=f"Column '{column_name}' does not exist in table '{actual_table_name}'",
                                suggestion=f"Available columns: {', '.join(list(self.schema.columns.get(actual_table_name, set()))[:5])}",
                                candidates=list(self.schema.columns.get(actual_table_name, set())),
                            )
                        )
                break
        if not table_found and self.schema.has_table(table_name):
            if not self.schema.has_column(table_name, column_name):
                errors.append(
                    ValidationError(
                        layer="gamma",
                        error_type="COLUMN_NOT_FOUND",
                        component="COLUMN_REFERENCE",
                        message=f"Column '{column_name}' does not exist in table '{table_name}'",
                        suggestion=f"Available columns: {', '.join(list(self.schema.columns.get(table_name, set()))[:5])}",
                        candidates=list(self.schema.columns.get(table_name, set())),
                    )
                )
        elif not table_found:
            errors.append(
                ValidationError(
                    layer="gamma",
                    error_type="TABLE_NOT_IN_SCOPE",
                    component="COLUMN_REFERENCE",
                    message=f"Table '{table_name}' is not available in current scope",
                    suggestion=f"Available tables in scope: {', '.join(scope_sources.keys())} or check if table exists in schema",
                    candidates=list(scope_sources.keys()) + list(self.schema.tables),
                )
            )

    def _validate_unqualified_column_in_scope(
        self, scope, column_name: str, errors: List[ValidationError]
    ) -> None:
        """Validate an unqualified column reference within a specific scope"""
        scope_sources = getattr(scope, "sources", {})
        matching_tables = []
        is_column_alias = self._is_column_alias_in_scope(scope, column_name)
        if is_column_alias:
            return
        for source_alias, source_table in scope_sources.items():
            actual_table_name = str(source_table) if hasattr(source_table, "name") else source_alias
            if hasattr(source_table, "name") and self.schema.has_table(actual_table_name):
                if self.schema.has_column(actual_table_name, column_name):
                    matching_tables.append(actual_table_name)
            elif not hasattr(source_table, "name"):
                matching_tables.append(source_alias)
        if len(matching_tables) == 0:
            for table_name in self.schema.tables:
                if self.schema.has_column(table_name, column_name):
                    matching_tables.append(table_name)
        if len(matching_tables) == 0:
            available_tables = list(scope_sources.keys())
            if available_tables:
                errors.append(
                    ValidationError(
                        layer="gamma",
                        error_type="COLUMN_NOT_FOUND",
                        component="COLUMN_REFERENCE",
                        message=f"Column '{column_name}' not found in any table in current scope",
                        suggestion=f"Available tables in scope: {', '.join(available_tables)}. Check column spelling or qualify with table name.",
                        candidates=[f"{table}.{column_name}" for table in available_tables],
                    )
                )
        elif len(matching_tables) > 1:
            errors.append(
                ValidationError(
                    layer="gamma",
                    error_type="COLUMN_AMBIGUOUS",
                    component="COLUMN_REFERENCE",
                    message=f"Column '{column_name}' is ambiguous - exists in multiple tables in scope: {', '.join(matching_tables)}",
                    suggestion="Qualify the column reference with table name",
                    candidates=[f"{table}.{column_name}" for table in matching_tables],
                )
            )

    def _is_column_alias_in_scope(self, scope, column_name: str) -> bool:
        """Check if the column name is an alias defined in the SELECT clause of this scope"""
        try:
            from sqlglot import exp

            if hasattr(scope, "expression") and isinstance(scope.expression, exp.Select):
                select_expr = scope.expression
                for expression in select_expr.expressions:
                    if hasattr(expression, "alias") and expression.alias:
                        alias_name = str(expression.alias)
                        if alias_name == column_name or (
                            self.dialect == "mysql"
                            and alias_name.casefold() == column_name.casefold()
                        ):
                            return True

            return False
        except Exception:
            return False

    def _find_join_path(self, from_tables: Set[str], to_table: str) -> Optional[str]:
        """
        查找从当前表集合到目标表的 JOIN 路径

        Args:
            from_tables: 当前 FROM 子句中的表集合
            to_table: 目标表（包含所需列的表）

        Returns:
            如果存在 JOIN 路径，返回 JOIN SQL 字符串
            否则返回 None
        """
        return next(iter(self._find_all_join_paths(from_tables, to_table)), None)

    def _find_column_in_other_tables(
        self,
        column_name: str,
        current_tables: Set[str],
        preferred_source_table: Optional[str] = None,
        sql_string: Optional[str] = None,
    ) -> Optional[Dict]:
        """
        在整个 schema 中搜索列，优先精确匹配，然后是相似度匹配。

        Args:
            column_name: 要搜索的列名
            current_tables: 当前 FROM 子句中已有的表，将从搜索中排除

        Returns:
            如果找到匹配的列，返回一个字典，否则返回 None.
            {
                'table': 表名,
                'column': 匹配到的列名 (可能与输入不同),
                'similarity': 相似度分数,
                'is_exact': 是否为精确匹配
            }
        """
        current = {tbl.lower() for tbl in current_tables}
        search_tables = self._ordered_names(
            t for t in self.schema.tables if t.lower() not in current
        )
        exact_matches = []
        for table_name in search_tables:
            if self._has_column_dialect_aware(table_name, column_name):
                exact_matches.append(table_name)
        if exact_matches:
            best_table = self._select_best_table_by_join_path(
                exact_matches,
                current_tables,
                preferred_source_table=preferred_source_table,
                sql_string=sql_string,
            )
            return {
                "table": best_table,
                "column": column_name,  # 精确匹配，列名就是输入名
                "similarity": 1.0,
                "is_exact": True,
                "all_tables": exact_matches,  # All tables that have this column
            }
        best_match = None
        best_similarity = 0.7  # 跨表搜索要求更高的相似度阈值

        for table_name in search_tables:
            table_columns = self.schema.columns.get(table_name, set())
            for col in self._ordered_names(table_columns):
                similarity = SimilarityMatcher.calculate(column_name, col)
                if similarity > best_similarity:
                    best_similarity = similarity
                    best_match = {
                        "table": table_name,
                        "column": col,
                        "similarity": similarity,
                        "is_exact": False,
                    }

        return best_match

    def _fk_context(self, paths, table, column, inputs=()):
        """Freeze declared FK edges, independent of the rendered prompt or model."""
        if self.dialect != "mysql":
            return {}
        from postsqlfix.core.sql_parser import parse_mysql_query

        routes = []
        for fragment in paths:
            try:
                joins = parse_mysql_query("SELECT 1 FROM _src " + fragment).args.get("joins", ())
            except (sqlglot.errors.SqlglotError, ValueError, RecursionError):
                continue
            route = []
            for join in joins:
                eq = join.args.get("on")
                if not isinstance(eq, exp.EQ) or not isinstance(join.this, exp.Table):
                    break
                if not all(isinstance(c, exp.Column) and c.table for c in (eq.left, eq.right)):
                    break
                a, b = (eq.left.table, eq.left.name), (eq.right.table, eq.right.name)
                edge = next((e for e in ((a, b), (b, a)) if self.schema.supports_fk(e)), None)
                # The flat catalog cannot certify part of a composite FK.
                if not edge:
                    break
                src, dst = (a, b) if b[0] == join.this.name else (b, a)
                if dst[0] != join.this.name or (route and src[0] != route[-1][1][0]):
                    break
                route.append((src, dst))
            else:
                if route and route[-1][1][0] == table:
                    routes.append(tuple(route))
        # Ranking a destination for the text prompt is not an exclusivity
        # proof. Preserve complete direct edges to other exact-name owners.
        # Each alternative is an independent one-hop plan, never an extra
        # hop that can be appended to another route.
        direct = set()
        if inputs and routes:
            for edge in self.schema.foreign_keys:
                for source, dest in (edge, edge[::-1]):
                    if (
                        source[0] in inputs
                        and dest[0] not in inputs
                        and dest[0] != table
                        and self._has_column_dialect_aware(dest[0], column)
                        and self.schema.supports_fk(edge)
                    ):
                        direct.add(((source, dest),))
        added = {right[0] for route in (*routes, *direct) for _, right in route}
        return {
            "fk_paths": tuple(routes),
            "fk_direct": tuple(sorted(direct)),
            "fk_target": (table, column),
            "fk_columns": tuple(
                (t, frozenset(c.casefold() for c in self.schema.columns[t]))
                for t in sorted(added)
                if t in self.schema.columns
            ),
            "fold_aliases": bool(self.schema.lower_case_table_names),
        }

    def _find_all_join_paths(
        self,
        from_tables: Set[str],  # 'from_tables' is our 'existing_tables' context
        to_table: str,
    ) -> List[str]:
        """
        查找并生成所有可能的、增量的 JOIN SQL 语句。
        """
        try:
            path_finder = ForeignKeyPathFinder(self.schema)
            all_join_sqls = []
            diagnostic_paths = []
            for start_table in from_tables:
                if start_table == to_table or (
                    self.dialect != "mysql" and start_table.lower() == to_table.lower()
                ):
                    continue

                table_paths = path_finder.find_paths(start_table, to_table)

                for path in table_paths:
                    if self.dialect == "mysql":
                        if not any(t in from_tables for t in path[1:-1]):
                            options = list(path_finder.mysql_join_fragments(path, from_tables))
                            if not options:
                                diagnostic_paths.append(path)
                            all_join_sqls.extend(options)
                    elif path:
                        join_sql = path_finder.generate_join_sql(path, from_tables)
                        if join_sql:
                            all_join_sqls.append(join_sql)
            # Incomplete catalog metadata can still identify a missing source.
            # Keep that diagnostic separate from the grants in _fk_context.
            if not all_join_sqls and diagnostic_paths:
                all_join_sqls = [
                    s
                    for p in diagnostic_paths
                    if (s := path_finder.generate_join_sql(p, from_tables))
                ]
            unique_joins = sorted(set(all_join_sqls), key=self._path_order)

            return unique_joins

        except Exception:
            return []

    def _get_fk_target_table(self, table: str, column: str) -> Optional[str]:
        """
        检查指定表的列是否是外键，如果是，返回外键指向的目标表。

        Args:
            table: 表名
            column: 列名

        Returns:
            如果该列是外键，返回目标表名；否则返回 None
        """
        try:
            for (src_table, src_col), (tgt_table, tgt_col) in self.schema.foreign_keys:
                if src_table.lower() == table.lower() and src_col.lower() == column.lower():
                    return tgt_table
            return None
        except Exception:
            return None

    def _infer_same_name_join_paths(
        self,
        from_tables: Set[str],
        to_table: str,
    ) -> List[str]:
        """
        Fallback when no FK path exists in schema metadata.

        Infer a direct JOIN if a current table and the target table share the
        exact same key-like column name (e.g. CustomerID, account_id).
        """
        if self.dialect == "mysql" and not self.schema.foreign_keys:
            # Only pre-profiled edges can authorize a no-FK lookup.
            return []
        try:
            target_columns = self.schema.columns.get(to_table, set())
            target_lower = {c.lower(): c for c in target_columns}
            join_sqls = []

            def is_key_like(col: str) -> bool:
                col_l = col.lower()
                return col_l == "id" or col_l.endswith("id") or col_l.endswith("_id")

            for src_table in from_tables:
                src_columns = self.schema.columns.get(src_table, set())
                for src_col in src_columns:
                    src_col_l = src_col.lower()
                    if src_col_l in target_lower and is_key_like(src_col):
                        tgt_col = target_lower[src_col_l]
                        join_sqls.append(
                            f"INNER JOIN {self.identifier_quote}{to_table}{self.identifier_quote} "
                            f"ON {self.identifier_quote}{src_table}{self.identifier_quote}.{self.identifier_quote}{src_col}{self.identifier_quote} = "
                            f"{self.identifier_quote}{to_table}{self.identifier_quote}.{self.identifier_quote}{tgt_col}{self.identifier_quote}"
                        )
            seen = set()
            ordered = []
            for sql in sorted(join_sqls, key=self._path_order):
                if sql not in seen:
                    ordered.append(sql)
                    seen.add(sql)
            return ordered
        except Exception:
            return []

    def _get_all_tables_in_sql(self, sql_string: str, dialect: str) -> Set[str]:
        """
        从SQL字符串中提取所有被引用的表名（包括子查询中的）。

        Args:
            sql_string: SQL查询字符串
            dialect: SQL方言

        Returns:
            所有表名的集合
        """
        try:
            import sqlglot
            from sqlglot import exp

            ast = sqlglot.parse_one(sql_string, read=dialect)
            if not ast:
                return set()
            tables = set()
            for table_node in ast.find_all(exp.Table):
                table_name = table_node.this.name
                tables.add(table_name)

            return tables
        except Exception:
            return set()

    def _select_best_table_by_join_path(
        self,
        candidate_tables: List[str],
        current_tables: Set[str],
        preferred_source_table: Optional[str] = None,
        sql_string: Optional[str] = None,
    ) -> str:
        """
        从多个候选表中选择JOIN路径最短的表。

        Args:
            candidate_tables: 包含目标列的候选表列表
            current_tables: 当前FROM子句中的表

        Returns:
            最佳候选表名
        """
        if len(candidate_tables) == 1:
            return candidate_tables[0]

        try:
            path_finder = ForeignKeyPathFinder(self.schema)
            best_table = candidate_tables[0]
            best_score = None
            current_tables_lower = {t.lower() for t in current_tables}
            preferred = (
                preferred_source_table
                if preferred_source_table and preferred_source_table.lower() in current_tables_lower
                else None
            )
            referenced_columns = set()
            if sql_string:
                try:
                    referenced_columns = {
                        m.group(1).lower()
                        for m in re.finditer(r"\b[A-Za-z_][\w]*\.(\w+)\b", sql_string)
                    }
                except Exception:
                    referenced_columns = set()

            for candidate in candidate_tables:
                shortest_for_this_candidate = float("inf")
                shortest_from_preferred = float("inf")
                direct_from_preferred = False
                candidate_columns = {c.lower() for c in self.schema.columns.get(candidate, set())}
                referenced_coverage = len(referenced_columns & candidate_columns)

                for start_table in current_tables:
                    paths = path_finder.find_paths(start_table, candidate, max_depth=4)
                    if paths:
                        shortest_path_len = min(len(p) for p in paths)
                        shortest_for_this_candidate = min(
                            shortest_for_this_candidate, shortest_path_len
                        )
                        if preferred and start_table.lower() == preferred.lower():
                            shortest_from_preferred = min(
                                shortest_from_preferred, shortest_path_len
                            )
                            if shortest_path_len == 2:
                                direct_from_preferred = True

                score = (
                    -referenced_coverage,
                    0 if direct_from_preferred else 1,
                    shortest_from_preferred,
                    shortest_for_this_candidate,
                    len(candidate),
                    (
                        (candidate.casefold(), candidate)
                        if self.dialect == "mysql"
                        else candidate_tables.index(candidate)
                    ),
                )

                if best_score is None or score < best_score:
                    best_score = score
                    best_table = candidate

            return best_table

        except Exception:
            return self._ordered_names(candidate_tables)[0]
