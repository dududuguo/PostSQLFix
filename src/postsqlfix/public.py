"""Small public interface for validation, bounded repair and verified publication."""

from collections.abc import Callable
from dataclasses import dataclass, replace
from pathlib import Path
from typing import Literal, Protocol

import sqlparse
from sqlglot import exp
from sqlglot.errors import SqlglotError
from postsqlfix.core.sql_parser import parse_mysql_query

from postsqlfix.analysis.mysql_catalog import MySQLCatalog, check_functions
from postsqlfix.api.validator_api import get_schema, verified_output
from postsqlfix.core.cqs import FormalSchema
from postsqlfix.core.sql_parser import sqlglot_dialect
from postsqlfix.core.utils import extract_sqlite_schema
from postsqlfix.diagnostics.dialect.loader import load_dialect_config
from postsqlfix.diagnostics.error_model import ErrorLevel, ValidationResult
from postsqlfix.repair.feedback import EMPTY, infrastructure, observe
from postsqlfix.repair.llm_client import LLMClient
from postsqlfix.repair.beaver_client import BeaverClient
from postsqlfix.temporal.repair_monitor import TemporalRepairMonitor
from postsqlfix.core.sql_parser import SQLParser
from postsqlfix.repair.repair_context import RepairContext
from postsqlfix.repair.repair_executor import SQLiteExecutor
from postsqlfix.repair.repair_orchestrator import RepairOrchestrator
from postsqlfix.validation.validator import HierarchicalValidator


class QueryExecutor(Protocol):
    """A caller-owned, read-only executor for one database snapshot."""

    def execute(self, sql: str) -> tuple[list | tuple | None, str | None]: ...


@dataclass(frozen=True, slots=True)
class RepairResult:
    """The final SQL and its execution status. Discarded proposals are never returned."""

    sql: str
    status: Literal["unchanged", "repaired", "unresolved", "unavailable"]
    empty: bool | None
    attempts: int = 0
    model_requests: int = 0
    prompt_tokens: int | None = 0
    completion_tokens: int | None = 0

    @property
    def total_tokens(self) -> int | None:
        if self.prompt_tokens is None or self.completion_tokens is None:
            return None
        return self.prompt_tokens + self.completion_tokens

    @property
    def executable(self) -> bool:
        return self.status in ("unchanged", "repaired")


def _configuration(dialect: str, profile: str | None):
    name = sqlglot_dialect(dialect.lower())
    if name not in ("mysql", "sqlite", "postgres"):
        raise ValueError("Expected sqlite, mysql or postgres")
    if profile is not None and (name, profile) != ("mysql", "beaver"):
        raise ValueError("The beaver profile is available for MySQL only")
    return name, load_dialect_config(name, profile=profile)


def _schema_dialect(schema: FormalSchema, dialect: str | None) -> str:
    bound = schema.dialect_config
    if bound is None:
        return "sqlite" if dialect is None else dialect
    if dialect is not None and sqlglot_dialect(dialect.lower()) != bound.sqlglot_dialect:
        raise ValueError("The schema was loaded for another SQL dialect")
    return bound.sqlglot_dialect


def validate(
    sql: str,
    schema: FormalSchema,
    *,
    dialect: str | None = None,
    profile: str | None = None,
    mode: Literal["standard", "strict"] = "standard",
    mysql_catalog: MySQLCatalog | None = None,
) -> ValidationResult:
    """Check SQL statically. Strict mode retains dialect-specific division-risk errors."""
    if mode not in ("strict", "standard"):
        raise ValueError("mode must be 'strict' or 'standard'")
    name, config = _configuration(_schema_dialect(schema, dialect), profile)
    if mysql_catalog is not None:
        if name != "mysql":
            raise ValueError("mysql_catalog requires the MySQL dialect")
        schema = mysql_catalog.attach(schema, config)
    bound = schema.dialect_config
    if bound is not None:
        if profile is None:
            config = bound
        elif bound.sql_mode is not None:
            config = config.with_sql_mode(",".join(bound.sql_mode))
    result = HierarchicalValidator(
        schema, dialect=name, dialect_config=config, execution_only=True
    ).validate_sql(sql)
    if name == "mysql":
        result = check_functions(schema, result, config)
    policy = config.division_risk_policy
    if mode == "strict" or policy == "error":
        return result

    # Project the report only. Repair and history checks use the original diagnostics.
    report = replace(result, errors=[], warnings=list(result.warnings))
    for error in result.errors:
        if error.error_type == "DIVISION_BY_ZERO_RISK" and (
            policy == "warn"
            or (policy == "warn_unless_literal_zero" and not error.context.get("literal_zero"))
        ):
            report.warnings.append(replace(error, level=ErrorLevel.WARNING))
        else:
            report.errors.append(error)
    return report


def _depth(loop, schema, name, config, sql, error):
    validator = HierarchicalValidator(schema, dialect=name, dialect_config=config)
    initial = loop._validate_sql(sql, SQLParser(name), validator)
    errors = initial["errors"]
    if name == "mysql" and not errors:
        from postsqlfix.validation.mysql_functions import confirmed_issue
        from postsqlfix.repair.mysql_typed import confirmed_issues
        from postsqlfix.repair.mysql_row_total import confirmed_issue as row_issue

        if any(w.error_type == "MYSQL_FUNCTION_HINT" for w in initial["warnings"]):
            if issue := confirmed_issue(sql, config, error, error):
                errors = [issue]
        if not errors:
            errors = confirmed_issues(sql, schema, config, error, error)
        if not errors and (issue := row_issue(sql, schema, config, error, error)):
            errors = [issue]
    monitor = TemporalRepairMonitor(initial_sql=sql, initial_errors=errors, dialect=name)
    return max(1, len(monitor._history_keys(errors)))


def _single_select(sql, dialect):
    statements = sqlparse.parse(sql)
    if len(statements) != 1:
        return False
    kind = statements[0].get_type()
    if kind == "SELECT":
        return True
    # sqlparse can classify a CTE named ROLLUP as a clause keyword.
    if dialect != "mysql" or kind != "UNKNOWN" or not sql.lstrip().upper().startswith("WITH"):
        return False
    try:
        query = parse_mysql_query(sql)
    except (ValueError, SqlglotError, RecursionError):
        return False
    return isinstance(query, exp.Select) and query.args.get("with") is not None


def _sqlite_input(raw: str) -> str:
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


def _run(
    sql: str,
    executor: QueryExecutor,
    read_schema: Callable[[], FormalSchema],
    *,
    dialect: str,
    profile: str | None,
    question: str,
    model: str | None,
    max_attempts: int | None,
    seed: int | None = None,
) -> RepairResult:
    if seed is not None and (type(seed) is not int or seed < 0):
        raise ValueError("seed must be a nonnegative integer")
    if max_attempts is not None and (type(max_attempts) is not int or max_attempts < 1):
        raise ValueError("max_attempts must be a positive integer")
    if model is not None and (not isinstance(model, str) or not model.strip()):
        raise ValueError("model must be a non-empty ID or None")
    name, config = _configuration(dialect, profile)
    # This check defines the supported input. The executor enforces database access.
    raw = sql
    if name == "sqlite":
        sql = _sqlite_input(raw)
    if not _single_select(sql, name):
        raise ValueError("Expected one SELECT query, optionally beginning with WITH")

    _, original_error = observe(executor, sql)
    if original_error in (None, EMPTY):
        return RepairResult(sql, "repaired" if raw != sql else "unchanged", original_error == EMPTY)
    if infrastructure(original_error):
        return RepairResult(raw, "unavailable", None)

    schema = read_schema()
    # Import only the session mode. Schema metadata cannot install a repair profile.
    bound = schema.dialect_config
    if name == "mysql" and bound is not None and bound.sql_mode is not None:
        config = config.with_sql_mode(",".join(bound.sql_mode))
    beaver = profile == "beaver"
    client = (BeaverClient if beaver else LLMClient)(
        dialect=name, model=model, seed=seed, max_tokens=1024 if name == "sqlite" else None
    )
    loop = RepairOrchestrator(
        executor,
        name,
        llm_client=client,
        dialect_config=config,
        temperature=1.0 if beaver or name == "sqlite" else None,
        max_candidates_per_state=5,
        k_max=max_attempts,
    )
    context = RepairContext(
        query=question,
        original_sql=sql,
        db_id="current",
        schema=schema,
        dialect=name,
        max_iterations=_depth(loop, schema, name, config, sql, original_error),
        execution_error=original_error,
        prompt_schema=loop._format_schema(schema, compact=True) if beaver else None,
    )
    draft = loop.repair(context).current_sql
    final, error = verified_output(sql, original_error, draft, loop, executor)
    attempts = loop.audit["attempts"]
    counts = (
        (client.prompt_tokens, client.completion_tokens) if client.usage_complete else (None, None)
    )
    if final != sql and error in (None, EMPTY):
        return RepairResult(
            final, "repaired", error == EMPTY, attempts, client.request_count, *counts
        )
    status = "unavailable" if loop.audit.get("stop") == "unavailable" else "unresolved"
    return RepairResult(raw, status, None, attempts, client.request_count, *counts)


def repair_sqlite(
    sql: str,
    database: str | Path,
    *,
    question: str = "",
    model: str | None = None,
    max_attempts: int | None = None,
) -> RepairResult:
    """Try one query on an existing SQLite file opened read-only.

    Executable inputs keep their exact text, including empty results. Model
    calls are disabled unless a model ID is supplied explicitly.
    """
    path = Path(database).resolve(strict=True)
    if not path.is_file():
        raise ValueError("database must be an existing SQLite file")
    with SQLiteExecutor(
        {"database": str(path), "read_only": True, "first_result_only": True}
    ) as db:
        return _run(
            sql,
            db,
            lambda: get_schema(extract_sqlite_schema(str(path))),
            dialect="sqlite",
            profile=None,
            question=question,
            model=model,
            max_attempts=max_attempts,
        )


def repair(
    sql: str,
    *,
    executor: QueryExecutor,
    schema: FormalSchema,
    dialect: str | None = None,
    profile: str | None = None,
    question: str = "",
    model: str | None = None,
    max_attempts: int | None = None,
    seed: int | None = None,
) -> RepairResult:
    """Use a live read-only executor and matching schema supplied by the caller.

    Both the initial query and candidate queries may execute. The caller
    owns the connection lifetime and must enforce privileges and time limits.
    """
    return _run(
        sql,
        executor,
        lambda: schema,
        dialect=_schema_dialect(schema, dialect),
        profile=profile,
        seed=seed,
        question=question,
        model=model,
        max_attempts=max_attempts,
    )
