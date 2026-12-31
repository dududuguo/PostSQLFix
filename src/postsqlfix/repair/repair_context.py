"""Repair context data used by the repair pipeline."""

from dataclasses import dataclass, field
from typing import List, Optional

from postsqlfix.core.cqs import CQS, FormalSchema
from postsqlfix.core.sql_parser import sqlglot_dialect
from postsqlfix.diagnostics.error_model import ValidationError


@dataclass
class RepairContext:
    """State container for iterative SQL repair."""

    query: str
    original_sql: str
    db_id: str
    schema: FormalSchema
    dialect: str = "mysql"
    debug_key: str = ""

    current_sql: str = ""
    current_cqs: Optional[CQS] = None

    validation_errors: List[ValidationError] = field(default_factory=list)
    validation_warnings: List[ValidationError] = field(default_factory=list)
    execution_error: Optional[str] = None

    repair_attempts: List[str] = field(default_factory=list)
    iteration: int = 0
    max_iterations: int = 5

    is_missing_join: bool = False
    missing_join_paths: List[str] = field(default_factory=list)
    prompt_schema: Optional[str] = None
    # Optional previously published result for this exact task, never an accepted state.
    previous_repair: Optional[dict] = field(default=None, repr=False, compare=False)
    # The history and rejection budget belong to the owning monitor. A bare
    # context, even at iteration zero, cannot restore them after a retry.
    _repair_started: bool = field(default=False, init=False, repr=False, compare=False)

    def __post_init__(self):
        self.dialect = sqlglot_dialect(self.dialect)
        if self.current_sql is None or not self.current_sql.strip():
            self.current_sql = self.original_sql

    def add_attempt(self, sql: str):
        """Record a repair attempt."""
        if not sql or not sql.strip():
            return

        self.repair_attempts.append(sql)
        self.current_sql = sql
        self.iteration += 1

    def should_continue(self) -> bool:
        """Return whether another repair iteration should run."""
        has_issues = (
            len(self.validation_errors) > 0
            or self.execution_error is not None
            or self.is_missing_join
        )

        return self.iteration < self.max_iterations and has_issues

    def get_error_summary(self) -> str:
        """Build a compact error summary string."""
        errors = []
        seen_errors = set()

        for error in self.validation_errors:
            error_prompt = error.to_prompt()
            dedup_key = (error.error_type, error.component, error.target or error.message[:50])

            if dedup_key not in seen_errors:
                seen_errors.add(dedup_key)
                errors.append(error_prompt)

        if self.execution_error:
            errors.append(f"Execution Error: {self.execution_error}")

        return "\n".join(errors)
