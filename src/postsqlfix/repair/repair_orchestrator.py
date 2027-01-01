"""修复流程编排器"""

import re
from copy import copy
from functools import lru_cache
from hashlib import sha256
from typing import List, Optional, Set

from postsqlfix.analysis.fk_path_finder import ForeignKeyPathFinder
from postsqlfix.analysis.join_graph import JoinConnectivityAnalyzer
from postsqlfix.analysis.mysql_composite import paired_options
from postsqlfix.analysis.mysql_fields import FieldPlan, field_options
from postsqlfix.analysis.mysql_fields import direct as direct_field
from postsqlfix.analysis.mysql_fields import prompt as field_prompt
from postsqlfix.analysis.mysql_lookup import (
    MENU_WIDTH,
    LookupPlan,
    RebindPlan,
    lookup_plans,
    lookup_prompt,
    render_plan,
    visible_index,
)
from postsqlfix.core.alias_normalizer import AliasNormalizer
from postsqlfix.core.sql_parser import DEPTH_LIMIT, SQLParser
from postsqlfix.diagnostics.error_model import NON_ACTIONABLE_TYPES
from postsqlfix.repair import mysql_metric_stage, source_role
from postsqlfix.repair.cte_repair_strategy import CTERepairStrategy
from postsqlfix.repair.dialect_aware_fixer import DialectAwareFixer
from postsqlfix.repair.direct_role import direct_role
from postsqlfix.repair.evidence import proposal as evidence_proposal
from postsqlfix.repair.feedback import EMPTY, infrastructure, observe, sql_failure
from postsqlfix.repair.fk_choices import FKChoice, fk_choice_prompt, fk_choices
from postsqlfix.repair.fk_choices import retry_active as fk_retry_active
from postsqlfix.repair.fk_choices import retry_examples as fk_retry_examples
from postsqlfix.repair.fk_choices import review_choices as fk_review_choices
from postsqlfix.repair.fk_choices import review_prompt as fk_review_prompt
from postsqlfix.repair.frame import check_frame, lookup_guard
from postsqlfix.repair.interface_order import render_padding, width_plan
from postsqlfix.repair.join_witness import join_witness
from postsqlfix.repair.lift_scope import (
    binding_only_edit,
    is_flat_nested_projection,
    matched_bindings,
)
from postsqlfix.repair.llm_client import LLMClient
from postsqlfix.repair.dialects import adapter_for
from postsqlfix.repair.local_patch import local_patch
from postsqlfix.repair.mysql_canonical import RULES as CANONICAL_RULES
from postsqlfix.repair.mysql_canonical import canonical
from postsqlfix.repair.mysql_hints import (
    binding_hints,
    draft_bindings,
    fk_catalog_fits,
    fk_catalog_view,
    fk_first_draft,
    fk_prompt,
    fresh_options,
    group_instruction,
    guided_bindings,
    new_option_filter,
    retry_bindings,
    retry_prompt,
    scoped_fk_errors,
)
from postsqlfix.repair.name_order import origin_alias
from postsqlfix.repair.offer_window import OfferWindow
from postsqlfix.repair.path_certificate import CERTIFIED_DIALECTS, PathContext, certified_path
from postsqlfix.repair.postgres_hints import fix_postgres_hint
from postsqlfix.repair.postgres_plan import ScopedPlan
from postsqlfix.repair.postgres_runtime import receipt as postgres_receipt
from postsqlfix.repair.repair_context import RepairContext
from postsqlfix.repair.repair_executor import DialectExecutor
from postsqlfix.repair.retry_evidence import RetryEvidence, binding_feedback, monitor_delta
from postsqlfix.repair.scope_owner import scope_owner
from postsqlfix.repair.scoped_group import GroupChoice
from postsqlfix.repair.scoped_group import choices as scoped_group_choices
from postsqlfix.repair.source_extension import proposal as extension_plan
from postsqlfix.repair.splice import previous_drafts
from postsqlfix.repair.splice import propose as splice_proposal
from postsqlfix.repair.table_menu import TableChoice, table_choices, table_projection, table_prompt
from postsqlfix.temporal.identity import ViolationIdentity, block_label, violation_key
from postsqlfix.temporal.repair_monitor import TemporalRepairMonitor
from postsqlfix.validation.mysql_rules import apply_mysql_edits
from postsqlfix.validation.validator import HierarchicalValidator, ValidationError


class RepairOrchestrator:
    """修复流程编排器 - 核心修复逻辑"""

    @property
    def monitor_type(self):
        return TemporalRepairMonitor

    def __init__(
        self,
        sql_executor: Optional[DialectExecutor] = None,
        dialect: str = "sqlite",
        *,
        llm_client: Optional[LLMClient] = None,
        temperature: Optional[float] = None,
        max_candidates_per_state: int = 5,
        dialect_config=None,
        k_max: Optional[int] = None,
    ):
        """
        Args:
            sql_executor: SQL执行器对象 (DialectExecutor实例)
            dialect: SQL方言 ('mysql', 'postgres', 'sqlite')
            max_candidates_per_state: all proposals per accepted SQL state.
            k_max: optional total proposal cap per repair(), including deterministic
                edits, rejected candidates and malformed model responses. If omitted,
                retain the existing iteration and per-state limits.
        """
        if temperature is not None and not 0 <= temperature <= 2:
            raise ValueError("temperature must be in [0, 2]")
        if type(max_candidates_per_state) is not int or max_candidates_per_state < 1:
            raise ValueError("max_candidates_per_state must be a positive integer")
        self.max_candidates_per_state = max_candidates_per_state
        if k_max is not None and (type(k_max) is not int or k_max < 1):
            raise ValueError("k_max must be a positive integer")
        self.k_max = k_max
        self.temperature = temperature
        self.llm_client = llm_client if llm_client is not None else LLMClient(dialect=dialect)
        self.monitor = None
        self._path_context = None
        self._charges = ()
        self._evidence_origin = None
        self.last_verified_execution = None
        self._verified_origin = None
        self._verified_state = None
        self._engine_plan = None
        self._mysql_function_grant = None
        self._execution_failure_sql = None
        self._accepted_states = set()
        self._rejection_source = None
        self._rejections = {}
        self._finished_context = None
        self._finished_state = None
        self.sql_executor = sql_executor

        self.dialect_config = dialect_config
        self.dialect_fixer = DialectAwareFixer(dialect=dialect, dialect_config=dialect_config)

    def _has_budget(self):
        return (self.k_max is None or self.audit["attempts"] < self.k_max) and self.audit[
            "state_attempts"
        ] < self.max_candidates_per_state

    def _record_attempt(self, kind, valid, reason):
        state = self.audit["accepted"]
        attempt = self.audit["state_attempts"] + 1
        self.audit["state_attempts"] = 0 if valid else attempt
        self.audit["attempts"] += 1
        self.audit["accepted" if valid else "rejected"] += 1
        self.audit["events"].append(
            dict(kind=kind, accepted=valid, reason=reason, state=state, attempt=attempt)
        )
        if self._path_context is not None and self._path_context.limits is not None:
            self._charges += ((state, attempt, valid),)

    def _attempt(self, kind, *args, **kwargs):
        if not self._has_budget():
            return False, {"reason": "Repair budget exhausted"}
        valid, details = self._verify_repair_candidate(*args, **kwargs)
        self._record_attempt(kind, valid, details["reason"])
        if getattr(self, "_recovery_inputs", None) is not None:
            sql = args[1] if len(args) > 1 else kwargs.get("candidate_sql")
            source = args[0] if args else kwargs["original_sql"]
            self.audit["events"][-1]["source"] = sha256(source.encode()).hexdigest()
            self._recovery_inputs[len(self.audit["events"]) - 1] = sql
        return valid, details

    @staticmethod
    def _context_state(context):
        """Snapshot the repair inputs and outputs, without copying the catalog."""
        return (
            context.query,
            context.db_id,
            id(context.schema),
            context.dialect,
            context.original_sql,
            context.current_sql,
            context.iteration,
            context.max_iterations,
            tuple(context.repair_attempts),
            context.execution_error,
            repr(context.validation_errors),
            repr(context.validation_warnings),
            context.is_missing_join,
            tuple(context.missing_join_paths),
            context.prompt_schema,
        )

    def _observe_initial(self, context):
        # Capture the receipt owner before invoking external code. In particular,
        # a function grant must never be seeded for a replacement executor.
        executor = self.sql_executor
        source, original = context.current_sql, context.original_sql
        db, schema = context.db_id, context.schema
        _, status = observe(executor, source)
        if (
            executor is not self.sql_executor
            or context.current_sql != source
            or context.original_sql != original
            or context.db_id != db
            or context.schema is not schema
        ):
            context.current_sql, context.original_sql = source, original
            context.db_id, context.schema = db, schema
            return "Malformed executor response: initial observation changed owner"
        return status

    def repair(self, context: RepairContext) -> RepairContext:
        """执行时序感知的修复"""
        if context._repair_started:
            if self._finished_context is context and self._finished_state == self._context_state(
                context
            ):
                return context
            raise ValueError("Cannot resume a repair context without its original monitor state")
        if context.dialect in CERTIFIED_DIALECTS:
            if context.iteration != 0 or context.repair_attempts:
                raise ValueError("A fresh repair requires a context without prior attempts")
            context._repair_started = True
        self._finished_context = self._finished_state = None
        self._path_context = None
        self._charges = ()
        self._recovery_inputs = {} if context.dialect == "mysql" else None
        self._recovery_used = False
        self.last_verified_execution = None
        self._verified_origin = None
        self._verified_state = None
        self._execution_failure_sql = None
        self._engine_plan = None
        self.audit = dict(
            k_max=self.k_max,
            attempts=0,
            accepted=0,
            rejected=0,
            events=[],
            stop=None,
            state_attempts=0,
            per_state=self.max_candidates_per_state,
        )
        self._mysql_function_grant = None
        self._pg_failure = None
        pg_issue = None
        function_issue = None
        report_observed = False
        self._rejection_source = None
        self._rejections.clear()
        parser = SQLParser(context.dialect)
        validator = HierarchicalValidator(
            context.schema, dialect=context.dialect, dialect_config=self.dialect_config
        )
        if context.dialect in CERTIFIED_DIALECTS:
            self._path_context = PathContext.capture(validator, self, context)
        spacing = getattr(validator.dialect_config, "native_call_spacing", frozenset())
        self._accepted_states = {self._sql_state_key(context.current_sql, context.dialect, spacing)}
        if context.should_continue() or (
            context.dialect == "mysql" and context.iteration == 0 and context.max_iterations > 0
        ):
            # The direct API can start without any supplied diagnostics.
            # Initialize V from the SQL, even when the caller supplied [].
            initial_validation = self._validate_sql(context.current_sql, parser, validator)
            context.validation_errors = initial_validation["errors"]
            context.validation_warnings = initial_validation["warnings"]
            # A bare name may resolve to a stored function. Bind a hint only
            # to a fresh receipt for this original SQL, before seeding history.
            if (
                context.dialect == "mysql"
                and not context.validation_errors
                and self.sql_executor
                and context.current_sql == context.original_sql
                and any(w.error_type == "MYSQL_FUNCTION_HINT" for w in context.validation_warnings)
            ):
                from postsqlfix.validation.mysql_functions import confirmed_issue, receipt

                supplied = context.execution_error
                if supplied is None or receipt(supplied):
                    observed = self._observe_initial(context)
                    context.execution_error = observed
                    function_issue = confirmed_issue(
                        context.current_sql,
                        validator.dialect_config,
                        supplied or observed,
                        observed,
                    )
                    if function_issue is not None:
                        context.validation_errors = [function_issue]
                        self.audit["mysql_function"] = dict(
                            name=function_issue.target,
                            errno=function_issue.context["mysql_errno"],
                            site=function_issue.context["function_site"],
                        )
            if (
                context.dialect == "mysql"
                and not context.validation_errors
                and self.sql_executor
                and context.current_sql == context.original_sql
                and context.max_iterations > 0
            ):
                from postsqlfix.repair.mysql_typed import confirmed_issues, possible

                supplied = context.execution_error
                if possible(context.current_sql, validator.dialect_config, supplied):
                    observed = self._observe_initial(context)
                    report_observed = True
                    context.execution_error = observed
                    typed = confirmed_issues(
                        context.current_sql,
                        validator.schema,
                        validator.dialect_config,
                        observed if supplied is None else supplied,
                        observed,
                    )
                    if typed:
                        context.validation_errors = typed
                        function_issue = typed[0]
                        self.audit["typed_input"] = dict(
                            name=function_issue.target,
                            errno=function_issue.context["mysql_errno"],
                            sites=[e.context["function_site"] for e in typed],
                        )
            # Only a static miss on the unmodified input can be seeded from
            # this receipt. An ordinary group diagnostic retains its own scope.
            if (
                context.dialect == "mysql"
                and not context.validation_errors
                and self.sql_executor
                and context.current_sql == context.original_sql
                and context.should_continue()
            ):
                from postsqlfix.repair.mysql_row_total import confirmed_issue, possible

                supplied = context.execution_error
                if possible(context.current_sql, validator.dialect_config, supplied):
                    observed = self._observe_initial(context)
                    report_observed = True
                    context.execution_error = observed
                    issue = confirmed_issue(
                        context.current_sql,
                        context.schema,
                        validator.dialect_config,
                        observed if supplied is None else supplied,
                        observed,
                    )
                    if issue is not None:
                        context.validation_errors = [issue]
        if (
            context.dialect == "postgres"
            and context.iteration < context.max_iterations
            and context.current_sql == context.original_sql
            and not any(e.error_type not in NON_ACTIONABLE_TYPES for e in context.validation_errors)
        ):
            pg_issue = postgres_receipt(
                self.sql_executor,
                context.current_sql,
                context.execution_error,
                validator.dialect_config,
            )
            # A hint is only a proposal until the original fails again on
            # this executor. Give that failure a real first-step identity.
            if not pg_issue and self.sql_executor and sql_failure(context.execution_error):
                fixed, count = fix_postgres_hint(
                    context.current_sql,
                    context.execution_error,
                    context.validation_errors,
                    context.schema,
                )
                if count and fixed != context.current_sql:
                    failure = context.execution_error
                    context.execution_error = self._observe_initial(context)
                    report_observed = True
                    if context.execution_error == failure:
                        self._engine_plan = fixed
            if pg_issue or self._engine_plan:
                context.validation_errors.append(
                    ValidationError(
                        layer="gamma",
                        error_type="POSTGRES_EXECUTION",
                        component="SQL",
                        message="PostgreSQL rejected this statement",
                        target=pg_issue.code if pg_issue else "confirmed_hint",
                    )
                )
        self.monitor = self.monitor_type(
            initial_sql=context.current_sql,
            initial_errors=context.validation_errors,
            dialect=context.dialect,
        )
        self.monitor.record_step(context.iteration, context.current_sql, context.validation_errors)
        self._evidence_origin = (self.monitor, context.query, context.db_id, context.original_sql)
        if self._engine_plan:
            if self._has_budget():
                plan = self._engine_plan
                ok, details = self._attempt(
                    "dialect",
                    context.current_sql,
                    plan,
                    context.validation_errors,
                    parser,
                    validator,
                )
                if ok:
                    self._install_commit(context, plan, details)
            return self._finish(context)
        if pg_issue:
            self._pg_failure = (
                self._verification_state(),
                context.current_sql,
                id(validator.schema),
                pg_issue,
            )
            self._attempt_scoped(context, parser, validator, failure=pg_issue)
            return self._finish(context)
        if any(e.error_type == "ANALYSIS_DEPTH_LIMIT" for e in context.validation_errors):
            self.audit["stop"] = "depth_limit"
            return self._finish(context)
        initial_exec_error = (
            context.execution_error if context.current_sql == context.original_sql else None
        )
        if initial_exec_error is None and self.sql_executor and context.should_continue():
            if not report_observed:
                initial_exec_error = self._observe_initial(context)
            context.execution_error = initial_exec_error
            if initial_exec_error is None:
                self.audit["stop"] = "skipped"
                return self._finish(context)
        if initial_exec_error == EMPTY or infrastructure(initial_exec_error):
            self.audit["stop"] = "skipped" if initial_exec_error == EMPTY else "unavailable"
            return self._finish(context)
        if function_issue is not None:
            plan = apply_mysql_edits(context.current_sql, context.validation_errors)
            if not plan:
                self.audit["stop"] = "function_diagnostic_only"
                return self._finish(context)
            self._mysql_function_grant = (
                self.monitor,
                self.sql_executor,
                context.current_sql,
                plan,
            )
        if not self.monitor._history_keys(context.validation_errors) and initial_exec_error:
            if not sql_failure(initial_exec_error):
                self.audit["stop"] = "unclassified_feedback"
                return self._finish(context)
            self.audit["stop"] = "no_authorized_plan"
            return self._finish(context)
        schema_mismatch_detected = self._detect_schema_mismatch(context, parser)
        if not context.is_missing_join:
            missing_join_paths = self._detect_missing_joins(
                context.current_sql, parser, context.schema
            )
            if missing_join_paths:
                context.is_missing_join = True
                context.missing_join_paths = missing_join_paths

        extension = None
        while self._has_budget() and context.should_continue():
            extension = None
            context.execution_error = None
            # Every commit installs the diagnostics from candidate re-analysis.
            # Reuse that exact snapshot until the next accepted transition.
            recursive_slots = any("recursive_slot" in e.context for e in context.validation_errors)
            fixed_interface = context.dialect == "mysql" and any(
                e.error_type in {"SET_ARITY_MISMATCH", "CTE_COLUMN_ALIAS_MISMATCH"}
                for e in context.validation_errors
            )
            evidence = RetryEvidence(context.current_sql) if context.dialect == "mysql" else None
            if (
                context.dialect == "mysql"
                and self.sql_executor
                and not fixed_interface
                and not recursive_slots
                and self._attempt_canonical(context, parser, validator, evidence)
            ):
                return self._finish(context)
            if (
                context.dialect == "mysql"
                and self.sql_executor
                and not fixed_interface
                and not recursive_slots
                and function_issue is None
                and self._attempt_joint(context, parser, validator, evidence, initial_exec_error)
            ):
                return self._finish(context)
            if not self._has_budget():
                break
            projection_pending = False
            if (
                context.dialect == "mysql"
                and self.sql_executor
                and context.validation_errors
                and getattr(self.dialect_config, "structural_rules", {}).get("close_source_export")
                and all(e.error_type == "COLUMN_NOT_FOUND" for e in context.validation_errors)
            ):
                from postsqlfix.repair.mysql_export import derived_binding

                if any(derived_binding(e) for e in context.validation_errors):
                    projection_pending = self.dialect_config.structural_rules.get(
                        "close_export_path"
                    )
                    if self._attempt_closing_plan(context, parser, validator, source_only=True):
                        return self._finish(context)
                    if not self._has_budget():
                        break
            if (
                function_issue is None
                and context.validation_errors
                and not recursive_slots
                and not fixed_interface
            ):
                # Resolve a known physical qualifier first. Reanalyze after
                # commit; column-only guesses must use the resulting scope.
                local = (
                    origin_alias(context.current_sql, context.validation_errors, context.schema)
                    if context.dialect == "mysql"
                    else None
                )
                if not local:
                    language = adapter_for(context.dialect, self.dialect_config)
                    local = language.propose(context, self.sql_executor)
                if not local:
                    local = local_patch(
                        context.current_sql,
                        context.validation_errors,
                        context.schema,
                        context.dialect,
                    )
                if (
                    not local
                    and context.dialect == "mysql"
                    and self.sql_executor
                    and getattr(self.dialect_config, "structural_rules", {}).get("fk_plan_recovery")
                ):
                    from postsqlfix.repair.fk_continuation import continuation

                    local = continuation(
                        context.current_sql, context.validation_errors, context.schema, self.monitor
                    )
                # Preserve explicit role selection on clients with a choice menu.
                # Their rejected SQL can still witness a particular owner.
                if (
                    local
                    and local.action == "qualifier"
                    and getattr(type(self.llm_client), "structured_choices", False)
                ):
                    local = None
                if (
                    not local
                    and context.dialect == "mysql"
                    and getattr(type(self.llm_client), "direct_roles", False)
                ):
                    local = direct_role(
                        context.current_sql, context.validation_errors, context.schema
                    )
                    if not local:
                        local = scope_owner(
                            context.current_sql, context.validation_errors, context.schema
                        )
                    if not local:
                        local = join_witness(context)
                    if not local and self.sql_executor and len(context.validation_errors) == 1:
                        local = direct_field(
                            field_options(
                                context.current_sql,
                                context.validation_errors,
                                context.schema,
                                allow_single=True,
                            )
                        )
                if (
                    not local
                    and context.dialect == "mysql"
                    and self.sql_executor
                    and len(context.validation_errors) == 1
                    and context.validation_errors[0].error_type == "COLUMN_NOT_FOUND_NEEDS_JOIN"
                    and getattr(context.schema, "lookup_confirmations", ())
                    and self._attempt_closing_plan(
                        context, parser, validator, confirmation=evidence
                    )
                ):
                    return self._finish(context)
                if self._attempt_local(local, context, parser, validator, evidence):
                    initial_exec_error = None
                    continue
                if context.dialect == "mysql" and context.previous_repair and self._has_budget():
                    chain = previous_drafts(context)
                    if chain and self._attempt_splice(
                        context, parser, validator, chain, "history", evidence=evidence
                    ):
                        initial_exec_error = None
                        continue
                if not local and context.dialect == "mysql" and self._has_budget():
                    patch = evidence_proposal(context, self.sql_executor)
                    if self._attempt_local(patch, context, parser, validator, evidence):
                        initial_exec_error = None
                        continue
                auto_fixed = self._verified_auto_fix(
                    self._auto_fix_case_errors, context, parser, validator
                )
                if auto_fixed > 0:
                    initial_exec_error = None
                    continue

            # A pending width repair already has both producer diagnostics.
            # Avoid executing a known malformed intermediate UNION. The
            # initial observation and terminal execution remain mandatory.
            pending_width = (
                width_plan(context.current_sql, context.validation_errors)
                if fixed_interface and context.iteration > 0 and not recursive_slots
                else None
            )
            if initial_exec_error is not None:
                context.execution_error = initial_exec_error
            elif (
                self.sql_executor
                and not recursive_slots
                and not pending_width
                and not any(e.error_type == "PARSE_ERROR" for e in context.validation_errors)
            ):
                # Capture the owner before observing a committed intermediate.
                group_tip = (
                    context.dialect == "mysql"
                    and len(self.monitor.steps) > 1
                    and any(
                        e.error_type == "COLUMN_NOT_FOUND"
                        for e in self.monitor.steps[-2].error_objects
                    )
                    and len(context.validation_errors) == 1
                    and context.validation_errors[0].error_type == "GROUP_BY_INCONSISTENCY"
                    and getattr(self.dialect_config, "structural_rules", {}).get(
                        "follow_group_diagnostics"
                    )
                )
                guard_receipt = group_tip or (
                    context.dialect == "mysql"
                    and bool(getattr(context.schema, "source_extensions", ()))
                    and any(
                        e.error_type in ("COLUMN_NOT_FOUND", "COLUMN_NOT_FOUND_NEEDS_JOIN")
                        for e in context.validation_errors
                    )
                )
                if guard_receipt:
                    origin = self._verification_state()
                    inputs = self._context_state(context)
                _, status = observe(self.sql_executor, context.current_sql)
                if guard_receipt and (
                    origin != self._verification_state()
                    or inputs != self._context_state(context)
                    or not self.monitor.current_diagnostics(context.validation_errors)
                ):
                    self.audit["stop"] = "stale_state"
                    break
                context.execution_error = status
                if infrastructure(status):
                    self.audit["stop"] = "unavailable"
                    break
                if group_tip:
                    from postsqlfix.repair.mysql_group_feedback import continue_group

                    if self._verified_auto_fix(
                        lambda p: continue_group(p, self.dialect_config), context, parser, validator
                    ):
                        continue
                    if not self._has_budget():
                        break
            initial_exec_error = None
            if len(self.monitor.steps) == 1 and sql_failure(context.execution_error):
                self._execution_failure_sql = context.current_sql
            if context.dialect in ["postgres", "postgresql"]:
                pg_auto_fixed = self._verified_auto_fix(
                    self._auto_fix_postgres_execution_errors, context, parser, validator
                )
                if pg_auto_fixed > 0:
                    continue
                if self._attempt_scoped(context, parser, validator):
                    return self._finish(context)

            direct_dialect_fix = self._has_budget() and self._try_direct_dialect_fix(context)
            if direct_dialect_fix:
                is_valid, validation_details = self._attempt(
                    "dialect",
                    original_sql=context.current_sql,
                    candidate_sql=direct_dialect_fix,
                    original_errors=context.validation_errors,
                    parser=parser,
                    validator=validator,
                    skip_structure_check=True,
                )
                if is_valid:
                    self._install_commit(context, direct_dialect_fix, validation_details)
                    continue
                if evidence:
                    evidence.reject(direct_dialect_fix, validation_details)
            if function_issue is not None:
                # Rejection of the sole authorized edit cannot widen its scope.
                self.audit["stop"] = "function_edit_rejected"
                return self._finish(context)
            if context.iteration > 0:
                missing_join_paths = self._detect_missing_joins(
                    context.current_sql, parser, context.schema
                )

                if missing_join_paths:
                    if not context.is_missing_join:
                        context.is_missing_join = True
                    context.missing_join_paths = missing_join_paths
                    # Alternative paths guide the proposal; their number is not a violation count.
                else:
                    context.is_missing_join = False
                    context.missing_join_paths = []
            liveness_status = self.monitor.check_liveness()
            self.monitor.check_invariant()
            if liveness_status.get("looping") and not context.validation_errors:
                break

            if liveness_status.get("looping") and context.validation_errors:
                self.monitor.liveness_termination_count += 1
                break

            actionable_errors = [
                e for e in context.validation_errors if e.error_type not in NON_ACTIONABLE_TYPES
            ]

            if self._is_execution_success(context.execution_error) and len(actionable_errors) == 0:
                if context.validation_errors:
                    self._report_non_blocking_diagnostics(
                        context.validation_errors,
                        prefix="[INFO] Execution succeeded with non-blocking diagnostics",
                    )
                    context.validation_warnings.extend(context.validation_errors)
                    context.validation_errors = []
                context.is_missing_join = False
                context.missing_join_paths = []
                return self._finish(context)

            if (
                context.dialect == "mysql"
                and actionable_errors
                and all(e.context.get("diagnostic_only") for e in actionable_errors)
            ):
                # The only admissible span edit, if present, was tried above.
                self.audit["stop"] = "no_authorized_plan"
                break
            strategic_prompt = self._current_guidance(context)
            max_retries = self.max_candidates_per_state
            retry_count = 0
            repair_applied = False
            previous_failure_reason = None  # Track why previous attempt failed
            # These gates only admit a slot/header/padding edit. Offering
            # a lookup now consumes a retry on an impossible transition.
            remaining_plans = (
                [] if fixed_interface or recursive_slots else lookup_plans(
                    actionable_errors,
                    limit=None,
                    guard=lookup_guard(context.current_sql, actionable_errors, context.schema),
                )
            )
            if (
                context.dialect == "mysql"
                and self.sql_executor
                and not remaining_plans
                and all(e.error_type == "COLUMN_NOT_FOUND" for e in actionable_errors)
                and not fixed_interface
                and not recursive_slots
                and getattr(context.schema, "source_extensions", ())
            ):
                extension = extension_plan(
                    context.current_sql,
                    self.monitor.steps[-1].error_objects,
                    context.schema,
                    self.dialect_config,
                )
                if extension and extension.automatic:
                    if self._attempt_extension(extension, context, parser, validator, evidence):
                        return self._finish(context)
                    extension = None
                    if not self._has_budget():
                        break
            # A failed local edit is already in RetryEvidence. Only remove
            # that image, not every alternative for the same reference.
            uniform_options = []
            extracted = set()
            # Rejected drafts belong to one committed snapshot only.
            drafts = []
            local_retry = False
            use_choice = bool(remaining_plans) and callable(
                getattr(type(self.llm_client), "choose_lookup", None)
            )
            # Offer an in-role spelling menu before requesting
            # a whole query. NONE still leaves the free-form fallback open.
            if (
                not remaining_plans
                and evidence
                and not fixed_interface
                and not recursive_slots
                and getattr(type(self.llm_client), "structured_choices", False)
                and callable(getattr(type(self.llm_client), "choose_lookup", None))
            ):
                remaining_plans = guided_bindings(
                    context.current_sql,
                    actionable_errors,
                    context.schema,
                    new_option_filter(evidence.rejected_sql, self._proposal_key),
                    spelling_only=True,
                )
                if (
                    not remaining_plans
                    and any(e.error_type == "TABLE_NOT_FOUND" for e in actionable_errors)
                    and self._compact_table_prompt(context)
                ):
                    # A checked source choice can avoid a full draft. NONE still spends one trial.
                    remaining_plans = self._source_menu(
                        context,
                        actionable_errors,
                        parser,
                        validator,
                        new_option_filter(evidence.rejected_sql, self._proposal_key),
                        fields=False,
                    )
                local_retry = use_choice = bool(remaining_plans)
            opened_menu = local_retry
            after_abstention = False
            declined_fk = False
            pair_available = (
                context.dialect == "mysql"
                and evidence is not None
                and bool(getattr(context.schema, "composite_lookups", ()))
                and not fixed_interface
                and not recursive_slots
                and not remaining_plans
                and getattr(type(self.llm_client), "structured_choices", False)
                and callable(getattr(type(self.llm_client), "choose_lookup", None))
            )

            while self._has_budget() and retry_count < max_retries and not repair_applied:
                # A computed or multi-source projection can compete with a
                # smaller local binding. Give it only a remaining final slot.
                if projection_pending and self._remaining_trials() == 1:
                    if self._attempt_closing_plan(
                        context, parser, validator, source_only=True, last_projection=True
                    ):
                        return self._finish(context)
                    if not self._has_budget():
                        break
                if remaining_plans and not local_retry and evidence and evidence.rejected_sql:
                    remaining_plans = fresh_options(
                        context.current_sql,
                        remaining_plans,
                        evidence.rejected_sql,
                        self._proposal_key,
                    )
                    if not remaining_plans:
                        self.audit["stop"] = "plans_exhausted"
                        break
                # A rejection changes the available budget even when an
                # invalid letter leaves both the SQL and the queue intact.
                if retry_count and local_retry and use_choice and evidence and remaining_plans:
                    head = remaining_plans[0]
                    if isinstance(head, FKChoice) and self._offer_window(context).last:
                        remaining_plans = (
                            self._recover_fk(context, remaining_plans, evidence.rejected_sql)
                            or remaining_plans
                        )
                    elif isinstance(head, (TableChoice, FieldPlan)):
                        remaining_plans = self._source_menu(
                            context,
                            actionable_errors,
                            parser,
                            validator,
                            new_option_filter(evidence.rejected_sql, self._proposal_key),
                            fields=isinstance(head, FieldPlan),
                        )
                        if not remaining_plans:
                            self.audit["stop"] = "plans_exhausted"
                            break
                if (
                    retry_count == 1
                    and not opened_menu
                    and not use_choice
                    and not fixed_interface
                    and not recursive_slots
                    and context.dialect == "mysql"
                    and getattr(type(self.llm_client), "structured_choices", False)
                    and callable(getattr(type(self.llm_client), "choose_lookup", None))
                ):
                    keep = new_option_filter(evidence.rejected_sql, self._proposal_key)
                    remaining_plans = (
                        uniform_options
                        or fk_choices(context.current_sql, actionable_errors, context.schema, keep)
                        or retry_bindings(
                            context.current_sql, actionable_errors, context.schema, keep
                        )
                        or guided_bindings(
                            context.current_sql, actionable_errors, context.schema, keep
                        )
                    )
                    remaining_plans = (
                        self._recover_fk(context, remaining_plans, evidence.rejected_sql)
                        or remaining_plans
                    )
                    local_retry = use_choice = bool(remaining_plans)
                # Preserve the delayed menu for states without an early choice.
                if (
                    retry_count == 3
                    and not opened_menu
                    and not use_choice
                    and not fixed_interface
                    and not recursive_slots
                    and evidence
                    and context.dialect == "mysql"
                    and getattr(type(self.llm_client), "structured_choices", False)
                    and callable(getattr(type(self.llm_client), "choose_lookup", None))
                ):
                    sources = self._source_menu(
                        context,
                        actionable_errors,
                        parser,
                        validator,
                        new_option_filter(evidence.rejected_sql, self._proposal_key),
                        fields=False,
                    )
                    if sources:
                        remaining_plans = sources
                        opened_menu = local_retry = use_choice = True
                # Do not displace an early successful retry or an existing menu.
                if pair_available and use_choice:
                    pair_available = False
                if pair_available and retry_count > 0 and retry_count == max_retries - 1:
                    pair_available = False
                    remaining_plans = paired_options(
                        context.current_sql,
                        actionable_errors,
                        context.schema,
                        new_option_filter(evidence.rejected_sql, self._proposal_key),
                    )
                    local_retry = use_choice = bool(remaining_plans)
                if (
                    retry_count >= 4
                    and retry_count == max_retries - 1
                    and evidence
                    and not (use_choice or opened_menu or fixed_interface or recursive_slots)
                    and getattr(context.schema, "field_lookups", ())
                    and getattr(type(self.llm_client), "structured_choices", False)
                    and callable(getattr(type(self.llm_client), "choose_lookup", None))
                ):
                    remaining_plans = self._source_menu(
                        context,
                        actionable_errors,
                        parser,
                        validator,
                        new_option_filter(evidence.rejected_sql, self._proposal_key),
                    )
                    local_retry = use_choice = bool(remaining_plans)
                # FinalMenu.run: preserve the fourth draft and any queued fifth
                # choice. The fallback after an explicit stop uses the same budget.
                if (
                    self.audit["state_attempts"] == 4
                    and self.max_candidates_per_state == 5
                    and context.dialect == "mysql"
                    and not recursive_slots
                    and not fixed_interface
                    and self.sql_executor
                ):
                    if (
                        not extension
                        and context.schema.source_extensions
                        and (
                            any(e.error_type == "MYSQL_GROUP_INPUT" for e in actionable_errors)
                            or (
                                context.schema.foreign_keys
                                and all(
                                    e.error_type == "COLUMN_NOT_FOUND_NEEDS_JOIN"
                                    for e in actionable_errors
                                )
                            )
                        )
                    ):
                        # FK and joint grouping alternatives leave early
                        # proposals and queued choices in their original slots.
                        extension = extension_plan(
                            context.current_sql,
                            self.monitor.steps[-1].error_objects,
                            context.schema,
                            self.dialect_config,
                        )
                    if not use_choice and extension:
                        if self._attempt_extension(extension, context, parser, validator, evidence):
                            return self._finish(context)
                        extension = None
                    elif (
                        not use_choice
                        and getattr(context.schema, "scoped_measures", ())
                        and actionable_errors
                        and all(e.error_type == "COLUMN_NOT_FOUND" for e in actionable_errors)
                        and self._attempt_closing_plan(context, parser, validator, joint_only=True)
                    ):
                        return self._finish(context)
                    if not self._has_budget():
                        break
                feedback = (
                    evidence.prompt(previous_failure_reason)
                    if evidence
                    else previous_failure_reason
                )
                # Reserve.choices: keep the tail for the next round. Check
                # letters against exactly the options displayed this round.
                visible_plans = remaining_plans[:MENU_WIDTH]
                export_origin = None
                if use_choice:
                    ballot = None
                    if (
                        extension
                        and not isinstance(visible_plans[0], TableChoice)
                        and (local_retry or all(isinstance(p, LookupPlan) for p in visible_plans))
                    ):
                        ballot = self._last_ballot(
                            extension,
                            context,
                            parser,
                            validator,
                            len(visible_plans),
                            context.execution_error,
                        )
                    count = len(visible_plans) + int(ballot is not None)
                    prompt = ""
                    if feedback:
                        prompt += f"\n{feedback}\nUse the letters in the current list only."
                    if strategic_prompt:
                        prompt += "\n" + strategic_prompt
                    if isinstance(visible_plans[0], FieldPlan):
                        prompt += "\n" + field_prompt(
                            context.current_sql, context.query, visible_plans
                        )
                    elif isinstance(visible_plans[0], TableChoice):
                        prompt += "\n" + table_prompt(
                            context.current_sql, context.query, visible_plans
                        )
                    elif isinstance(visible_plans[0], FKChoice):
                        prompt += "\n" + fk_choice_prompt(
                            context.current_sql, context.query, visible_plans
                        )
                    elif local_retry and not isinstance(visible_plans[0], LookupPlan):
                        if (
                            context.dialect == "mysql"
                            and self.sql_executor
                            and getattr(self.dialect_config, "structural_rules", {}).get(
                                "retry_selected_export"
                            )
                            and all(e.context.get("scope_path") for e in actionable_errors)
                        ):
                            export_origin = (
                                self._verification_state(),
                                self._context_state(context),
                                self.audit["attempts"] + 1,
                            )
                        prompt += "\n" + retry_prompt(
                            context.current_sql,
                            context.query,
                            visible_plans,
                            context.schema,
                            **({"alternative": True} if ballot else {}),
                        )
                    else:
                        prompt += "\n" + lookup_prompt(
                            visible_plans, context.current_sql, context.query
                        )
                    if ballot:
                        # Keep the local queue and edit authority unchanged.
                        prompt += extension.last_option(len(visible_plans))
                    options = (
                        {"option_count": count}
                        if getattr(type(self.llm_client), "structured_choices", False)
                        else {}
                    )
                    choice = self.llm_client.choose_lookup(
                        prompt, self.temperature if self.temperature is not None else 0.1, **options
                    )
                    if ballot and type(choice) is int and choice == count:
                        self._take_last(ballot, context, parser, validator)
                        return self._finish(context)
                    if choice is None:
                        previous_failure_reason = (
                            "Invalid response. Return one listed letter or NONE."
                        )
                        self._record_attempt("lookup", False, previous_failure_reason)
                        retry_count += 1
                        continue
                    if local_retry and type(choice) is int and choice == 0:
                        self._record_attempt("lookup", False, "no local option selected")
                        declined_fk = declined_fk or isinstance(visible_plans[0], FKChoice)
                        if after_abstention:
                            self.audit["stop"] = "abstained"
                            break
                        retry_count += 1
                        local_retry = use_choice = False
                        remaining_plans = []
                        previous_failure_reason = (
                            "No menu edit was selected. Return complete SQL or give up."
                        )
                        continue
                    index = visible_index(visible_plans, choice)
                    if index is None:
                        self.audit["stop"] = (
                            "abstained" if type(choice) is int and choice == 0 else "invalid_choice"
                        )
                        self._record_attempt("lookup", False, self.audit["stop"])
                        break
                    selected_plan = remaining_plans.pop(index)
                    try:
                        if (
                            isinstance(selected_plan, FKChoice)
                            and context.dialect == "mysql"
                            and getattr(self.dialect_config, "structural_rules", {}).get(
                                "fk_plan_recovery"
                            )
                        ):
                            from postsqlfix.repair.fk_continuation import materialize

                            fixed_sql = materialize(
                                context.current_sql,
                                selected_plan,
                                context.validation_errors,
                                context.schema,
                            )
                        else:
                            fixed_sql = (
                                selected_plan.sql
                                if isinstance(selected_plan, (FKChoice, TableChoice, FieldPlan))
                                else render_plan(context.current_sql, selected_plan)
                            )
                    except (IndexError, KeyError, StopIteration):
                        # A stale block, alias or source span is a rejected option.
                        # It must consume the same budget as any other proposal.
                        if context.dialect != "mysql":
                            raise
                        fixed_sql = None
                else:
                    fixed_sql = self._call_llm_repair_with_temporal_guidance(
                        context,
                        strategic_prompt,
                        schema_mismatch=schema_mismatch_detected,
                        missing_join=context.is_missing_join,
                        retry_count=retry_count,
                        previous_failure_reason=feedback,
                        rejected_sql=evidence.rejected_sql if evidence else (),
                        lookup_menu=visible_plans if evidence and visible_plans else None,
                        declined_fk=declined_fk,
                    )

                kind = "lookup" if use_choice else "llm"
                if not isinstance(fixed_sql, str) or not fixed_sql.strip():
                    previous_failure_reason = (
                        "That option no longer matches the current query block."
                        if use_choice
                        else "No complete SQL returned. Return only the complete query."
                    )
                    self._record_attempt(kind, False, previous_failure_reason)
                    retry_count += 1
                    if local_retry and not remaining_plans and not after_abstention:
                        local_retry = use_choice = False
                    if use_choice and not remaining_plans:
                        self.audit["stop"] = "plans_exhausted"
                        break
                    continue
                if fixed_sql.strip().lower() in {"give up", "give up."}:
                    self._record_attempt(kind, False, "abstained")
                    if (
                        drafts
                        and self._has_budget()
                        and self._attempt_splice(
                            context, parser, validator, drafts, "fallback", extracted
                        )
                    ):
                        repair_applied = True
                        break
                    # A declined full rewrite need not rule out a single
                    # in-scope edit. Never reopen a declined menu or a
                    # protected interface; the first response stays charged.
                    if (
                        (
                            retry_count == 0
                            or any(e.error_type == "TABLE_NOT_FOUND" for e in actionable_errors)
                            or getattr(context.schema, "field_lookups", ())
                        )
                        and not use_choice
                        and not opened_menu
                        and not fixed_interface
                        and not recursive_slots
                        and self._has_budget()
                        and context.dialect == "mysql"
                        and evidence
                        and getattr(type(self.llm_client), "structured_choices", False)
                        and callable(getattr(type(self.llm_client), "choose_lookup", None))
                    ):
                        keep = new_option_filter(evidence.rejected_sql, self._proposal_key)
                        remaining_plans = (
                            retry_bindings(
                                context.current_sql, actionable_errors, context.schema, keep
                            )
                            if retry_count == 0
                            else []
                        )
                        if retry_count == 0 and len(remaining_plans) < 20:
                            remaining_plans.extend(
                                guided_bindings(
                                    context.current_sql, actionable_errors, context.schema, keep
                                )[: 20 - len(remaining_plans)]
                            )
                        if not remaining_plans:
                            remaining_plans = self._source_menu(
                                context, actionable_errors, parser, validator, keep
                            )
                        if not remaining_plans and retry_count == 0:
                            remaining_plans = self._recover_fk(context, [], evidence.rejected_sql)
                        if remaining_plans:
                            retry_count += 1
                            after_abstention = local_retry = use_choice = True
                            previous_failure_reason = (
                                "Choose only a listed FK option supported by the question."
                                if isinstance(remaining_plans[0], FKChoice)
                                else "Choose a source only if it fits the requested entity."
                                if isinstance(remaining_plans[0], (TableChoice, FieldPlan))
                                else "Only one binding is needed now. The system applies its listed edit. "
                                "Ignore unrelated errors. Choose NONE if every option changes the requested role."
                            )
                            continue
                    if pair_available and retry_count + 1 < max_retries and self._has_budget():
                        pair_available = False
                        remaining_plans = paired_options(
                            context.current_sql,
                            actionable_errors,
                            context.schema,
                            new_option_filter(evidence.rejected_sql, self._proposal_key),
                        )
                        if remaining_plans:
                            retry_count += 1
                            after_abstention = local_retry = use_choice = True
                            previous_failure_reason = (
                                "Use both keys only if the question supports this relationship."
                            )
                            continue
                    self.audit["stop"] = "abstained"
                    break
                needs_join = any(
                    err.error_type in ["COLUMN_NOT_FOUND_NEEDS_JOIN", "MISSING_JOIN_PATH"]
                    or err.fix_action in ["ADD_JOIN", "ADD"]
                    for err in context.validation_errors
                )
                needs_replace = any(
                    err.error_type in ["TABLE_NOT_IN_FROM"] or err.fix_action in ["REPLACE"]
                    for err in context.validation_errors
                )
                needs_restructure = any(
                    err.error_type in ["NESTED_AGGREGATE_FUNCTION"]
                    for err in context.validation_errors
                )
                needs_manual_fix = any(
                    err.fix_action == "MANUAL_FIX" for err in context.validation_errors
                )
                paired_choice = use_choice and local_retry and isinstance(selected_plan, LookupPlan)
                field_choice = use_choice and isinstance(selected_plan, FieldPlan)
                skip_structure = (
                    field_choice
                    or paired_choice
                    or schema_mismatch_detected
                    or context.is_missing_join
                    or needs_join
                    or needs_replace
                    or needs_restructure
                    or needs_manual_fix
                )

                if context.dialect == "mysql" and getattr(
                    self.dialect_config, "structural_rules", {}
                ).get("preserve_set_order"):
                    from postsqlfix.repair.mysql_set_order import seal

                    fixed_sql = seal(context.current_sql, fixed_sql, actionable_errors)
                group_origin = (
                    self._verification_state()
                    if context.dialect == "mysql"
                    and getattr(self.dialect_config, "structural_rules", {}).get(
                        "follow_group_diagnostics"
                    )
                    else None
                )
                is_valid, validation_details = self._attempt(
                    kind,
                    original_sql=context.current_sql,
                    candidate_sql=fixed_sql,
                    original_errors=context.validation_errors,
                    parser=parser,
                    validator=validator,
                    skip_structure_check=skip_structure,
                )

                if use_choice:
                    self.audit["events"][-1].update(
                        proposal=(
                            "field_lookup"
                            if field_choice
                            else "table_retry"
                            if isinstance(selected_plan, TableChoice)
                            else "fk_retry"
                            if isinstance(selected_plan, FKChoice)
                            else "paired_lookup"
                            if paired_choice
                            else "local_retry"
                            if local_retry
                            else type(selected_plan).__name__
                        ),
                        block=selected_plan.block,
                        reference=selected_plan.reference,
                        replacement=selected_plan.column,
                        options=count,
                    )
                    if after_abstention:
                        self.audit["events"][-1]["after_abstention"] = True
                group_error = validation_details.get("execution_error")
                if (
                    not is_valid
                    and group_origin is not None
                    and self._has_budget()
                    and validation_details.get("probe_group_site")
                    and fixed_sql not in extracted
                ):
                    extracted.add(fixed_sql)
                    group_error = self._probe_group_failure(
                        context,
                        validator,
                        group_origin,
                        fixed_sql,
                        validation_details["probe_group_site"],
                    )
                if not is_valid and group_origin is not None and group_error and self._has_budget():
                    group_result = self._try_group_feedback(
                        context,
                        parser,
                        validator,
                        group_origin,
                        fixed_sql,
                        group_error,
                        skip_structure,
                        extracted,
                        validation_details.get("probe_group_site"),
                    )
                    if group_result is not None:
                        fixed_sql, validation_details = group_result
                        is_valid = True
                if is_valid:
                    self._install_commit(context, fixed_sql, validation_details)
                    # Apply any dialect follow-up through the next iteration's
                    # normal path, once, with diagnostics for the new SQL.
                    repair_applied = True
                else:
                    previous_failure_reason = validation_details["reason"]
                    if validation_details.get("pg_failure") and self._attempt_scoped(
                        context, parser, validator, failure=validation_details["pg_failure"]
                    ):
                        return self._finish(context)
                    if (
                        context.dialect == "postgres"
                        and fixed_sql not in extracted
                        and self._has_budget()
                        and not validation_details.get("execution_error")
                    ):
                        extracted.add(fixed_sql)
                        if self._attempt_scoped(context, parser, validator, hint=fixed_sql):
                            return self._finish(context)
                    if evidence and not use_choice:
                        drafts.append(fixed_sql)
                    if evidence and retry_count + 1 < max_retries and self._has_budget():
                        evidence.reject(fixed_sql, validation_details)
                        # A correct local rebind can make a consumer lose its
                        # input name. Charge the AS repair as a separate trial.
                        if (
                            context.dialect == "mysql"
                            and self.sql_executor
                            and validation_details.get("ledger_rejection")
                            and actionable_errors
                            and all(
                                e.error_type == "COLUMN_NOT_FOUND" and e.context.get("scope_path")
                                for e in actionable_errors
                            )
                            and getattr(self.dialect_config, "structural_rules", {}).get(
                                "close_binding_export"
                            )
                            and self._attempt_closing_plan(
                                context,
                                parser,
                                validator,
                                rebound=fixed_sql,
                                seen=extracted,
                                selected=(selected_plan, export_origin, evidence)
                                if export_origin
                                else None,
                            )
                        ):
                            repair_applied = True
                            break
                        if self.audit["stop"] == "unavailable":
                            break
                        # A rejected draft is evidence only. Reconstruct one edit on the
                        # source and charge another attempt, including on rejection.
                        if not use_choice and (
                            validation_details.get("changes")
                            or previous_failure_reason.startswith("Candidate does not strictly")
                        ):
                            patch = local_patch(
                                context.current_sql,
                                context.validation_errors,
                                context.schema,
                                context.dialect,
                                fixed_sql,
                            )
                            if (
                                patch
                                and patch.sql not in extracted
                                and self._proposal_key(patch.sql, context.dialect)
                                != self._proposal_key(fixed_sql, context.dialect)
                            ):
                                extracted.add(patch.sql)
                                if self._attempt_local(patch, context, parser, validator, evidence):
                                    repair_applied = True
                                    break
                    if (
                        not use_choice
                        and context.dialect == "mysql"
                        and validation_details.get("changes")
                        and self._has_budget()
                        and retry_count + 1 < max_retries
                    ):
                        uniform_options = draft_bindings(
                            context.current_sql,
                            fixed_sql,
                            actionable_errors,
                            context.schema,
                            True,
                            new_option_filter(evidence.rejected_sql, self._proposal_key),
                        )
                        if uniform_options:
                            previous_failure_reason = (
                                "The draft changed protected SQL or used inconsistent bindings. "
                                "Use one replacement at every occurrence in that block of the original query. "
                                "Keep all other expressions unchanged."
                            )
                    if (
                        not use_choice
                        and previous_failure_reason.startswith("Candidate repeats")
                        and not evidence
                    ):
                        previous_failure_reason += (
                            " The failing reference is still present. Compare its qualifier and column "
                            "with the catalog for this block. Reformatting cannot fix a binding."
                        )
                    if not use_choice and evidence and validation_details.get("diagnostics"):
                        previous_failure_reason = (
                            "Reduce the count without reviving a resolved error."
                        )
                    elif not use_choice and validation_details.get("diagnostics"):
                        previous_failure_reason += (
                            "\nRejected draft (not applied):\n"
                            + fixed_sql[:3600]
                            + "\nDiagnostics on that draft:\n"
                            + validation_details["diagnostics"]
                            + "\nCorrect these issues while preserving all unaffected parts of the original SQL."
                        )
                    if local_retry and not remaining_plans and not after_abstention:
                        local_retry = use_choice = False
                    if use_choice and not remaining_plans:
                        self.audit["stop"] = "plans_exhausted"
                        break

                    retry_count += 1

            if not repair_applied:
                break  # 跳出主循环，不再继续尝试

        if (
            context.dialect == "mysql"
            and self.sql_executor
            and self.dialect_config
            and self.audit["stop"] in ("abstained", "no_authorized_plan", "plans_exhausted")
            and self._has_budget()
            and context.iteration < context.max_iterations
            and self.last_verified_execution is None
        ):
            self._attempt_closing_plan(context, parser, validator, extension=extension)
            if self._has_budget() and self.last_verified_execution is None:
                # Keep the normal JOIN menu intact. A second route may use
                # different profiled keys only after the first route stops.
                if (
                    extension is None
                    and getattr(context.schema, "source_extensions", ())
                    and (
                        any(e.error_type == "MYSQL_GROUP_INPUT" for e in context.validation_errors)
                        or (
                            self.audit["stop"] in ("abstained", "plans_exhausted")
                            and any(
                                e.error_type == "COLUMN_NOT_FOUND_NEEDS_JOIN"
                                for e in context.validation_errors
                            )
                        )
                    )
                ):
                    extension = extension_plan(
                        context.current_sql,
                        self.monitor.steps[-1].error_objects,
                        context.schema,
                        self.dialect_config,
                    )
                if extension:
                    self._attempt_extension(extension, context, parser, validator, evidence)
        return self._finish(context)

    def _compact_table_prompt(self, context):
        if (
            context.dialect != "mysql"
            or not context.schema
            or not getattr(self.dialect_config, "structural_rules", {}).get(
                "compact_missing_table_prompt"
            )
            or (
                context.prompt_schema
                and context.prompt_schema != self._format_schema(context.schema, compact=True)
            )
        ):
            return None
        view = table_projection(context.current_sql, context.schema)
        # Preserve the original prompt and queue when every column is relevant.
        if not view or all(
            len(cols) == len(context.schema.columns.get(t, ())) for t, cols in view.items()
        ):
            return None
        lines = [
            "All tables. Only column names mentioned in the SQL are shown. "
            "Empty parentheses mean no matching names."
        ]
        lines.extend(f"{t} ({', '.join(cols)})" for t, cols in view.items())
        return "\n".join(lines)

    def _offer_window(self, context):
        return OfferWindow(
            max(0, context.max_iterations - context.iteration),
            None if self.k_max is None else max(0, self.k_max - self.audit["attempts"]),
            max(0, self.max_candidates_per_state - self.audit["state_attempts"]),
        )

    def _source_menu(self, context, errors, parser, validator, keep, *, fields=True):
        window = self._offer_window(context)
        tip = self.monitor.steps[-1]
        if (
            not window.open
            or context.current_sql != tip.sql
            or not self.monitor.current_diagnostics(errors)
        ):
            return []
        # Physical source substitutions never transport a lifted binding.
        # assess increments a scalar regression counter on rejection. Do not
        # count screening as an attempt or mutate the live monitor.
        preview = copy(self.monitor)
        aliases = preview.candidate_lift_bindings([], ())
        if aliases is None:
            return []
        before = [e for e in tip.error_objects if e.error_type not in NON_ACTIONABLE_TYPES]

        def eligible(sql, *, field=False):
            if self._proposal_key(sql, "mysql") in self._accepted_states:
                return False
            after = [
                e
                for e in self._validate_sql(sql, parser, validator)["errors"]
                if e.error_type not in NON_ACTIONABLE_TYPES
            ]
            if any(e.error_type in {"PARSE_ERROR", "ANALYSIS_DEPTH_LIMIT"} for e in after):
                return False
            _, remaining, reason = preview.assess(
                before,
                after,
                aliases,
                execution_failure=self._execution_failure_sql == context.current_sql,
            )
            if not window.fits(not reason, len(remaining)):
                return False
            # table_choices already screens its frame before this callback.
            if field and check_frame(
                tip.sql,
                sql,
                "mysql",
                before,
                allow_restructure=True,
                certified_lift=False,
                terminal=not remaining,
                schema=context.schema,
                mysql_config=self.dialect_config,
            ):
                return False
            return keep(sql)

        # Filter before the letter limit. A failed preview must not consume
        # a slot or reserve the candidate for another rule.
        profile = getattr(self.dialect_config, "structural_rules", {}).get(
            "profile_table_candidates", False
        )
        plans = table_choices(tip.sql, before, context.schema, eligible, profiled=profile)
        if plans or not fields:
            return plans
        options = field_options(tip.sql, before, context.schema)
        if not options:
            return []
        from postsqlfix.repair.mysql_close import final_plans

        if paired_options(tip.sql, before, context.schema) or final_plans(
            tip.sql, before, context.schema, self.dialect_config
        ):
            return []
        result = []
        for plan in options:
            if eligible(plan.sql, field=True):
                result.append(plan)
                if len(result) == 8:
                    break
        return result

    def _probe_group_failure(self, context, validator, origin, draft, site):
        """Read a grouping receipt for a rejected binding. Never commit the draft."""
        from postsqlfix.repair.mysql_group_feedback import UnionProbe, direct_union, matches_site

        if (
            not self.sql_executor
            or not self._has_budget()
            or self._verification_state() != origin
            or context.iteration >= context.max_iterations
            or context.schema is not validator.schema
        ):
            return None
        tip = self.monitor.steps[-1]
        if isinstance(site, UnionProbe) and direct_union(draft, site) is None:
            return None
        if (
            tip.sql != context.current_sql
            or not self.monitor.current_diagnostics(context.validation_errors)
            or check_frame(
                tip.sql,
                draft,
                "mysql",
                tip.error_objects,
                allow_restructure=False,
                certified_lift=False,
                terminal=True,
                schema=validator.schema,
                mysql_config=self.dialect_config,
            )
        ):
            return None
        inputs = self._context_state(context)
        _, error = observe(self.sql_executor, draft, candidate=True)
        if (
            self._verification_state() == origin
            and self._context_state(context) == inputs
            and matches_site(site, error, validator.schema)
        ):
            return error

    def _try_group_feedback(
        self, context, parser, validator, origin, failed, error, mode, seen, site=None
    ):
        """Follow actual 1055/1140 receipts on an otherwise eligible binding."""
        from postsqlfix.repair.mysql_group_feedback import GroupRetry, UnionProbe, rebuild

        diagnostics = ()
        # Even when both arms fail, every draft is charged to the same
        # committed state. No failed candidate is ever installed.
        while (
            self._has_budget()
            and context.iteration < context.max_iterations
            and self._verification_state() == origin
            and self.sql_executor
            and error
            and not infrastructure(error)
            and error not in diagnostics
        ):
            diagnostics += (error,)
            witness = GroupRetry(
                failed, diagnostics, site if isinstance(site, UnionProbe) else None
            )
            candidate = rebuild(witness, validator.schema, self.dialect_config)
            if not candidate or candidate in seen or self._verification_state() != origin:
                break
            seen.add(candidate)
            self._group_receipt = (origin, witness)
            try:
                ok, details = self._attempt(
                    "auto",
                    context.current_sql,
                    candidate,
                    self.monitor.steps[-1].error_objects,
                    parser,
                    validator,
                    skip_structure_check=mode,
                    closing=witness,
                )
            finally:
                self._group_receipt = None
            self.audit["events"][-1].update(
                proposal="group_feedback",
                options=1,
                previous_stop="group_diagnostic",
                observations=len(diagnostics),
            )
            if ok:
                return candidate, details
            error = details.get("execution_error")
        return None

    def _last_ballot(self, plan, context, parser, validator, count, error):
        """Keep every queued lookup. Only append at the last remaining trial."""
        if (
            self.audit["state_attempts"] != 4
            or self.max_candidates_per_state != 5
            or not 0 < count < MENU_WIDTH
            or not self._has_budget()
            or plan.automatic
            or not getattr(type(self.llm_client), "structured_choices", False)
            or not (context.query or "").strip()
            or context.schema is not validator.schema
            or not self.sql_executor
            or self.monitor.steps[-1].sql != context.current_sql
        ):
            return None

        def stamp():
            return (
                self._verification_state(),
                self._context_state(context),
                context.schema.source_extensions,
                self.audit["attempts"],
            )

        # The loop observes every eligible intermediate before proposing.
        # A missing error here cannot authorize another probe or an edit.
        if not plan.confirms(error):
            return None
        origin = stamp()
        if any(
            e.error_type not in NON_ACTIONABLE_TYPES
            for e in self._validate_sql(plan.sql, parser, validator)["errors"]
        ):
            return None
        return (plan, count, *origin) if origin == stamp() else None

    def _take_last(self, ballot, context, parser, validator):
        before = self.audit["attempts"]
        self._attempt_extension(ballot[0], context, parser, validator, None, ballot=ballot)
        # Even an invalidated selection is one invocation on this state.
        if before == self.audit["attempts"]:
            if not self._has_budget():
                return False
            self._record_attempt("lookup", False, "stale_state")
        self.audit["events"][-1].update(
            proposal="source_extension", options=ballot[1] + 1, combined=True
        )
        return self.last_verified_execution is not None

    def _attempt_extension(self, plan, context, parser, validator, evidence, *, ballot=None):
        """One all-or-nothing source projection. A decline uses a normal trial."""
        tip = self.monitor.steps[-1]
        sql = context.current_sql
        if (
            not self._has_budget()
            or tip.sql != sql
            or context.schema is not validator.schema
            or not self.monitor.current_diagnostics(context.validation_errors)
        ):
            return False
        if plan != extension_plan(sql, tip.error_objects, context.schema, self.dialect_config):
            return False
        if not plan.automatic and (
            not (context.query or "").strip()
            or not getattr(type(self.llm_client), "structured_choices", False)
            or not callable(getattr(type(self.llm_client), "choose_lookup", None))
        ):
            return False
        if any(
            e.error_type not in NON_ACTIONABLE_TYPES
            for e in self._validate_sql(plan.sql, parser, validator)["errors"]
        ):
            return False

        def stamp():
            return (
                self._verification_state(),
                self._context_state(context),
                context.schema.source_extensions,
                self.audit["attempts"],
            )

        origin = stamp()
        if ballot and (ballot[0] != plan or ballot[2:] != origin):
            self.audit["stop"] = "stale_state"
            return True
        _, error = observe(self.sql_executor, sql)
        if origin != stamp():
            self.audit["stop"] = "stale_state"
            return True
        if infrastructure(error):
            self.audit["stop"] = "unavailable"
            return True
        if self._is_execution_success(error):
            self.audit["stop"] = "skipped"
            return True
        if not plan.confirms(error):
            return False
        mode = "auto" if plan.automatic else "lookup"
        if not plan.automatic and ballot is None:
            temperature = self.temperature if self.temperature is not None else 0.1
            if callable(getattr(type(self.llm_client), "choose_field", None)):
                choice = self.llm_client.choose_field(
                    plan.binary_prompt(context.query), temperature
                )
            else:
                choice = self.llm_client.choose_lookup(
                    plan.prompt(sql, context.query), temperature, option_count=1
                )
            if origin != stamp() or not self._has_budget():
                self.audit["stop"] = "stale_state"
                return True
            if type(choice) is not int or choice != 1:
                reason = "abstained" if type(choice) is int and choice == 0 else "invalid_choice"
                self._record_attempt(mode, False, reason)
                self.audit["events"][-1].update(proposal="source_extension", options=1)
                return False

        self._role_grant = (origin[0], sql, plan.sql, id(validator.schema), "source_extension")
        try:
            ok, details = self._attempt(
                mode,
                sql,
                plan.sql,
                tip.error_objects,
                parser,
                validator,
                skip_structure_check=True,
                closing="source_extension",
            )
        finally:
            self._role_grant = None
        self.audit["events"][-1].update(
            proposal="source_extension",
            options=1,
            fields=[
                (i, alias, r.field, getattr(r.dimension, "target", r.dimension.source))
                for i, alias, r in plan.slots
            ],
        )
        if plan.mixed:
            self.audit["events"][-1]["group_keys"] = list(plan.group.keys) if plan.group else []
        if ok:
            self._install_commit(context, plan.sql, details)
            self.audit["stop"] = "success"
        elif evidence is not None:
            evidence.reject(plan.sql, details)
        return ok

    def _attempt_scoped(self, context, parser, validator, *, hint=None, failure=None):
        if not self.sql_executor or not self._has_budget() or not self.monitor.steps:
            return False
        step = self.monitor.steps[-1]
        if (
            step.sql != context.current_sql
            or not self.monitor.current_diagnostics(context.validation_errors)
            or self._evidence_origin
            != (self.monitor, context.query, context.db_id, context.original_sql)
        ):
            return False
        plan = ScopedPlan(context.query, hint, failure)
        out = plan.rebuild(step.sql, step.error_objects, validator.schema, validator.dialect_config)
        if not out or any(
            e.error_type not in NON_ACTIONABLE_TYPES
            for e in self._validate_sql(out, parser, validator)["errors"]
        ):
            return False
        self._role_grant = (self._verification_state(), step.sql, out, id(validator.schema), plan)
        try:
            ok, details = self._attempt(
                "scoped",
                step.sql,
                out,
                step.error_objects,
                parser,
                validator,
                skip_structure_check=True,
                closing=plan,
            )
        finally:
            self._role_grant = None
        if not ok and failure is None and details.get("pg_failure"):
            return self._attempt_scoped(context, parser, validator, failure=details["pg_failure"])
        if ok:
            self._install_commit(context, out, details)
            self.audit["stop"] = "success"
        return ok

    def _attempt_canonical(self, context, parser, validator, evidence):
        from postsqlfix.repair.mysql_close import engine_confirms, final_plans

        step = self.monitor.steps[-1]
        errors = step.error_objects
        kinds = {e.error_type for e in errors if e.error_type not in NON_ACTIONABLE_TYPES}
        metric = bool(kinds) and kinds <= mysql_metric_stage.KINDS
        if not metric and (len(kinds) != 1 or not kinds.issubset(CANONICAL_RULES.values())):
            return False
        kind = "MYSQL_NESTED_AGGREGATE" if len(kinds) > 1 else next(iter(kinds))
        sql = context.current_sql
        if (
            not self._has_budget()
            or step.sql != sql
            or not self.monitor.current_diagnostics(context.validation_errors)
            or not getattr(self.dialect_config, "structural_rules", {}).get("canonical_mysql")
            or (
                kind == "MYSQL_WINDOW_DISTINCT"
                and final_plans(sql, errors, context.schema, self.dialect_config)
            )
        ):
            return False
        plan = canonical(sql, kind, self.dialect_config, errors=errors, schema=context.schema)
        if not plan:
            return False
        rule, out = plan
        if any(
            e.error_type not in NON_ACTIONABLE_TYPES
            for e in self._validate_sql(out, parser, validator)["errors"]
        ):
            return False
        origin = self._verification_state()
        _, error = observe(self.sql_executor, sql)
        if (
            infrastructure(error)
            or not engine_confirms(error, errors)
            or origin != self._verification_state()
            or context.current_sql != sql
            or not self._has_budget()
        ):
            return False
        self._role_grant = (origin, sql, out, id(validator.schema), rule)
        try:
            ok, details = self._attempt(
                "auto", sql, out, errors, parser, validator, skip_structure_check=True, closing=rule
            )
        finally:
            self._role_grant = None
        self.audit["events"][-1]["proposal"] = rule
        if ok:
            self._install_commit(context, out, details)
            self.audit["stop"] = "success"
        elif evidence is not None:
            evidence.reject(out, details)
        return ok

    def _attempt_joint(self, context, parser, validator, evidence, supplied):
        from postsqlfix.repair.mysql_joint import compose, eligible

        tip = self.monitor.steps[-1]
        sql = context.current_sql
        errors = tip.error_objects
        if (
            not self._has_budget()
            or tip.sql != sql
            or context.schema is not validator.schema
            or not eligible(sql, errors, self.dialect_config)
            or not self.monitor.current_diagnostics(context.validation_errors)
            or self.monitor.carried_bindings(errors)
        ):
            return False

        # A private preview must not consume a public attempt, call the
        # executor or change the committed diagnostics or retired identities.
        def stamp():
            return self._verification_state(), self._context_state(context), self.audit["attempts"]

        origin = stamp()
        # A supplied diagnostic is enough for a private preview, but
        # never enough for a grant. Do not probe unrelated single edits.
        plan = None
        if supplied is not None:
            plan = compose(sql, errors, validator.schema, self.dialect_config, supplied)
            if not plan or origin != stamp():
                return False
        _, error = observe(self.sql_executor, sql)
        if (
            not error
            or infrastructure(error)
            or error == EMPTY
            or origin != stamp()
            or supplied is not None
            and error != supplied
        ):
            return False
        if plan is None:
            plan = compose(sql, errors, validator.schema, self.dialect_config, error)
        if not plan or origin != stamp() or not self._has_budget():
            return False
        self._joint_grant = (origin[0], sql, plan.sql, id(validator.schema), plan)
        try:
            ok, details = self._attempt(
                "auto",
                sql,
                plan.sql,
                errors,
                parser,
                validator,
                skip_structure_check=True,
                closing=plan,
            )
        finally:
            self._joint_grant = None
        self.audit["events"][-1].update(
            proposal="joint_properties",
            families=list(plan.families),
            previews=[list(row) for row in plan.previews],
        )
        if ok:
            self._install_commit(context, plan.sql, details)
            self.audit["stop"] = "success"
        elif evidence is not None:
            evidence.reject(plan.sql, details)
        return ok

    def _remaining_trials(self):
        left = self.max_candidates_per_state - self.audit["state_attempts"]
        return left if self.k_max is None else min(left, self.k_max - self.audit["attempts"])

    def _attempt_selected_export(
        self, context, parser, validator, plan, draft, origin, seen, evidence
    ):
        """Retry the selected column with its producer's output name restored."""
        from postsqlfix.repair.mysql_close import engine_confirms
        from postsqlfix.repair.mysql_export import retry_export

        if (
            not self._has_budget()
            or context.schema is not validator.schema
            or self.audit["stop"] is not None
            or origin
            != (self._verification_state(), self._context_state(context), self.audit["attempts"])
        ):
            return False
        tip = self.monitor.steps[-1]
        if (
            tip.sql != context.current_sql
            or not engine_confirms(context.execution_error, tip.error_objects)
            or not self.monitor.current_diagnostics(context.validation_errors)
        ):
            return False
        sql = retry_export(tip.sql, draft, plan, tip.error_objects, validator.schema)
        if not sql or sql in seen or sql in evidence.rejected_sql:
            return False
        seen.add(sql)
        self._role_grant = (origin[0], tip.sql, sql, id(validator.schema), plan)
        try:
            ok, details = self._attempt(
                "auto", tip.sql, sql, tip.error_objects, parser, validator, projection=plan
            )
        finally:
            self._role_grant = None
        self.audit["events"][-1].update(
            proposal="selected_export",
            block=plan.block,
            reference=plan.reference,
            replacement=plan.column,
        )
        if ok:
            self._install_commit(context, sql, details)
        elif infrastructure(details.get("execution_error")):
            # The attempt was charged. A transport failure cannot guide another edit.
            if self._has_budget():
                self.audit["stop"] = "unavailable"
        else:
            evidence.reject(sql, details)
        return ok

    def _attempt_closing_plan(
        self,
        context,
        parser,
        validator,
        *,
        rebound=None,
        seen=None,
        selected=None,
        source_only=False,
        joint_only=False,
        extension=None,
        last_projection=False,
        confirmation=None,
    ):
        """Keep terminal plans first. Only an uncovered rebind can fall back to a local retry."""
        from postsqlfix.repair.mysql_close import (
            choice_prompt,
            engine_confirms,
            final_plans,
            scalar_followup,
        )

        if (
            not self._has_budget()
            or context.iteration >= context.max_iterations
            or self.last_verified_execution is not None
        ):
            return
        sql = context.current_sql
        step = self.monitor.steps[-1]
        if step.sql != sql or not self.monitor.current_diagnostics(context.validation_errors):
            return
        confirm_lookup = confirmation is not None
        if confirm_lookup:
            from postsqlfix.repair.confirmed_lookup import proposal

            p = proposal(sql, step.error_objects, context.schema)
            if (
                not p
                or context.schema is not validator.schema
                or any(
                    e.error_type not in NON_ACTIONABLE_TYPES
                    for e in self._validate_sql(p.sql, parser, validator)["errors"]
                )
            ):
                return
            plans = (p,)
        else:
            plans = final_plans(sql, step.error_objects, context.schema, self.dialect_config)
        if selected is not None and rebound is not None and not plans:
            plan, origin, feedback = selected
            return self._attempt_selected_export(
                context, parser, validator, plan, rebound, origin, seen, feedback
            )
        substitute = False
        if (
            not source_only
            and not plans
            and rebound is None
            and (context.query or "").strip()
            and getattr(type(self.llm_client), "structured_choices", False)
            and callable(getattr(type(self.llm_client), "choose_lookup", None))
        ):
            plans = source_role.terminal_offers(
                sql, step.error_objects, context.schema
            ) or scoped_group_choices(sql, step.error_objects, context.schema, self.dialect_config)
            substitute = bool(plans)

        def outside_phase(plan):
            if plan.rule != "expose_path":
                return last_projection or source_only != (plan.rule == "expose_source")
            from postsqlfix.repair.mysql_projection_path import due

            phase = "next" if last_projection else "initial" if source_only else "stopped"
            return (
                rebound is not None
                or joint_only
                or (
                    phase == "stopped"
                    and self.audit["stop"]
                    not in ("abstained", "no_authorized_plan", "plans_exhausted")
                )
                or not due(not plan.deferred, phase, self._remaining_trials())
            )

        if not plans or outside_phase(plans[0]):
            return
        forwarded = plans[0].rule == "expose_path"
        if joint_only and plans[0].rule != "joint_aggregate":
            return
        if rebound is not None:
            from postsqlfix.repair.mysql_export import selected_export

            match = selected_export(sql, rebound, plans)
            if match is None or seen is None or match.sql in seen:
                return
            plans = (match,)
            seen.add(match.sql)
        elif plans[0].export:
            return  # No witness for the requested binding.
        origin = self._verification_state()
        inputs = self._context_state(context)
        attempts = self.audit["attempts"]
        _, error = observe(self.sql_executor, sql)
        if (
            infrastructure(error)
            or not engine_confirms(error, step.error_objects)
            or origin != self._verification_state()
            or inputs != self._context_state(context)
            or attempts != self.audit["attempts"]
        ):
            return
        previous = "rejected_rebind" if rebound is not None else self.audit["stop"]
        if forwarded or confirm_lookup:
            from postsqlfix.repair.mysql_projection_path import engine_matches

            if not engine_matches(error, step.error_objects, context.schema):
                return
            if confirm_lookup and proposal(sql, step.error_objects, context.schema) != plans[0]:
                return
        if substitute:
            plans = tuple(
                p
                for p in plans
                if (
                    p.confirmed(error)
                    if isinstance(p, GroupChoice)
                    else source_role.confirms(error, p)
                )
                and not any(
                    e.error_type not in NON_ACTIONABLE_TYPES
                    for e in self._validate_sql(p.sql, parser, validator)["errors"]
                )
            )
            if len(plans) == 0:
                return
        if substitute or len(plans) > 1:
            if (
                len(plans) > 26
                or (not substitute and not all(p.lookup for p in plans))
                or not getattr(type(self.llm_client), "structured_choices", False)
                or not callable(getattr(type(self.llm_client), "choose_lookup", None))
            ):
                return
            binary_group = (
                len(plans) == 1
                and isinstance(plans[0], GroupChoice)
                and callable(getattr(type(self.llm_client), "choose_group", None))
            )
            if binary_group:
                prompt = plans[0].binary_prompt(context.query)
            elif isinstance(plans[0], GroupChoice):
                prompt = plans[0].prompt(sql, context.query)
            else:
                prompt = (
                    source_role.prompt(plans, sql, context.query)
                    if substitute
                    else choice_prompt(plans, sql, context.query)
                )
            ballot = None
            if extension and all(p.rule == "profiled_lookup" for p in plans):
                ballot = self._last_ballot(extension, context, parser, validator, len(plans), error)
                if ballot:
                    prompt += extension.last_option(len(plans))
                    plans = (*plans, extension)
            if binary_group:
                index = self.llm_client.choose_group(prompt)
            else:
                index = self.llm_client.choose_lookup(
                    prompt,
                    self.temperature if self.temperature is not None else 0.1,
                    option_count=len(plans),
                )
            stale = (
                origin != self._verification_state()
                or inputs != self._context_state(context)
                or attempts != self.audit["attempts"]
            )
            if type(index) is not int or not 1 <= index <= len(plans) or stale:
                if not self._has_budget():
                    return
                reason = (
                    "stale_state"
                    if stale
                    else "abstained"
                    if type(index) is int and index == 0
                    else "invalid_choice"
                )
                self._record_attempt("lookup", False, reason)
                self.audit["events"][-1].update(
                    proposal=plans[0].rule, options=len(plans), previous_stop=previous
                )
                return
            if ballot and index == len(plans):
                return self._take_last(ballot, context, parser, validator)
            plan, kind = plans[index - 1], "lookup"
        else:
            plan, kind = plans[0], "auto"
        grant = (
            substitute
            or forwarded
            or confirm_lookup
            or plan.rule in {"rank_frame", "qualify_filter", "window_input", "row_total"}
        )
        if grant:
            self._role_grant = (origin, sql, plan.sql, id(validator.schema), plan.rule)
        try:
            ok, details = self._attempt(
                kind,
                sql,
                plan.sql,
                step.error_objects,
                parser,
                validator,
                skip_structure_check=substitute or plan.lookup is not None,
                closing=plan.rule,
            )
        finally:
            if grant:
                self._role_grant = None
        self.audit["events"][-1].update(
            proposal=plan.rule, options=len(plans), previous_stop=previous
        )
        if confirm_lookup and not ok:
            confirmation.reject(plan.sql, details)
        # The intermediate above was refused by MySQL, hence uncommitted.
        # Rebuild both edits on the original tip and charge another attempt.
        problem = details.get("execution_error", "")
        if (
            not ok
            and plan.export
            and self._has_budget()
            and origin == self._verification_state()
            and isinstance(problem, str)
            and not infrastructure(problem)
            and problem.removeprefix("Error executing SQL:").strip().split()[:1] == ["1242"]
        ):
            follow = scalar_followup(plan, validator.schema, self.dialect_config)
            if follow is not None and follow.sql not in seen:
                seen.add(follow.sql)
                plan = follow
                ok, details = self._attempt(
                    "auto",
                    sql,
                    plan.sql,
                    step.error_objects,
                    parser,
                    validator,
                    skip_structure_check=True,
                    closing=plan.rule,
                )
                self.audit["events"][-1].update(
                    proposal=plan.rule, options=1, previous_stop="scalar_cardinality"
                )
        if ok:
            self._install_commit(context, plan.sql, details)
            self.audit["stop"] = "success"
        return ok

    def recover_failed(self, context, *, max_extra=5):
        """Optional, once-only post-failure search. Never mutate the published path."""
        from postsqlfix.repair.bounded_recovery import Recovery

        if (
            context.dialect != "mysql"
            or self._finished_context is not context
            or self._finished_state != self._context_state(context)
            or self._recovery_used
            or self.monitor.initial_sql != context.original_sql
        ):
            raise ValueError("Recovery requires this loop's unchanged, unconsumed failed session")
        if (
            not self.sql_executor
            or self.last_verified_execution is not None
            or not self.monitor._history_keys(self.monitor.steps[-1].error_objects)
            or not self.audit["accepted"]
        ):
            return dict(status="ineligible")
        search = Recovery(
            context.schema,
            self.sql_executor,
            dialect_config=self.dialect_config,
            per_state=self.max_candidates_per_state,
            max_extra=max_extra,
            k_max=self.k_max,
            max_iterations=context.max_iterations,
        )
        self._recovery_used = True
        _, err = observe(self.sql_executor, context.original_sql)
        events = [
            dict(e, sql=self._recovery_inputs.get(i)) for i, e in enumerate(self.audit["events"])
        ]
        audit = dict(
            self.audit,
            events=events,
            published=False,
            partial_sql=context.current_sql,
            initial_keys=len(self.monitor._history_keys(self.monitor.steps[0].error_objects, {})),
        )
        return search.run(
            dict(
                base=context.original_sql,
                base_error=err,
                db=context.db_id,
                question=context.query,
                postsqlfix=context.original_sql,
                postsqlfix_error=err,
                repair_audit=audit,
            )
        )

    def _current_guidance(self, context):
        """Use accepted actions instead of obsolete diagnostics as model instructions."""
        last = next((e for e in reversed(self.audit["events"]) if e["accepted"]), None)
        if (
            last
            and last.get("proposal") == "splice"
            and self.monitor.steps[-1].sql == context.current_sql
        ):
            return (
                "Use the current SQL. Keep the accepted edits: "
                + last["replacement"][:500]
                + ". Fix only the remaining diagnostics. Do not restore rejected draft changes."
            )
        if (
            last
            and last.get("proposal")
            in {
                "fk_endpoint",
                "profile_endpoint",
                "prior_endpoint",
                "export_endpoint",
                "spelling",
                "qualifier",
                "scope_owner",
                "shared_owner",
                "origin_alias",
                "certified_redirect",
                "extract_binding",
                "extract_qualifier",
                "extract_group",
            }
            and self.monitor.steps
            and self.monitor.steps[-1].sql == context.current_sql
        ):
            if last["proposal"] == "extract_group":
                edit = f"GROUP BY already includes {last['replacement']}"
            elif last["proposal"] in {"scope_owner", "shared_owner", "origin_alias"}:
                edit = f"qualifier repaired. Keep the references now bound to {last['replacement']}"
            else:
                edit = f"{last['replacement']} is already in place"
            return (
                f"Accepted in block {last['block'] + 1}: {edit}. "
                "Start from the current SQL. Preserve this correction and address only the remaining issue."
            )
        if context.dialect == "mysql" and self.monitor.resolved:
            return (
                "Keep the repairs already in the current SQL. Do not restore earlier invalid names "
                "or change clauses outside the current edit."
            )
        return self.monitor.get_strategic_prompt()

    @staticmethod
    def _install_commit(context, sql, details):
        """All accepted proposals advance exactly one state, regardless of proposer."""
        context.add_attempt(sql)
        context.validation_errors = details["new_errors_list"]
        context.validation_warnings = details["new_warnings_list"]
        context.execution_error = None
        context.current_cqs = None
        context.is_missing_join = False
        context.missing_join_paths = []

    def _finish(self, context):
        hits = self.audit["budget_hits"] = dict(
            total=self.k_max is not None and self.audit["attempts"] >= self.k_max,
            state=self.audit["state_attempts"] >= self.max_candidates_per_state,
            iteration=context.iteration >= context.max_iterations,
        )
        if not self.audit["stop"]:
            if not context.validation_errors and self._is_execution_success(
                context.execution_error
            ):
                self.audit["stop"] = "success" if self.audit["accepted"] else "skipped"
            elif hits["total"]:
                self.audit["stop"] = "k_max"
            elif hits["state"]:
                self.audit["stop"] = "state_limit"
            elif hits["iteration"]:
                self.audit["stop"] = "iteration_limit"
            else:
                self.audit["stop"] = "stalled"
        if self.audit["stop"] in ("k_max", "iteration_limit", "state_limit"):
            self.monitor.liveness_termination_count += 1
        if not self.monitor.steps or self.monitor.steps[-1].sql != context.current_sql:
            raise RuntimeError("Repair context diverged from the last verified SQL state")
        if context.dialect in CERTIFIED_DIALECTS:
            self._finished_state = self._context_state(context)
            self._finished_context = context
            # 'stop' records why the loop ended, including analysis-only
            # sessions. This separate verdict concerns the terminal receipt.
            if self._path_context is not None:
                self.audit["certificate"] = self._terminal_verdict(context)
        return context

    def _terminal_verdict(self, context):
        if self.audit["stop"] != "success":
            return "incomplete"
        proof = self.last_verified_execution
        if proof is None and self.sql_executor is None:
            return "static_only"
        if (
            not isinstance(proof, tuple)
            or len(proof) != 2
            or proof[0] != context.current_sql
            or proof[1] not in (None, EMPTY)
            or self.sql_executor is None
            or self._verified_state != (self._verification_state(), proof)
            or not certified_path(self)
        ):
            return "unverified"
        return "empty" if proof[1] == EMPTY else "rows"

    def _attempt_splice(self, context, parser, validator, drafts, origin, seen=(), evidence=None):
        if (
            not self._has_budget()
            or not self.monitor.steps
            or self.monitor.steps[-1].sql != context.current_sql
        ):
            return False
        plan = splice_proposal(
            context.current_sql, self.monitor.steps[-1].error_objects, context.schema, drafts
        )
        if not plan or plan.sql in seen or (origin == "fallback" and plan.exact):
            return False
        valid, details = self._attempt(
            "auto", context.current_sql, plan.sql, context.validation_errors, parser, validator
        )
        names = list(
            dict.fromkeys(
                ".".join(w.new[1:])
                for op in plan.operations
                for w in op.writes
                if w.new and w.new[0] == "ref"
            )
        )
        self.audit["events"][-1].update(
            proposal="splice",
            origin=origin,
            drafts=plan.drafts,
            exact_net=plan.exact,
            operators=[op.family for op in plan.operations],
            writes=sum(len(op.writes) for op in plan.operations),
            replacement=", ".join(names),
        )
        if valid:
            self._install_commit(context, plan.sql, details)
        elif evidence is not None:
            evidence.reject(plan.sql, details)
        return valid

    def _attempt_local(self, patch, context, parser, validator, evidence=None):
        if not patch or patch.source != context.current_sql or not self._has_budget():
            return False
        valid, details = self._attempt(
            "auto",
            context.current_sql,
            patch.sql,
            context.validation_errors,
            parser,
            validator,
            **(
                {"skip_structure_check": True}
                if isinstance(patch, FieldPlan) or getattr(patch, "adds_sources", False)
                else {}
            ),
        )
        self.audit["events"][-1].update(
            proposal=patch.action,
            block=patch.block,
            reference=patch.reference,
            replacement=patch.replacement,
        )
        if valid:
            self._install_commit(context, patch.sql, details)
        elif evidence is not None:
            evidence.reject(patch.sql, details)
        return valid

    def _verified_auto_fix(self, propose, context, parser, validator):
        if not self._has_budget():
            return 0
        proposal = copy(context)
        changed = propose(proposal)
        if not changed:
            return 0
        valid, details = self._attempt(
            "auto",
            context.current_sql,
            proposal.current_sql,
            context.validation_errors,
            parser,
            validator,
        )
        if not valid:
            if (
                context.dialect == "postgres"
                and details.get("changes")
                and self._attempt_scoped(context, parser, validator, hint=proposal.current_sql)
            ):
                return 1
            return 0
        self._install_commit(context, proposal.current_sql, details)
        return changed

    def _validate_sql(self, sql: str, parser: SQLParser, validator: HierarchicalValidator) -> dict:
        """验证SQL"""
        cqs, parse_error = parser.parse(sql)
        if parse_error == DEPTH_LIMIT:
            return {"errors": validator.depth_limit().errors, "warnings": []}

        if parse_error:
            parse_error_obj = ValidationError(
                layer="alpha",
                error_type="PARSE_ERROR",
                message=parse_error,
                component="SQLParser",
            )
            return {
                "errors": [parse_error_obj],  # 返回对象列表
                "warnings": [],
            }
        result = validator.validate_parsed(cqs, sql)
        for issue in result.errors:
            if issue.layer == "dialect":
                if parser.dialect == "postgres":
                    issue.context["dialect_rule"] = issue.error_type
                issue.error_type = "DIALECT_ISSUE"
                issue.fix_action = issue.suggestion

        return {"errors": result.errors, "warnings": result.warnings}

    @staticmethod
    def _is_execution_success(exec_error: Optional[str]) -> bool:
        """Treat empty results as execution success for repair termination."""
        return exec_error is None or exec_error == "No result returned"

    @staticmethod
    def _report_non_blocking_diagnostics(errors: List[ValidationError], prefix: str) -> None:
        if not errors:
            return

    _build_error_signature = staticmethod(violation_key)
    _extract_dialect_issue_identity = staticmethod(
        ViolationIdentity._extract_dialect_issue_identity
    )

    def _detect_missing_joins(self, sql: str, parser: SQLParser, schema) -> Optional[List[str]]:
        """检测缺失的JOIN路径"""
        cqs, error = parser.parse(sql)
        if error or not cqs:
            return None
        cqs = AliasNormalizer.normalize(cqs)
        analyzer = JoinConnectivityAnalyzer(schema)
        missing_paths = analyzer.detect_missing_joins(cqs)

        if not missing_paths:
            return None
        path_finder = ForeignKeyPathFinder(schema)
        join_sqls = []

        for path in missing_paths[:3]:  # 最多3条路径
            join_sql = path_finder.generate_join_sql(path, cqs.tables)
            if join_sql:
                join_sqls.append(join_sql)

        return join_sqls if join_sqls else None

    def _try_direct_dialect_fix(self, context: RepairContext) -> Optional[str]:
        if context.dialect == "mysql":
            from postsqlfix.validation.mysql_cte import header_candidate, qualifier_candidate

            candidate = qualifier_candidate(context.current_sql, context.validation_errors)
            if candidate:
                return candidate
            plan = width_plan(context.current_sql, context.validation_errors)
            if plan:
                return render_padding(context.current_sql, context.validation_errors, plan)
            candidate = header_candidate(context.current_sql, context.validation_errors)
            if candidate:
                return candidate
            rewritten = apply_mysql_edits(context.current_sql, context.validation_errors)
            if rewritten:
                return rewritten
            from postsqlfix.repair.mysql_grouped_window import peer_count

            proposed = peer_count(
                context.current_sql, context.validation_errors, self.dialect_config
            )
            if proposed:
                return proposed
        actionable_errors = [
            e for e in context.validation_errors if e.error_type not in NON_ACTIONABLE_TYPES
        ]
        if not actionable_errors:
            return None

        if not all(
            e.error_type in {"DIALECT_ISSUE", "FUNCTION_INCOMPATIBLE"} for e in actionable_errors
        ):
            return None

        fixed_sql, _ = self.dialect_fixer.check_and_fix(context.current_sql)
        if fixed_sql == context.current_sql:
            return None
        return fixed_sql

    @staticmethod
    def _convert_schema_to_dict(schema) -> dict:
        """将FormalSchema转换为dict格式以供alignment使用"""
        return {
            "Tabs": list(schema.tables),
            "Cols": {table: list(cols) for table, cols in schema.columns.items()},
            "PKs": {table: list(pks) for table, pks in schema.primary_keys.items()},
            "FKs": schema.foreign_keys,
            "Types": schema.types,
        }

    @staticmethod
    def _format_schema(schema, *, compact=False) -> str:
        """格式化Schema为字符串"""
        lines = []

        for table in sorted(schema.tables):
            columns = schema.columns.get(table, set())
            pks = schema.primary_keys.get(table, set())

            lines.append(f"Table: {table}")
            if not compact:
                lines.append("  Columns:")
            fields = []

            for col in sorted(columns):
                pk_marker = " (PK)" if col in pks else ""
                col_type = schema.types.get((table, col), "")
                field = f"{col}{pk_marker}: {col_type}"
                if compact:
                    fields.append(field)
                else:
                    lines.append(f"    - {field}")

            lines.append(", ".join(fields))
        if schema.foreign_keys:
            lines.append("Foreign Keys:")
            for (src_table, src_col), (tgt_table, tgt_col) in schema.foreign_keys:
                lines.append(f"  {src_table}.{src_col} -> {tgt_table}.{tgt_col}")

        return "\n".join(lines)

    def _quick_validate_schema(self, sql: str, parser: SQLParser, schema) -> dict:
        """
        Quick schema validation to catch hallucinated tables/columns early.
        Returns dict with 'has_schema_errors' and 'errors' list.
        """
        try:
            cqs, error = parser.parse(sql)
            if error or not cqs:
                return {"has_schema_errors": False, "errors": []}

            errors = []
            for table in cqs.tables:
                if table not in schema.tables:
                    errors.append(f"Table '{table}' does not exist")
            for col_ref in cqs.columns:
                if isinstance(col_ref, tuple) and len(col_ref) == 2:
                    table, col = col_ref
                    if table in schema.tables:
                        table_cols = schema.columns.get(table, set())
                        if col not in table_cols:
                            errors.append(f"Column '{col}' does not exist in table '{table}'")

            return {"has_schema_errors": len(errors) > 0, "errors": errors}
        except Exception:
            return {"has_schema_errors": False, "errors": []}

    def _detect_schema_mismatch(self, context: RepairContext, parser: SQLParser) -> bool:
        """
        Detect if the SQL has fundamental schema mismatch (most tables don't exist).
        Returns True if >50% of referenced tables are not in schema.
        """
        try:
            physical_tables = self._extract_physical_tables(context.current_sql, context.dialect)
            if physical_tables is None:
                cqs, error = parser.parse(context.current_sql)
                if error or not cqs:
                    return False
                physical_tables = set(cqs.tables)

            if not physical_tables:
                return False
            schema_tables_lower = {t.lower() for t in context.schema.tables}
            missing_tables = [t for t in physical_tables if t.lower() not in schema_tables_lower]
            mismatch_ratio = len(missing_tables) / len(physical_tables)

            if mismatch_ratio > 0.5:
                return True

            return False
        except Exception:
            return False

    @staticmethod
    def _extract_physical_tables(sql: str, dialect: str) -> Optional[Set[str]]:
        """
        Extract physical table references across the query while excluding CTE names.

        CTE names and derived table aliases are intentionally excluded so schema
        mismatch detection does not confuse relation-local names with schema tables.
        """
        try:
            import sqlglot
            from sqlglot import exp

            ast = sqlglot.parse_one(sql, read=dialect)
            cte_names = set()
            with_clause = ast.args.get("with") if hasattr(ast, "args") else None
            if with_clause:
                for cte in with_clause.find_all(exp.CTE):
                    if cte.alias:
                        cte_names.add(cte.alias)

            physical_tables = set()
            for table in ast.find_all(exp.Table):
                if table.name and table.name not in cte_names:
                    physical_tables.add(table.name)

            return physical_tables
        except Exception:
            return None

    def _recover_fk(self, context, ordinary, rejected):
        """Preview complete drafts without mutating the committed monitor or its budget."""
        if (
            not getattr(self.dialect_config, "structural_rules", {}).get("fk_plan_recovery")
            or context.dialect != "mysql"
            or not context.schema.foreign_keys
            or not self.monitor
            or not self.monitor.steps
        ):
            return []
        step = self.monitor.steps[-1]
        sql = context.current_sql
        if sql != step.sql or not self.monitor.current_diagnostics(context.validation_errors):
            return []
        errors = [e for e in step.error_objects if e.error_type not in NON_ACTIONABLE_TYPES]
        if not any(e.context.get("fk_paths") or e.context.get("fk_extra") for e in errors):
            return []
        from postsqlfix.repair.fk_plans import closing_candidates, fallback, final_ballot, recover

        queued = bool(ordinary) and not isinstance(ordinary[0], FKChoice)
        if queued:
            return []
        parser = SQLParser("mysql")
        validator = HierarchicalValidator(
            context.schema, "mysql", dialect_config=self.dialect_config
        )
        # A partial edit can destroy the root grant for a terminal plan in
        # the last slot. Check that plan now without charging or executing it.
        terminal = False
        if self.sql_executor and getattr(context.schema, "source_extensions", ()):
            source = extension_plan(sql, step.error_objects, context.schema, self.dialect_config)
            terminal = bool(
                source
                and not self.monitor._history_keys(
                    self._validate_sql(source.sql, parser, validator)["errors"]
                )
            )
        if not fallback(queued, terminal):
            return []
        old = self.monitor._history_keys(errors).keys()
        blocked = set(self._accepted_states)
        for text in (sql, *rejected):
            blocked.add(self._proposal_key(text, "mysql"))

        def keep(text):
            key = self._proposal_key(text, "mysql")
            if key in blocked:
                return False
            blocked.add(key)
            return True

        def preview(text):
            after = self._validate_sql(text, parser, validator)["errors"]
            new = self.monitor._history_keys(after).keys()
            return new < old, self.monitor.resolved.keys().isdisjoint(new), not new

        # A local retry limit resets after a commit. Only a global or
        # iteration limit can force both blocks into this single attempt.
        window = self._offer_window(context) if hasattr(self, "audit") else None
        if window and window.last:
            from sqlglot.errors import SqlglotError

            from postsqlfix.repair.fk_continuation import materialize
            from postsqlfix.repair.mysql_set_order import seal

            def eligible(plan):
                try:
                    text = materialize(sql, plan, errors, context.schema)
                    if self.dialect_config.structural_rules.get("preserve_set_order"):
                        text = seal(sql, text, errors)
                    if not all(preview(text)):
                        return False
                    if check_frame(
                        sql, text, "mysql", errors, allow_restructure=True,
                        certified_lift=False, terminal=True, schema=context.schema,
                        mysql_config=self.dialect_config,
                    ):
                        return False
                    return keep(text)
                except (SqlglotError, KeyError, IndexError, ValueError, RecursionError):
                    return False

            return final_ballot(
                window, queued, terminal, ordinary,
                closing_candidates(sql, errors, context.schema), eligible,
            ) or []
        return recover(sql, errors, context.schema, ordinary, keep, preview)

    def _fk_retry_review(self, context, route, retry_count, rejected):
        """Show admissible templates only. The normal monitor still checks the actual reply."""
        rules = getattr(self.dialect_config, "structural_rules", {})
        if (
            not retry_count
            or not rules.get("fk_retry_examples")
            or not self.monitor
            or not self.monitor.steps
        ):
            return ""
        step = self.monitor.steps[-1]
        sql = context.current_sql
        if not fk_retry_active(
            rules["fk_retry_examples"],
            retry_count,
            sql,
            step.sql,
            self.monitor.current_diagnostics(context.validation_errors),
        ):
            return ""
        parser = SQLParser("mysql")
        validator = HierarchicalValidator(
            context.schema, "mysql", dialect_config=self.dialect_config
        )

        def fingerprint(text):
            return self._proposal_key(text, "mysql")

        @lru_cache(maxsize=32)
        def clean(text):
            errors = self._validate_sql(text, parser, validator)["errors"]
            return not any(e.error_type not in NON_ACTIONABLE_TYPES for e in errors)

        plans = fk_review_choices(
            sql, step.error_objects, context.schema, bool(route.context.get("fk_before")), clean
        )
        if not plans:
            return ""
        blocked = self._accepted_states | {fingerprint(sql)} | {fingerprint(q) for q in rejected}
        examples = fk_retry_examples(plans, route, blocked, fingerprint, clean)
        return fk_review_prompt(examples) if examples else ""

    def _call_llm_repair_with_temporal_guidance(
        self,
        context: RepairContext,
        strategic_prompt: str,
        schema_mismatch: bool = False,
        missing_join: bool = False,
        retry_count: int = 0,
        previous_failure_reason: Optional[str] = None,
        rejected_sql=(),
        lookup_menu=None,
        declined_fk=False,
    ) -> Optional[str]:
        """带时序指导的LLM调用 - 支持CTE专用修复提示和重试温度调节

        一次只修复一个错误，而不是所有错误
        """
        schema_str = context.prompt_schema or self._format_schema(
            context.schema, compact=context.dialect == "mysql"
        )
        if context.dialect == "mysql" and context.schema.foreign_keys:
            context = copy(context)
            context.validation_errors = scoped_fk_errors(
                context.current_sql, context.validation_errors, context.schema
            )
        actionable_errors = [
            e for e in context.validation_errors if e.error_type not in NON_ACTIONABLE_TYPES
        ]

        execution_driven_prompt = (
            bool(context.execution_error)
            and context.execution_error != "No result returned"
            and len(actionable_errors) == 0
        )
        qualify_syntax_prompt = (
            bool(context.execution_error)
            and "syntax error" in str(context.execution_error).lower()
            and "QUALIFY" in context.current_sql.upper()
        )

        warnings_context = ""
        if execution_driven_prompt or qualify_syntax_prompt:
            errors_str = f"Execution Error: {context.execution_error}"
            if context.validation_errors:
                warnings_context = "\n# Non-blocking Diagnostics:\n" + "\n".join(
                    f"- {e.to_prompt()}" for e in context.validation_errors[:5]
                )
        elif context.validation_errors:
            prioritized = sorted(
                context.validation_errors,
                key=lambda e: 1 if e.error_type in NON_ACTIONABLE_TYPES else 0,
            )
            first_error = prioritized[0]
            errors_str = block_label(violation_key(first_error)) + first_error.to_prompt()
            if first_error.error_type == "PARSE_ERROR" and context.execution_error:
                errors_str += f"\nExecution Error: {context.execution_error}"
        else:
            errors_str = context.get_error_summary()
        temperature = self.temperature
        if temperature is None:
            temperature = min(0.1 + retry_count * 0.2, 0.7)
        is_division_by_zero = (
            context.execution_error and "division by zero" in context.execution_error.lower()
        )
        has_simple_fix = self._check_if_simple_fix(context.validation_errors)
        if has_simple_fix and schema_mismatch:
            schema_mismatch = False  # 禁用schema mismatch提示
        cte_prompt = (
            None
            if context.dialect == "mysql"
            else CTERepairStrategy.get_repair_prompt(
                sql=context.current_sql,
                errors=context.validation_errors,
                schema_str=schema_str,
                dialect=context.dialect,
                missing_join_paths=context.missing_join_paths if missing_join else None,
            )
        )

        has_table_not_found = any(
            e.error_type == "TABLE_NOT_FOUND" for e in context.validation_errors
        )

        prompt_kind = "general"

        shape = next(
            (
                e
                for e in actionable_errors
                if context.dialect == "mysql"
                and e.error_type in {"SET_ARITY_MISMATCH", "CTE_COLUMN_ALIAS_MISMATCH"}
            ),
            None,
        )
        slot = next(
            (
                e
                for e in actionable_errors
                if context.dialect == "mysql" and "recursive_slot" in e.context
            ),
            None,
        )
        plans = (
            []
            if shape or slot
            else (lookup_plans(
                actionable_errors,
                guard=lookup_guard(context.current_sql, actionable_errors, context.schema),
            ) if lookup_menu is None else lookup_menu)
        )
        # Keep all diagnostics for verification. Only writable sites can be instructions.
        mysql = context.dialect == "mysql"
        writable = [e for e in actionable_errors if mysql and not e.context.get("diagnostic_only")]
        syntax = next((e for e in writable if e.error_type == "PARSE_ERROR"), None)
        bindings = [
            e
            for e in writable
            if e.error_type
            in {
                "COLUMN_NOT_FOUND",
                "COLUMN_AMBIGUOUS",
                "TABLE_NOT_IN_FROM",
                "JOIN_SOURCE_NOT_VISIBLE",
                "COLUMN_NOT_FOUND_NEEDS_JOIN",
            }
        ]
        route = next((e for e in bindings if e.context.get("fk_display")), None)
        group = (
            group_instruction(context.current_sql, actionable_errors)
            if any(e.error_type == "GROUP_BY_INCONSISTENCY" for e in writable)
            and not (plans or shape or has_table_not_found or route)
            else ""
        )
        guidance = adapter_for(context.dialect, self.dialect_config).guidance(
            context, actionable_errors, schema_str, strategic_prompt, retry_count,
            specialized=bool(plans), nested=bool(cte_prompt or has_table_not_found),
        )
        if guidance.diagnostics:
            errors_str = guidance.diagnostics
        if guidance.prompt:
            prompt_kind = "adapter"
            full_prompt = guidance.prompt
        elif syntax:
            prompt_kind = "syntax"
            full_prompt = (
                f"MySQL parse error: {syntax.message[:350]}\n"
                "Insert or delete exactly one punctuation token: a comma, ( or ). "
                "Keep all other tokens in their original order. Do not change names, "
                "quotes, values, conditions or clauses. Return only the complete SQL "
                "or give up if this cannot fix the parse error.\n"
                f"SQL:\n{context.current_sql}"
            )
        elif slot and not shape:
            prompt_kind = "recursive_slot"
            eligible = [
                e
                for e in actionable_errors
                if "recursive_slot" in e.context and e.context.get("qualifier_allowed")
            ]
            edit = (
                eligible[0].suggestion + " Change that qualifier only. Keep the column name, "
                "projection positions and all other SQL unchanged."
                if eligible
                else "No qualifier edit is authorized. Return give up."
            )
            full_prompt = (
                f"SQL:\n{context.current_sql}\n{edit}\nReturn the complete SQL or give up."
            )
        elif shape:
            prompt_kind = "interface"
            plan = width_plan(context.current_sql, actionable_errors)
            edit = (
                "Change one branch only. Append bare NULLs to its projection or remove only "
                "trailing bare NULLs, respecting any declared column count. "
                "Never delete or reorder existing non-NULL expressions."
                if shape.error_type == "SET_ARITY_MISMATCH"
                else "Adjust the length of the named CTE's column list only. Keep its existing prefix."
            )
            if plan:
                edit = plan.instruction()
                shape = next(
                    e
                    for e in actionable_errors
                    if e.error_type == "SET_ARITY_MISMATCH"
                    and e.context.get("scope_path") == plan.path
                )
            full_prompt = (
                f"Failing MySQL query:\n{context.current_sql}\n{shape.message}\n{edit}\n"
                "Keep all other clauses and identifiers exactly as written. "
                "Other errors can wait. Return the complete SQL or give up."
            )
        elif plans:
            prompt_kind = "lookup"
            full_prompt = lookup_prompt(
                plans, context.current_sql, context.query, choice_only=False
            )
            full_prompt += "\n" + strategic_prompt
        elif route and not has_table_not_found:
            prompt_kind = "foreign_key"
            ordered = [route] + [e for e in bindings if e is not route]
            batches = []
            last = hasattr(self, "audit") and self._offer_window(context).last
            if not declined_fk and len({
                e.context["scope_index"] for e in ordered
                if e.context.get("fk_before") or (last and e.context.get("fk_paths"))
            }) > 1:
                batches = [
                    p for p in self._recover_fk(context, [], rejected_sql) if p.mode == "joint"
                ]
            full_prompt = (
                f"Catalog:\n{schema_str}\nQuestion: {context.query}\nSQL:\n{context.current_sql}\n"
                + strategic_prompt
                + "\n"
                + ("" if batches else block_label(violation_key(route)))
                + fk_prompt(ordered, batches)
            )
        elif group:
            prompt_kind = "group_key"
            full_prompt = (
                f"Question: {context.query}\n{strategic_prompt}\n{group}\n"
                "Return the complete SQL or give up.\n" + context.current_sql
            )
        elif (
            bindings
            and not has_table_not_found
            and not any(
                "recursive_slot" in e.context or e.context.get("heuristic_join")
                for e in actionable_errors
            )
        ):
            prompt_kind = "local_binding"
            # A diagnostic may name a matching column outside the legal ON prefix.
            # Keep the fault location; only screened hints recommend replacements.
            issues = "\n".join(
                dict.fromkeys(
                    block_label(violation_key(e))
                    + e.error_type
                    + ": "
                    + str(e.context.get("reference") or e.target)
                    for e in bindings[:12]
                )
            )
            tables = self._extract_physical_tables(context.current_sql, context.dialect)
            if tables:
                local = sorted({context.schema.table_key(t) for t in tables})
                if all(t in context.schema.columns for t in local):
                    schema_str = "\n".join(
                        f"{t} ({', '.join(sorted(context.schema.columns[t]))})" for t in local
                    )
            keep = new_option_filter(rejected_sql, self._proposal_key) if rejected_sql else None
            hints = binding_hints(
                context.current_sql,
                bindings,
                context.schema,
                frame_errors=actionable_errors,
                keep=keep,
                config=self.dialect_config,
            )
            engine = (
                "MySQL: " + str(context.execution_error)[:300] + "\n"
                if context.execution_error and len(bindings) == len(actionable_errors)
                else ""
            )
            feedback = (previous_failure_reason + "\n") if previous_failure_reason else ""
            full_prompt = (
                f"Catalog:\n{schema_str}\nQuestion: {context.query}\n"
                f"{engine}{feedback}{strategic_prompt}\nCurrent invalid references:\n{issues}\n{hints}\n"
                "Copy the SQL. Fix only the listed invalid references, one block at a time. "
                "Names are suggestions. Match the requested quantity and the JOIN key's meaning. "
                "Repeat each replacement at every marked use of that exact reference in the block. "
                "Preserve output aliases, literals, operators and all other identifiers, including case. "
                "Do not add JOINs or AS. Keep each JOIN connected to its introduced alias. "
                "Never bind both ON endpoints to the same alias. "
                "If uncertain, fix one reference and leave the rest unchanged. "
                "Return only the complete changed SQL. If no permitted edit fits, return exactly 'give up'.\n"
                f"SQL:\n{context.current_sql}"
            )
            if rejected_sql and all(e.error_type == "COLUMN_NOT_FOUND" for e in actionable_errors):
                # End a retry with the task, not the text the model just copied.
                full_prompt += (
                    "\nBefore returning SQL, check one changed reference against its block's catalog. "
                    "If no name is suggested, look for the requested field under a different name "
                    "on the permitted source. For ON, a matching name on the opposite side alone "
                    "does not establish a key. Do not guess. Return a new complete SQL or give up."
                )
        elif is_division_by_zero and not mysql:
            prompt_kind = "division_by_zero"
            full_prompt = f"""
{schema_str}
```sql
{context.current_sql}
```
Division by zero error
{warnings_context}
1. Find all division operations (/)
2. Protect each division:
   CASE WHEN denominator = 0 THEN NULL ELSE (numerator / denominator) END
   OR
   (numerator / NULLIF(denominator, 0))
3. Keep all other parts unchanged

Output the complete SQL:
"""
        elif context.dialect == "mysql" and has_table_not_found:
            prompt_kind = "missing_table"
            missing = sorted(
                {
                    e.target
                    for e in actionable_errors
                    if e.error_type == "TABLE_NOT_FOUND" and e.target
                }
            )
            schema_str = self._compact_table_prompt(context) or schema_str
            full_prompt = (
                f"{schema_str}\nQuestion: {context.query}\nSQL:\n{context.current_sql}\n"
                f"Missing tables: {missing}.\n{strategic_prompt}\n"
                "Replace only missing sources with catalog tables that support the referenced columns. "
                "Use one replacement for every occurrence of each missing table. Keep all aliases. "
                "For FROM bad without an alias, use FROM replacement AS bad to keep bad.col valid. "
                "Do not change column names, JOINs, conditions, projections, grouping, ordering or limits. "
                "Return the complete SQL or give up."
            )
        elif mysql and any(e.error_type == "NESTED_AGGREGATE_FUNCTION" for e in writable):
            prompt_kind = "nested"
            if is_flat_nested_projection(context.current_sql, "mysql"):
                edit = (
                    "Compute the inner aggregate in a single derived table with the original "
                    "sources, joins, filters and grouping. Apply the outer aggregate to its "
                    "exported value. Preserve the visible alias. Do not invent a grouping key."
                )
            else:
                edit = (
                    "Only for a directly nested aggregate in a SELECT expression, append OVER () "
                    "to the outer aggregate if the question calls for a window over all groups. "
                    "Keep both aggregates, arguments and all other SQL unchanged. "
                    "Do not add a subquery, CTE, grouping key or JOIN."
                )
            full_prompt = (
                f"Question: {context.query}\n{strategic_prompt}\n{edit}\n"
                "Return only the complete SQL or give up if this edit does not fit.\n"
                + context.current_sql
            )
        elif schema_mismatch and has_table_not_found:
            prompt_kind = "schema_mismatch"
            available_tables_list = "\n".join(
                [f"  - {table}" for table in sorted(context.schema.tables)[:20]]
            )

            full_prompt = f"""
{schema_str}
{available_tables_list}
{context.query}
```sql
{context.current_sql}
```
{errors_str}
{warnings_context}
1. Use ONLY tables and columns from the schema above
2. Find relevant tables for the query intent
3. Regenerate the SQL from scratch using correct schema
4. Do NOT hallucinate column names

Example:
Query: "Find customers in country X"
Wrong: SELECT * FROM users WHERE country = 'X'
Schema: customers (customerid, name, region)
Correct: SELECT * FROM customers WHERE region = 'X'

Generate the corrected SQL:
"""
        elif mysql:
            prompt_kind = "restricted"
            issues = "\n".join(e.message[:180] for e in writable[:4])
            full_prompt = (
                f"Question: {context.query}\n{strategic_prompt}\n{issues}\n"
                "Keep the same query blocks, sources, joins, filters and output columns. "
                "Make only the diagnosed local correction. If no such edit applies, give up. "
                "Return only the complete SQL or give up.\n" + context.current_sql
            )
        elif cte_prompt:
            prompt_kind = "cte"
            full_prompt = cte_prompt
            if strategic_prompt.strip():
                full_prompt += f"\n\n# Additional Context:\n{strategic_prompt}"
        elif missing_join:
            prompt_kind = "missing_join"
            join_suggestions = ""
            focused_join_paths = []
            if context.validation_errors:
                prioritized = sorted(
                    context.validation_errors,
                    key=lambda e: 1 if e.error_type in NON_ACTIONABLE_TYPES else 0,
                )
                first_error = prioritized[0]
                if (
                    first_error.error_type in ("COLUMN_NOT_FOUND_NEEDS_JOIN", "MISSING_JOIN_PATH")
                    and first_error.candidates
                ):
                    focused_join_paths = [c for c in first_error.candidates if c]

            join_paths_for_prompt = focused_join_paths or context.missing_join_paths

            if join_paths_for_prompt:
                join_suggestions = "\n# Suggested JOIN Paths:\n"
                for i, path in enumerate(join_paths_for_prompt[:3], 1):
                    join_suggestions += f"{i}. {path}\n"
            has_column_error = any(
                err.error_type in ("COLUMN_NOT_FOUND", "COLUMN_NOT_FOUND_NEEDS_JOIN")
                for err in context.validation_errors
            )
            has_unfixable_column = any(
                e.fix_action == "MANUAL_FIX" or (e.fix_action == "REPLACE" and not e.replacement)
                for e in context.validation_errors
            )
            semantic_guidance = ""
            if has_unfixable_column:
                semantic_guidance = """
5. SEMANTIC COLUMN SEARCH:
   - Some columns in the error do NOT EXIST in their table
   - Search the FULL DATABASE SCHEMA above for columns with SIMILAR MEANING
   - The correct column may be in a DIFFERENT table (add JOIN if needed)
   - Example: 'salary' might be 'A11' or 'avg_salary' in another table
   - Do NOT invent/hallucinate tables not in the schema
"""

            task_description = (
                f"""
1. REMOVE or REPLACE any JOIN conditions using non-existent columns
2. Use suggested JOIN paths below to connect tables correctly
3. May need to add intermediate tables from the JOIN paths
4. Use ONLY columns that exist in the schema
{semantic_guidance}
Fix the SQL:
"""
                if has_column_error
                else f"""
1. Add missing JOIN clauses to connect disconnected tables
2. Use suggested JOIN paths below
3. Use INNER JOIN with ON conditions based on foreign keys
{semantic_guidance}
Fix the SQL:
"""
            )

            full_prompt = f"""
{schema_str}
{context.query}
```sql
{context.current_sql}
```
{errors_str}
{warnings_context}

{join_suggestions}
{task_description}
"""
        else:
            retry_warning = ""
            if retry_count > 0 and previous_failure_reason:
                retry_warning = f"""
Your last repair was REJECTED because: {previous_failure_reason}

CRITICAL: Do NOT make the same mistake again!
- If it says "removed WHERE clause", you MUST keep the WHERE clause
- If it says "removed GROUP BY", you MUST keep the GROUP BY clause
- If it says "removed table", you MUST keep all tables
even if they cause errors!
"""
            has_manual_fix = any(
                e.fix_action == "MANUAL_FIX" or (e.fix_action == "REPLACE" and not e.replacement)
                for e in context.validation_errors
            )

            query_section = context.query

            if guidance.instructions:
                repair_rules = guidance.instructions
            elif has_manual_fix:
                repair_rules = """

1. SEMANTIC SEARCH:
   - A column listed in the error does NOT EXIST in its table
   - Search the FULL DATABASE SCHEMA above for a column with SIMILAR MEANING
   - The correct column may be in a DIFFERENT table (add JOIN if needed)
   - Do NOT invent tables or columns that don't exist in the schema

2. ALLOWED CHANGES:
   - You CAN change table references (e.g., client.salary → district.A11)
   - You CAN add JOINs to access columns in other tables
   - But KEEP the original query intent (WHERE, GROUP BY, ORDER BY semantics)

3. FORBIDDEN:
   - Do NOT remove WHERE, GROUP BY, ORDER BY clauses
   - Do NOT hallucinate tables not in the schema
"""
            else:
                repair_rules = """

1. MINIMAL CHANGE:
   - Fix ONLY the error listed above
   - Do NOT add new columns
   - Do NOT remove existing columns
   - Do NOT add new WHERE conditions
   - Do NOT change query structure

2. PRESERVE STRUCTURE:
   - Keep all SELECT columns
   - Keep WHERE conditions
   - Keep JOINs
   - Keep GROUP BY, ORDER BY, LIMIT
"""

            full_prompt = f"""
{schema_str}
{query_section}
```sql
{context.current_sql}
```
{errors_str}
{warnings_context}
{retry_warning}
{strategic_prompt}
{repair_rules}
Apply the fix to the error. Think step by step and Finally Output the complete SQL.
"""

        if context.query and context.query not in full_prompt:
            full_prompt = f"{context.query}\n\n{full_prompt}"
        if previous_failure_reason and previous_failure_reason not in full_prompt:
            full_prompt += f"\nThe previous repair was rejected: {previous_failure_reason}"
        if prompt_kind == "foreign_key" and mysql and retry_count > 0 and not declined_fk:
            full_prompt += self._fk_retry_review(context, route, retry_count, rejected_sql)
        if (
            prompt_kind == "foreign_key"
            and mysql
            and getattr(self.dialect_config, "structural_rules", {}).get("compact_fk_prompt")
            and fk_first_draft(context, retry_count, previous_failure_reason)
            and schema_str == self._format_schema(context.schema, compact=True)
        ):
            header = "Catalog:\n" + schema_str
            if full_prompt.startswith(header):
                body = full_prompt[len(header) :]
                view = fk_catalog_view(
                    context.schema, context.current_sql, route.candidates[:3], body
                )
                if view is not None:
                    smaller = self._format_schema(view, compact=True)
                    if fk_catalog_fits(
                        schema_str, smaller, context.schema.foreign_keys, view.foreign_keys
                    ):
                        schema_str = smaller
                        full_prompt = "Catalog:\n" + schema_str + body

        retry_options = (
            {"retry_count": retry_count}
            if getattr(type(self.llm_client), "supports_retry_count", False)
            else {}
        )
        answer = self.llm_client.fix_sql(
            sql=context.current_sql,
            schema=schema_str,  # Pass schema string for LLM
            errors=full_prompt,  # Pass the formatted prompt string
            dialect=context.dialect,
            temperature=temperature,
            **retry_options,
        )
        return guidance.interpret(answer, lambda sql: self._proposal_key(sql, context.dialect))

    def _proposal_key(self, sql, dialect):
        """Use the validator's token policy when suppressing repeated offers."""
        config = getattr(self._path_context, "config", self.dialect_config)
        return self._sql_state_key(sql, dialect, getattr(config, "native_call_spacing", frozenset()))

    @staticmethod
    @lru_cache(maxsize=256)
    def _sql_state_key(sql, dialect, spacing=frozenset()):
        """Ignore whitespace between tokens, preserving quoted identifiers and literal contents."""
        from sqlglot import Dialect
        from sqlglot.errors import SqlglotError

        try:
            tokens = Dialect.get_or_raise(dialect).tokenize(sql)
        except (ValueError, SqlglotError):
            return (sql.strip(),)
        parts = []
        for i, token in enumerate(tokens):
            raw = sql[token.start : token.end + 1]
            if (
                dialect == "mysql"
                and spacing
                and i
                and token.token_type.name == "L_PAREN"
                and tokens[i - 1].text.upper() in spacing
                and tokens[i - 1].end + 1 < token.start
            ):
                parts.append(("mysql_call_gap", True))
            # MySQL identifiers such as var or year can share a token name.
            # Preserve case even for unquoted identifiers in this dialect.
            fold = dialect != "mysql" and raw.upper() == token.token_type.name
            parts.append((token.token_type, raw.upper() if fold else raw))
        if dialect == "mysql" and sum(t.token_type.name == "SELECT" for t in tokens) > 1:
            # MySQL consumers can bind to the exact source spelling of an
            # unaliased expression. Keep those labels in addition to tokens.
            from sqlglot import exp

            from postsqlfix.validation.mysql_exports import parse_interfaces

            try:
                tree = parse_interfaces(sql)
                labels = tuple(
                    item.meta["mysql_label"]
                    for q in tree.find_all(exp.Select)
                    if q is not tree
                    for item in q.expressions
                    if "mysql_label" in item.meta
                )
            except (SqlglotError, ValueError, IndexError, AttributeError, RecursionError):
                return (sql.strip(),)
            if labels:
                parts.append(("mysql_export_labels", labels))
        return tuple(parts)

    def _verification_state(self):
        return (
            self.monitor,
            self.monitor.ledger_stamp(),
            id(self.sql_executor),
            self.sql_executor,
            getattr(self.sql_executor, "join_snapshot", None),
        )

    def _mysql_rejection_context(self, validator, parser, mode):
        # Exact equality is a conservative instance of Ledger.le. Keep the
        # validator alive to prevent id reuse between distinct catalogs.
        return (
            self._verification_state(),
            id(validator),
            validator,
            id(validator.schema),
            parser,
            mode,
            frozenset(self._accepted_states),
        )

    def _verify_repair_candidate(
        self,
        original_sql,
        candidate_sql,
        original_errors,
        parser,
        validator,
        skip_structure_check=False,
        *,
        closing=None,
        projection=None,
    ):
        if parser.dialect in CERTIFIED_DIALECTS:
            if self._path_context is None:
                self._path_context = PathContext.capture(validator, self)
            if not self._path_context.current(self, validator):
                return False, {"reason": "Repair environment changed since initial analysis"}
        if projection is not None and (
            type(projection) is not RebindPlan
            or closing is not None
            or not self.sql_executor
            or self.monitor is None
            or not self.monitor.steps
            or getattr(self, "_role_grant", None)
            != (
                self._verification_state(),
                original_sql,
                candidate_sql,
                id(validator.schema),
                projection,
            )
            or not self._has_budget()
        ):
            return False, {"reason": "Missing current binding choice"}
        if self.monitor is None or not self.monitor.steps:
            if self.monitor is not None and (
                self.monitor.initial_sql != original_sql or not self.monitor._tip_intact()
            ):
                return False, {"reason": "Proposal is based on a stale SQL state"}
            # A caller-provided but unseeded monitor carries no verified
            # write permissions. Establish the initial analysis atomically.
            try:
                initial = self._validate_sql(original_sql, parser, validator)["errors"]
                monitor = self.monitor_type(original_sql, initial, parser.dialect)
                monitor.record_step(0, original_sql, initial)
            except RecursionError:
                return False, {"reason": DEPTH_LIMIT}
            self.monitor = monitor
        if self.monitor.steps[-1].sql != original_sql:
            return False, {"reason": "Proposal is based on a stale SQL state"}
        if (
            isinstance(closing, str)
            and (
                closing in CANONICAL_RULES
                or closing in mysql_metric_stage.RULES
                or closing
                in (
                    "source_role",
                    "joint_aggregate",
                    "scoped_group",
                    "related_filter",
                    "source_extension",
                    "expose_path",
                    "rank_frame",
                    "qualify_filter",
                    "window_input",
                    "row_total",
                    "confirmed_lookup",
                )
            )
        ) and (
            not self._has_budget()
            or getattr(self, "_role_grant", None)
            != (
                self._verification_state(),
                original_sql,
                candidate_sql,
                id(validator.schema),
                closing,
            )
        ):
            return False, {"reason": "Missing current source choice and server confirmation"}
        from postsqlfix.repair.mysql_joint import JointPlan

        if type(closing) is ScopedPlan:
            if (
                parser.dialect != "postgres"
                or not self._has_budget()
                or not self.sql_executor
                or not self._evidence_origin
                or self._evidence_origin[0] is not self.monitor
                or closing.question != self._evidence_origin[1]
                or getattr(self, "_role_grant", None)
                != (
                    self._verification_state(),
                    original_sql,
                    candidate_sql,
                    id(validator.schema),
                    closing,
                )
            ):
                return False, {"reason": "Missing current scoped proposal"}
        elif isinstance(closing, JointPlan):
            grant = getattr(self, "_joint_grant", None)
            if (
                not self._has_budget()
                or not grant
                or grant[-1] is not closing
                or grant
                != (
                    self._verification_state(),
                    original_sql,
                    candidate_sql,
                    id(validator.schema),
                    closing,
                )
            ):
                return False, {"reason": "No current grant for this joint plan"}
        elif closing is not None and not isinstance(closing, str):
            receipt = getattr(self, "_group_receipt", None)
            if not receipt or receipt[1] is not closing or receipt[0] != self._verification_state():
                return False, {"reason": "Missing current grouping failure receipt"}
        accepted = self.monitor.steps[-1].error_objects
        active = self.monitor._history_keys(accepted)
        if not self.monitor.current_diagnostics(original_errors):
            return False, {"reason": "Proposal uses stale diagnostics"}
        if not active:
            return False, {"reason": "Clean state is terminal"}
        if self._engine_plan and (
            parser.dialect != "postgres"
            or not self.sql_executor
            or len(self.monitor.steps) != 1
            or candidate_sql != self._engine_plan
            or not any(e.error_type == "POSTGRES_EXECUTION" for e in accepted)
        ):
            return False, {"reason": "No authorized plan for this execution error"}
        # Identical violation keys do not imply identical write permissions.
        # Only the committed analysis can supply the allowed plans and scope.
        original_errors = accepted
        if any(e.error_type == "MYSQL_FUNCTION_FAILURE" for e in accepted):
            grant = self._mysql_function_grant
            if (
                not grant
                or self.monitor is not grant[0]
                or self.sql_executor is not grant[1]
                or grant[2:] != (original_sql, candidate_sql)
                or len(self.monitor.steps) != 1
            ):
                return False, {"reason": "Not the confirmed MySQL function edit"}
        spacing = getattr(
            getattr(validator, "dialect_config", None), "native_call_spacing", frozenset()
        )
        original = self._sql_state_key(original_sql, parser.dialect, spacing)
        candidate = self._sql_state_key(candidate_sql, parser.dialect, spacing)
        if candidate == original or candidate in self._accepted_states:
            details = {"reason": "Candidate repeats the current or an earlier accepted SQL state"}
            if parser.dialect == "mysql":
                details["edit_hint"] = (
                    "No token changed. Change a diagnosed site or give up."
                    if candidate == original
                    else "This draft rolls back a committed repair. Edit the current SQL."
                )
            return False, details
        if parser.dialect == "mysql":
            source = self._mysql_rejection_context(validator, parser, skip_structure_check)
            if closing is not None:
                source += (closing,)
        else:
            source = (
                self._verification_state(),
                original_sql,
                frozenset(self._build_error_signature(e) for e in original_errors),
                skip_structure_check,
                id(validator),
                validator,
                id(validator.schema),
            )
        if source != self._rejection_source:
            self._rejection_source = source
            self._rejections.clear()
        # A normalized state detects loops. It cannot identify a rejected
        # edit: exact reconstructions and span checks also observe whitespace.
        reject_key = (candidate_sql, closing) if type(closing) is ScopedPlan else candidate_sql
        structural_key = ("protected-clause", candidate)
        if closing is None and structural_key in self._rejections:
            return False, dict(self._rejections[structural_key])
        if reject_key in self._rejections:
            return False, dict(self._rejections[reject_key])
        try:
            opts = {"closing": closing} if closing is not None else {}
            if projection is not None:
                opts["projection"] = projection
            valid, details = self._check_repair_transition(
                original_sql,
                candidate_sql,
                original_errors,
                parser,
                validator,
                skip_structure_check,
                **opts,
            )
        except RecursionError:
            return False, {"reason": DEPTH_LIMIT}
        if valid:
            self._accepted_states.update((original, candidate))
            self._rejections.clear()
        elif "execution_error" not in details and (
            parser.dialect != "mysql"
            or (details.get("ledger_rejection") is True and source[0] == self._verification_state())
        ):
            # Only a rejection by the static monitor is reusable here. In
            # particular a frame rejection may depend on live JOIN evidence.
            # Losing an entire protected clause is invariant under keyword
            # case and whitespace. Never share a span-sensitive refusal.
            if closing is None and details.get("changes") in (
                ["removed WHERE clause"],
                ["removed GROUP BY clause"],
            ):
                reject_key = structural_key
            self._rejections[reject_key] = dict(details)
        return valid, details

    def _check_repair_transition(
        self,
        original_sql: str,
        candidate_sql: str,
        original_errors: List[ValidationError],
        parser: SQLParser,
        validator: HierarchicalValidator,
        skip_structure_check: bool = False,
        *,
        closing=None,
        projection=None,
    ) -> tuple[bool, dict]:
        """
        验证修复候选是否有效

        核心验证逻辑 - Verify-Before-Apply:
        1. 检查原错误是否被修复
        2. 检查是否引入新错误
        3. 检查SQL结构是否保持
        4. 执行验证（如果有executor）

        Returns:
            (is_valid, details)
            is_valid: True表示候选有效，可以应用
            details: 包含验证详情的字典
        """
        scoped = type(closing) is ScopedPlan
        before_check = self._verification_state()
        catalog_receipts = (
            validator.schema.source_extensions if closing == "source_extension" else None
        )
        validation_result = self._validate_sql(candidate_sql, parser, validator)

        new_errors = validation_result["errors"]
        if any(e.error_type == "ANALYSIS_DEPTH_LIMIT" for e in original_errors + new_errors):
            return False, {"reason": DEPTH_LIMIT}
        if any(e.error_type == "PARSE_ERROR" for e in new_errors):
            return False, {"reason": "Candidate could not be parsed as a single query"}

        original_real_errors = [
            e for e in original_errors if e.error_type not in NON_ACTIONABLE_TYPES
        ]
        new_real_errors = [e for e in new_errors if e.error_type not in NON_ACTIONABLE_TYPES]
        matches = []
        monitor = getattr(self, "monitor", None)
        transition = None
        old_bindings = [e for e in original_real_errors if e.error_type == "COLUMN_NOT_FOUND"]
        initial = {e.error_type for e in monitor.initial_errors} if monitor is not None else set()
        was_compound = {"NESTED_AGGREGATE_FUNCTION", "COLUMN_NOT_FOUND"} <= initial
        nested = any(e.error_type == "NESTED_AGGREGATE_FUNCTION" for e in original_real_errors)
        watched = monitor.carried_bindings(old_bindings) if monitor is not None else []
        # A separate binding fault cannot turn a multi-projection query
        # into the single-output fragment of Contracts.Lift.
        require_lift = parser.dialect != "mysql" and (old_bindings or was_compound)
        if nested and (require_lift or is_flat_nested_projection(original_sql, parser.dialect)):
            if not any(e.error_type == "NESTED_AGGREGATE_FUNCTION" for e in new_real_errors):
                dialect_rewrite = None
                if not old_bindings and any(
                    e.error_type == "DIALECT_ISSUE" for e in original_real_errors
                ):
                    rewritten, _ = self.dialect_fixer.check_and_fix(original_sql)
                    if rewritten != original_sql:
                        dialect_rewrite = rewritten
                matches = matched_bindings(
                    original_sql,
                    candidate_sql,
                    old_bindings,
                    new_real_errors,
                    parser.dialect,
                    dialect_rewrite=dialect_rewrite,
                )
                if matches is None:
                    return False, {
                        "reason": "Cannot match the lifted aggregate, sources, or protected predicates"
                    }
                transition = (original_sql, candidate_sql)
        elif watched and not binding_only_edit(
            original_sql, candidate_sql, watched, parser.dialect
        ):
            return False, {"reason": "Expected a local repair of the carried binding"}
        aliases = monitor.candidate_lift_bindings(matches, new_real_errors if matches else ())
        if aliases is None:
            return False, {"reason": "Ambiguous binding from a previous lift"}

        def candidate_signature(error):
            key = self._build_error_signature(error)
            return aliases.get(key, key)

        original_error_sigs, new_error_sigs, reason = monitor.assess(
            original_real_errors,
            new_real_errors,
            aliases,
            execution_failure=self._execution_failure_sql == original_sql,
        )
        if reason:
            diagnostics = "\n".join(
                dict.fromkeys(
                    block_label(violation_key(e)) + e.message[:200] for e in new_real_errors[:6]
                )
            )
            details = {"reason": reason, "diagnostics": diagnostics}
            if parser.dialect == "mysql":
                details["ledger_rejection"] = True
                if (
                    reason == "Candidate does not strictly decrease the violation count"
                    and closing is None
                ):
                    from postsqlfix.repair.mysql_group_feedback import group_site, union_probe

                    site = union_probe(original_real_errors, new_real_errors)
                    if (
                        not site
                        and len(original_real_errors) == 1
                        and original_real_errors[0].error_type == "COLUMN_NOT_FOUND"
                    ):
                        site = group_site(new_real_errors)
                    if site:
                        details["probe_group_site"] = site
                details["monitor_delta"] = monitor_delta(
                    original_error_sigs,
                    new_error_sigs,
                    set(monitor.resolved),
                    new_real_errors,
                    aliases,
                )
            return False, details
        orig_table_not_found = {
            getattr(e, "target", None) for e in original_errors if e.error_type == "TABLE_NOT_FOUND"
        }
        new_table_not_found = [
            e
            for e in new_errors
            if e.error_type == "TABLE_NOT_FOUND"
            and getattr(e, "target", None) not in orig_table_not_found
        ]

        if new_table_not_found:
            hallucinated = [getattr(e, "target", "?") for e in new_table_not_found]
            return False, {
                "reason": f"LLM幻觉: 引入了不存在的表 {', '.join(hallucinated)}",
                "error_type": "TABLE_HALLUCINATION",
                "hallucinated_tables": hallucinated,
            }

        fixed_errors = original_error_sigs - new_error_sigs
        execution_driven_case = len(original_real_errors) == 0
        if not fixed_errors and not execution_driven_case:
            return False, {
                "reason": f"未修复任何原始错误 ({len(original_real_errors)} 个错误仍存在)",
                "original_count": len(original_real_errors),
                "new_count": len(new_real_errors),
                "fixed_count": 0,
            }
        new_error_count = len(new_error_sigs)
        if self._engine_plan and new_error_count:
            return False, {"reason": "An engine hint requires a clean candidate"}
        if closing is not None and (
            (parser.dialect != "mysql" and not scoped) or new_error_count or not self.sql_executor
        ):
            return False, {"reason": "A closing plan needs a clean candidate and a live executor"}

        # Reconstruct from the committed diagnostics. Never carry a grant
        # from the proposal, retry cache, archived SQL or model response.
        authorized_snapshot = None

        def authorize():
            nonlocal authorized_snapshot
            if scoped:
                issue = closing.failure
                return (
                    issue is not None
                    and self._pg_failure
                    == (before_check, original_sql, id(validator.schema), issue)
                    and issue
                    is postgres_receipt(
                        self.sql_executor, issue.statement, issue.message, validator.dialect_config
                    )
                )
            origin = self._evidence_origin
            snapshot = getattr(self.sql_executor, "join_snapshot", None)
            if snapshot is None or not origin or origin[0] is not self.monitor:
                return False
            ctx = RepairContext(
                query=origin[1],
                db_id=origin[2],
                original_sql=origin[3],
                current_sql=original_sql,
                schema=validator.schema,
                dialect="mysql",
                validation_errors=original_errors,
            )
            patch = evidence_proposal(ctx, self.sql_executor, route_only=True)
            if patch is None or patch.sql != candidate_sql:
                return False
            authorized_snapshot = snapshot
            return True

        if projection is not None:
            # Binding.R2 compares canonical obligations, including any prior identity locks.
            chosen = {
                candidate_signature(e)
                for e in original_real_errors
                if e.context.get("scope_index") == projection.block
                and e.context.get("reference") == projection.reference
            }
            if len(chosen) != 1 or new_error_sigs != original_error_sigs - chosen:
                return False, {"reason": "Expected only the selected binding to be resolved"}
        # Deterministic operators can legitimately change a protected slot.
        # Reconstruct their reference from the committed source alone.
        reference_sql = None
        config = (
            self.dialect_config
            if self.sql_executor and not execution_driven_case and not scoped
            and (new_error_count == 0 or new_error_sigs < original_error_sigs)
            else None
        )
        if parser.dialect != "mysql" and not scoped:
            if self._engine_plan and new_error_count == 0:
                reference_sql = self._engine_plan
            elif original_real_errors and all(
                e.error_type == "DIALECT_ISSUE" for e in original_real_errors
            ):
                rebuilt, _ = self.dialect_fixer.check_and_fix(original_sql)
                if rebuilt != original_sql:
                    reference_sql = rebuilt
        changes = check_frame(
            original_sql,
            candidate_sql,
            parser.dialect,
            original_real_errors,
            allow_restructure=skip_structure_check,
            certified_lift=transition is not None,
            terminal=new_error_count == 0,
            schema=validator.schema,
            authorize=authorize,
            projection=projection,
            reference_sql=reference_sql,
            adapter_config=config,
            original_question=(
                self._evidence_origin[1]
                if self._evidence_origin
                and self._evidence_origin[0] is self.monitor
                and self._evidence_origin[3] == original_sql
                else ""
            ),
            mysql_config=self.dialect_config if parser.dialect == "mysql" else None,
            **(
                {"closing": (closing, validator.dialect_config if scoped else self.dialect_config)}
                if closing is not None
                else {}
            ),
        )
        if changes:
            details = {
                "reason": "Unexpected SQL changes: " + ", ".join(changes),
                "changes": changes,
            }
            if (
                parser.dialect == "mysql"
                and "changed SQL outside the diagnosed column references" in changes
            ):
                details["edit_hint"] = binding_feedback(
                    original_sql, candidate_sql, original_real_errors
                )
            return False, details
        if execution_driven_case and not self.sql_executor:
            return False, {"reason": "Execution-driven repair needs execution feedback"}
        if self.sql_executor and new_error_count == 0:
            _, exec_error = observe(self.sql_executor, candidate_sql, candidate=True)
            if not self._is_execution_success(exec_error):
                details = {
                    "reason": f"Execution failed: {exec_error}",
                    "execution_error": exec_error,
                }
                if parser.dialect == "postgres" and before_check == self._verification_state():
                    issue = postgres_receipt(
                        self.sql_executor, candidate_sql, exec_error, validator.dialect_config
                    )
                    if issue and not (scoped and closing.failure):
                        # Only the exact draft that just passed the frame and
                        # failed execution is eligible, at this same tip.
                        self._pg_failure = (before_check, original_sql, id(validator.schema), issue)
                        details["pg_failure"] = issue
                return False, details

        if (
            authorized_snapshot is not None
            and getattr(self.sql_executor, "join_snapshot", None) != authorized_snapshot
        ):
            return False, {"reason": "JOIN evidence snapshot changed during verification"}
        if before_check != self._verification_state():
            return False, {
                "reason": "Monitor state or execution snapshot changed during verification"
            }
        if closing == "confirmed_lookup":
            from postsqlfix.repair.confirmed_lookup import proposal

            current = proposal(original_sql, original_errors, validator.schema)
            if current is None or current.sql != candidate_sql:
                return False, {"reason": "Lookup evidence changed during verification"}
        if catalog_receipts is not None:
            if catalog_receipts is not validator.schema.source_extensions:
                return False, {"reason": "Source extension evidence changed during verification"}
            # A callback may mutate the PK/FK catalog in place, even while
            # the immutable count receipts and monitor snapshot stay valid.
            from postsqlfix.analysis.mysql_extensions import ForeignDimension

            if any(isinstance(r.dimension, ForeignDimension) for r in catalog_receipts):
                current = extension_plan(
                    original_sql, original_errors, validator.schema, self.dialect_config
                )
                if not current or current.sql != candidate_sql:
                    return False, {
                        "reason": "Source extension FK authorization changed during verification"
                    }
        if parser.dialect in CERTIFIED_DIALECTS and not self._path_context.current(self, validator):
            return False, {"reason": "Repair environment changed during verification"}
        monitor.accept_transition(aliases, transition, candidate_sql, new_real_errors)
        if self.sql_executor and new_error_count == 0:
            self.last_verified_execution = (candidate_sql, exec_error)
            self._verified_origin = (monitor.initial_sql, self.sql_executor)
            # Bind the terminal outcome too. An empty result enables alignment.
            self._verified_state = (self._verification_state(), self.last_verified_execution)
        return True, {
            "reason": (
                "执行错误已消除"
                if execution_driven_case and new_error_count == 0
                else ("验证通过" if new_error_count == 0 else f"修复了 {len(fixed_errors)} 个错误")
            ),
            "errors_fixed": len(fixed_errors),
            "remaining_errors": new_error_count,
            "new_errors_list": new_real_errors,
            "new_warnings_list": validation_result["warnings"]
            + [e for e in new_errors if e.error_type in NON_ACTIONABLE_TYPES],
        }

    def _auto_fix_case_errors(self, context: RepairContext) -> int:
        """
        自动修复确定性的简单错误（无需LLM）:
        1. 大小写不同的表名/列名（如 Laboratory → laboratory）
        2. COLUMN_AMBIGUOUS: 加表前缀（如 account_id → account.account_id）
        3. TABLE_NOT_IN_FROM: 去表前缀（如 customers.Segment → Segment）
        4. COLUMN_NOT_FOUND_NEEDS_JOIN: 换表名（如 expense.link_to_event → budget.link_to_event）

        Cases 3 & 4 skip when SQL has subqueries (complex scope → let LLM handle).
        Case 4 is alias-aware: also tries alias patterns (T1.col → budget.col).

        Returns:
            修复的错误数量
        """
        fixed_count = 0
        current_sql = context.current_sql
        alias_to_table = {}
        table_to_aliases = {}
        for m in re.finditer(
            r"(\w+)\s+(?:AS\s+)?(\w+)\s*(?:ON|INNER|LEFT|RIGHT|CROSS|JOIN|WHERE|GROUP|ORDER|HAVING|LIMIT|,|\))",
            current_sql,
            re.IGNORECASE,
        ):
            potential_table = m.group(1).lower()
            potential_alias = m.group(2)
            keywords = {
                "as",
                "on",
                "inner",
                "left",
                "right",
                "cross",
                "join",
                "where",
                "group",
                "order",
                "having",
                "limit",
                "select",
                "from",
                "and",
                "or",
                "not",
                "in",
                "like",
                "between",
                "case",
                "when",
                "then",
                "else",
                "end",
                "null",
                "is",
                "distinct",
                "set",
                "into",
                "values",
                "insert",
                "update",
                "delete",
                "create",
                "drop",
                "alter",
                "table",
                "index",
                "view",
                "union",
                "all",
                "any",
                "exists",
                "asc",
                "desc",
                "natural",
                "full",
                "outer",
                "using",
                "with",
                "recursive",
                "as",
            }
            if potential_alias.lower() not in keywords and potential_table not in keywords:
                alias_to_table[potential_alias.lower()] = potential_table
                if potential_table not in table_to_aliases:
                    table_to_aliases[potential_table] = []
                table_to_aliases[potential_table].append(potential_alias)

        visible_tables = set()
        for m in re.finditer(r"\b(?:FROM|JOIN)\s+([A-Za-z_][\w]*)", current_sql, re.IGNORECASE):
            visible_tables.add(m.group(1).lower())
        visible_tables.update(table_to_aliases.keys())

        for error in context.validation_errors:
            if error.context.get("lookup_plans") or "recursive_slot" in error.context:
                continue
            if context.dialect == "mysql" and (
                error.context.get("qualifier_owners") or error.context.get("keep_role")
            ):
                # Never fall back to a global regex for scoped grants.
                continue
            if error.error_type == "COLUMN_AMBIGUOUS" and len(error.candidates) > 1:
                continue  # Choosing the source requires the question.
            if (
                error.fix_action == "REPLACE"
                and error.target
                and error.replacement
                and error.target.lower() == error.replacement.lower()
            ):
                pattern = r"\b" + re.escape(error.target) + r"\b"
                new_sql = re.sub(pattern, error.replacement, current_sql)

                if new_sql != current_sql:
                    current_sql = new_sql
                    fixed_count += 1
            elif error.error_type == "COLUMN_AMBIGUOUS" and error.target and error.replacement:
                target = error.target
                replacement = error.replacement
                if "." in replacement and replacement.split(".")[-1].lower() == target.lower():
                    pattern = r"(?<![.\w])" + re.escape(target) + r"(?!\w)"
                    new_sql = re.sub(pattern, replacement, current_sql, count=1)

                    if new_sql != current_sql:
                        current_sql = new_sql
                        fixed_count += 1
            elif error.error_type == "COLUMN_NOT_FOUND" and error.target and error.replacement:
                has_subquery = "(SELECT" in current_sql.upper() or "( SELECT" in current_sql.upper()
                if has_subquery:
                    continue
                if "already-joined table" not in error.message.lower():
                    continue

                if "." not in error.target or "." not in error.replacement:
                    continue
                target_pattern = re.escape(error.target)
                on_clause_pattern = (
                    r"\bON\b\s+"
                    r"(?:(?!\b(?:INNER|LEFT|RIGHT|CROSS|FULL|NATURAL)\s+JOIN\b|\bJOIN\b|\bWHERE\b|\bGROUP\b|\bORDER\b|\bHAVING\b|\bLIMIT\b|\bUNION\b).)*?"
                    + target_pattern
                )
                if re.search(on_clause_pattern, current_sql, re.IGNORECASE | re.DOTALL):
                    continue

                replacement_table = error.replacement.split(".", 1)[0].strip('"`').lower()
                if replacement_table not in visible_tables:
                    continue

                patterns_to_try = [
                    (re.escape(error.target), error.replacement),
                ]
                if '"' in error.replacement or "`" in error.replacement:
                    bare_target = error.target.replace('"', "").replace("`", "")
                    patterns_to_try.append((re.escape(bare_target), error.replacement))

                for pat, repl in patterns_to_try:
                    new_sql = re.sub(pat, repl, current_sql)
                    if new_sql != current_sql:
                        current_sql = new_sql
                        fixed_count += 1
                        break
            elif error.error_type == "TABLE_NOT_IN_FROM":
                has_subquery = "(SELECT" in current_sql.upper() or "( SELECT" in current_sql.upper()
                if has_subquery:
                    continue
                m = re.search(r"Table/alias '(\w+)' in '(\w+)\.(\w+)'", error.message)
                if m:
                    table_ref = m.group(1)
                    full_ref = f"{m.group(2)}.{m.group(3)}"
                    col_only = m.group(3)
                    patterns_to_try = [
                        re.escape(full_ref),
                        re.escape(f'{table_ref}."{col_only}"'),
                        re.escape(f"{table_ref}.`{col_only}`"),
                    ]
                    for pat in patterns_to_try:
                        new_sql = re.sub(pat, col_only, current_sql, count=1)
                        if new_sql != current_sql:
                            current_sql = new_sql
                            fixed_count += 1
                            break
            elif error.error_type == "COLUMN_NOT_FOUND_NEEDS_JOIN":
                has_subquery = "(SELECT" in current_sql.upper() or "( SELECT" in current_sql.upper()
                if has_subquery:
                    continue
                m = re.search(r"Column '(\w+)' not in '(\w+)',.*found in '(\w+)'", error.message)
                if m:
                    col_name = m.group(1)
                    wrong_table = m.group(2)  # physical table name
                    right_table = m.group(3)
                    if right_table.lower() not in visible_tables:
                        continue
                    wrong_ref_pattern = re.escape(f"{wrong_table}.{col_name}")
                    on_clause_pattern = (
                        r"\bON\b\s+"
                        r"(?:(?!\b(?:INNER|LEFT|RIGHT|CROSS|FULL|NATURAL)\s+JOIN\b|\bJOIN\b|\bWHERE\b|\bGROUP\b|\bORDER\b|\bHAVING\b|\bLIMIT\b|\bUNION\b).)*?"
                        + wrong_ref_pattern
                    )
                    if re.search(on_clause_pattern, current_sql, re.IGNORECASE | re.DOTALL):
                        continue
                    wrong_refs = [wrong_table]
                    if wrong_table.lower() in table_to_aliases:
                        wrong_refs.extend(table_to_aliases[wrong_table.lower()])

                    replaced = False
                    for wrong in wrong_refs:
                        wrong_ref = f"{wrong}.{col_name}"
                        right_ref = f"{right_table}.{col_name}"
                        patterns_to_try = [
                            (re.escape(wrong_ref), right_ref),
                            (re.escape(f'{wrong}."{col_name}"'), f'{right_table}."{col_name}"'),
                            (re.escape(f"{wrong}.`{col_name}`"), f"{right_table}.`{col_name}`"),
                        ]
                        for pat, repl in patterns_to_try:
                            new_sql = re.sub(pat, repl, current_sql)
                            if new_sql != current_sql:
                                current_sql = new_sql
                                fixed_count += 1
                                replaced = True
                                break
                        if replaced:
                            break

        if fixed_count > 0:
            context.current_sql = current_sql

        return fixed_count

    def _auto_fix_postgres_execution_errors(self, context: RepairContext) -> int:
        if context.dialect not in ("postgres", "postgresql") or not context.execution_error:
            return 0
        from postsqlfix.repair.postgres_plan import reconstruct

        fixed = reconstruct(context.current_sql, context.validation_errors, context.schema)
        if fixed:
            context.current_sql = fixed
            return 1
        sql, count = fix_postgres_hint(
            context.current_sql,
            str(context.execution_error),
            context.validation_errors,
            context.schema,
        )
        if count:
            context.current_sql = sql
        return count

    def _check_if_simple_fix(self, errors: List[ValidationError]) -> bool:
        """
        检查是否都是简单的替换错误

        如果所有错误都有明确的 fix_action='REPLACE' 和 replacement，
        说明这是简单的大小写或拼写错误，不需要重新生成SQL

        Returns:
            True: 都是简单替换错误
            False: 有复杂错误，需要重新生成
        """
        if not errors:
            return False
        for error in errors:
            if error.fix_action != "REPLACE" or not error.replacement:
                return False
            if error.error_type not in ["TABLE_NOT_FOUND", "COLUMN_NOT_FOUND"]:
                return False
        return True
