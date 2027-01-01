"""Validation and repair runner."""

import json
import os
from contextlib import ExitStack
from pathlib import Path
from typing import Dict

import postsqlfix.repair.llm_client as llm_client_module  # noqa: F401
from postsqlfix.core.cqs import FormalSchema
from postsqlfix.core.utils import extract_sqlite_schema
from postsqlfix.repair.alignment import correct_sql_using_schema
from postsqlfix.repair.feedback import infrastructure, observe
from postsqlfix.repair.llm_client import LLMClient
from postsqlfix.repair.llm_client import RepairServiceError as RepairServiceError
from postsqlfix.repair.path_certificate import CERTIFIED_DIALECTS, certified_path
from postsqlfix.repair.repair_context import RepairContext
from postsqlfix.repair.repair_executor import SQLiteExecutor
from postsqlfix.repair.repair_orchestrator import RepairOrchestrator
from postsqlfix.validation.validator import HierarchicalValidator

BIRD_SEPARATOR = "\t----- bird -----\t"


def get_schema(schema_dict: Dict) -> FormalSchema:
    """Build a FormalSchema instance from a schema dictionary."""
    return FormalSchema(
        dialect_config=schema_dict.get("dialect_config"),
        unique_indexes=schema_dict.get("unique_indexes"),
        generated_columns=schema_dict.get("generated_columns"),
        functions=(
            frozenset(schema_dict["functions"])
            if schema_dict.get("functions") is not None
            else None
        ),
        sqlite_dqs=schema_dict.get("sqlite_dqs") is True,
        dialect_metadata=schema_dict.get("dialect_metadata", {}),
        lower_case_table_names=int(schema_dict.get("lower_case_table_names", 0)),
        tables=set(schema_dict["tables"]),
        columns={table: set(cols) for table, cols in schema_dict["columns"].items()},
        column_order={
            table: tuple(cols)
            for table, cols in schema_dict["columns"].items()
            if isinstance(cols, (list, tuple))
        },
        primary_keys={table: set(pks) for table, pks in schema_dict["primary_keys"].items()},
        foreign_keys=[(tuple(fk[0]), tuple(fk[1])) for fk in schema_dict["foreign_keys"]],
        single_column_fks=(
            frozenset((tuple(a), tuple(b)) for a, b in schema_dict["single_column_fks"])
            if schema_dict.get("single_column_fks") is not None
            else None
        ),
        types={
            (table, col): schema_dict.get("types", {}).get(table, {}).get(col, "string")
            for table, cols in schema_dict["columns"].items()
            for col in cols
        },
    )


def _question_index(questions, predictions):
    """BIRD predictions use question IDs; some subsets use positions instead."""
    by_id = {str(q["question_id"]): q for q in questions if "question_id" in q}
    if len(by_id) != sum("question_id" in q for q in questions):
        raise ValueError("Duplicate question_id in the development questions")
    if predictions.keys() <= by_id.keys():
        return by_id
    by_position = {str(i): q for i, q in enumerate(questions)}
    if predictions.keys() <= by_position.keys():
        return by_position
    raise ValueError("Prediction keys do not match development question IDs or positions")


def verified_output(original, error, candidate, loop, executor):
    """Publish only the exact terminal query checked by the repair loop."""
    if error in (None, "No result returned") or infrastructure(error) or candidate == original:
        return original, error
    # Identify the ledger protocol independently of the injected loop factory.
    current = callable(getattr(type(loop), "_verification_state", None))
    if hasattr(loop, "last_verified_execution"):
        proof = loop.last_verified_execution
        if not isinstance(proof, tuple) or len(proof) != 2 or proof[0] != candidate:
            return original, error
        if current or hasattr(loop, "_verified_origin"):
            origin = getattr(loop, "_verified_origin", None)
            monitor = loop.monitor
            if (
                not isinstance(origin, tuple)
                or len(origin) != 2
                or origin[0] != original
                or origin[1] is not executor
                or loop.sql_executor is not executor
                or not monitor
                or not monitor.steps
                or monitor.initial_sql != original
                or monitor.steps[-1].sql != candidate
                or monitor._history_keys(monitor.steps[-1].error_objects)
            ):
                return original, error
        state = getattr(loop, "_verified_state", None)
        if current:
            if state is None or state != (loop._verification_state(), proof):
                return original, error
            if loop.monitor._parser.dialect in CERTIFIED_DIALECTS and not certified_path(loop):
                return original, error
        elif state is not None and state != loop._verification_state():
            return original, error
        status = proof[1]
    else:
        if current:
            return original, error
        # Legacy callers without a verification cache must execute the final query.
        _, status = observe(executor, candidate, candidate=True)
    if status not in (None, "No result returned"):
        return original, error
    return candidate, status


def align_if_empty(sql, execution_error, executor, validator, columns=None, *, match_spelling=True):
    """Try column alignment, then a unique stored spelling for an empty result."""
    if execution_error != "No result returned":
        return sql, "skipped"
    try:
        if not validator.validate_sql(sql).is_valid():
            return sql, "static_errors"
        if columns is None:
            columns = validator.schema.columns
        options = (
            {"checked_empty": True}
            if getattr(validator, "dialect", None) in {"mysql", "sqlite"}
            else {}
        )
        result = correct_sql_using_schema(sql, {"Cols": columns}, executor, validator, **options)
        if result and result != sql:
            return result, "applied"
        config = getattr(validator, "dialect_config", None)
        if match_spelling is True and result == sql and config is not None:
            from postsqlfix.repair.dialects import adapter_for

            # Batch schemas use ordered lists. Never widen a restricted schema.
            catalog = validator.schema.columns
            if columns is not catalog and {t: set(cols) for t, cols in columns.items()} != catalog:
                return sql, "unchanged"
            adapter = adapter_for(validator.dialect, config)
            alternative = adapter.align_spelling(sql, executor, validator)
            if alternative and alternative != sql:
                return alternative, "applied"
        return sql, "unchanged"
    except TimeoutError:
        return sql, "timeout"
    except Exception:
        return sql, "failed"


def _positive(name: str, default: int) -> int:
    value = int(os.environ.get(name, default))
    if value < 1:
        raise ValueError(f"{name} must be positive")
    return value


def _database(root: Path, db_id: str) -> Path:
    """Resolve a single dataset identifier without leaving the chosen directory."""
    if (
        not isinstance(db_id, str)
        or not db_id
        or db_id in {".", ".."}
        or any(c in db_id for c in "/\\:\x00")
    ):
        raise ValueError("Invalid database identifier")
    target = (root / db_id / f"{db_id}.sqlite").resolve(strict=True)
    if not target.is_file() or not target.is_relative_to(root):
        raise ValueError("Database is outside the selected directory")
    return target


def example_api():
    """Run a local SQLite prediction batch. Alignment is written to a separate file."""
    root = Path(os.environ["POSTSQLFIX_SQLITE_ROOT"]).resolve(strict=True)
    inputs = Path(os.environ["POSTSQLFIX_INPUT_FILE"]).resolve(strict=True)
    questions_file = Path(os.environ["POSTSQLFIX_DEV_FILE"]).resolve(strict=True)
    output = Path(os.environ["POSTSQLFIX_OUTPUT_FILE"]).absolute()
    aligned = Path(str(output) + ".alignment.json")
    if output.suffix.lower() != ".json":
        raise ValueError("Batch output must be a JSON file")
    for target in (output, aligned):
        if target.is_symlink() or (
            target.exists() and (not target.is_file() or target.stat().st_nlink != 1)
        ):
            raise ValueError("Batch output must be an ordinary file")
    if {output.resolve(), aligned.resolve()} & {inputs, questions_file}:
        raise ValueError("Use separate files for inputs and outputs")
    predictions = json.loads(inputs.read_text(encoding="utf8"))
    questions = _question_index(json.loads(questions_file.read_text(encoding="utf8")), predictions)
    model = os.environ.get("POSTSQLFIX_MODEL") or None
    seed = int(os.environ["POSTSQLFIX_SEED"]) if "POSTSQLFIX_SEED" in os.environ else None
    temperature = float(os.environ.get("POSTSQLFIX_TEMPERATURE", "0.1"))
    if not 0 <= temperature <= 2:
        raise ValueError("Temperature must be between zero and two")
    retries = _positive("POSTSQLFIX_MAX_CANDIDATES_PER_STATE", 5)
    budget = _positive("POSTSQLFIX_K_MAX", 5)
    tokens = _positive("POSTSQLFIX_MAX_TOKENS", 2048)
    results, suggestions, sessions, schemas = {}, {}, {}, {}
    count = 0
    with ExitStack() as pool:
        for key, entry in predictions.items():
            item = questions[key]
            db = item["db_id"]
            sql, sep, tag = entry.rpartition(BIRD_SEPARATOR)
            if sep and db != tag:
                raise ValueError(f"Question/SQL identity mismatch at {key}")
            if not sep:
                sql = entry
            if db not in sessions:
                path = _database(root, db)
                if path in (output, aligned.resolve()):
                    raise ValueError("Output would overwrite a database")
                sessions[db] = pool.enter_context(
                    SQLiteExecutor(
                        {"database": str(path), "read_only": True, "first_result_only": True}
                    )
                )
            executor = sessions[db]
            _, status = observe(executor, sql)
            results[key] = entry
            if status is None or infrastructure(status):
                continue
            if db not in schemas:
                data = extract_sqlite_schema(executor.connection_config["database"])
                schemas[db] = (
                    HierarchicalValidator(get_schema(data), dialect="sqlite"),
                    data["columns"],
                )
            validator, columns = schemas[db]
            if status != "No result returned":
                options = {"model": model, "max_tokens": tokens}
                if seed is not None:
                    options["seed"] = (seed + int(item.get("question_id", key))) % (2**31)
                client = LLMClient(dialect="sqlite", **options)
                loop = RepairOrchestrator(
                    sql_executor=executor,
                    dialect="sqlite",
                    llm_client=client,
                    temperature=temperature,
                    max_candidates_per_state=retries,
                    k_max=budget,
                )
                question = item["question"]
                if item.get("evidence"):
                    question += f"\nEvidence: {item['evidence']}"
                context = RepairContext(
                    query=question,
                    original_sql=sql,
                    db_id=db,
                    dialect="sqlite",
                    schema=validator.schema,
                    max_iterations=budget,
                    execution_error=status,
                    validation_errors=validator.validate_sql(sql).errors,
                )
                proposal = loop.repair(context).current_sql
                count += client.request_count
                sql, status = verified_output(sql, status, proposal, loop, executor)
                if status in (None, "No result returned"):
                    results[key] = sql + BIRD_SEPARATOR + db
            if status == "No result returned":
                suggestion, _ = align_if_empty(sql, status, executor, validator, columns)
                if suggestion and suggestion != sql:
                    suggestions[key] = suggestion + BIRD_SEPARATOR + db
    output.write_text(json.dumps(results, ensure_ascii=False, indent=2), encoding="utf8")
    aligned.write_text(json.dumps(suggestions, ensure_ascii=False, indent=2), encoding="utf8")
    print(f"Total model requests: {count}")
