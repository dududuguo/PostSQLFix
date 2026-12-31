# Integration guide

## Live schemas

Load a schema once and reuse it for validation. The connection stays open and belongs to the caller. Rebuild the snapshot after changing the schema, visible tables, permissions or session settings.

```python
from postsqlfix import FormalSchema, validate

schema = FormalSchema.from_connection(connection, dialect="mysql")
report = validate(sql, schema)
```

Pass `tables=["invoices", "customers"]` to restrict the snapshot to a subset of visible tables. Foreign keys to tables outside that subset are omitted. `validate` uses the captured dialect without contacting the database.

| Dialect | What the loader reads |
| --- | --- |
| `mysql` | Columns, primary and foreign keys, unique indexes, generated columns and visible function metadata for the selected database. The dialect configuration reads `@@SESSION.sql_mode`. |
| `sqlite` | Tables and views in `main`, including generated columns, declared keys and the connection's double-quoted string setting. |
| `postgresql` | Visible tables and views in the current search path, column types and validated, non-deferrable primary and foreign keys. |

MySQL uses `ONLY_FULL_GROUP_BY` from the session when available. An empty mode string explicitly disables it. If the mode is unknown, the dialect profile supplies the default. Extra unique indexes inform grouping checks without granting new JOIN edits.

The loader checks for global routine visibility and access to the loadable function list. With incomplete access, calls such as `strftime('%Y', d)` remain warnings. With complete metadata, a known nonnative function missing from both lists is an error.

## Offline schemas

Existing `FormalSchema` inputs still work. Pass the dialect explicitly for a schema without a bound configuration. The default is SQLite.

```python
schema = FormalSchema(
    tables={"invoices"},
    columns={"invoices": {"id", "totalAmount"}},
    primary_keys={"invoices": {"id"}},
    foreign_keys=[],
    types={("invoices", "totalAmount"): "decimal"},
)
report = validate(sql, schema, dialect="mysql")
```

Each foreign key has the form `((source_table, source_column), (target_table, target_column))`. Keep composite constraints grouped. Leave unavailable metadata as `None`. In particular, `functions=frozenset()` means a complete, empty inventory.

To specify a known MySQL session offline, pass `dialect_config=load_dialect_config("mysql").with_sql_mode("ONLY_FULL_GROUP_BY")` when building the schema. Import `load_dialect_config` from `postsqlfix`. Existing callers can still pass `mysql_catalog=` to `validate`.

## Provide an executor

`repair_query` accepts a caller-owned object with an `execute(sql)` method. It can also implement `execute_candidate(sql)` for stricter checks on proposed SQL, such as checking MySQL truncation warnings. Both methods return a two-element tuple.

| Observation | Return value |
| --- | --- |
| Successful query with rows | `(rows, None)` with a nonempty list or tuple |
| Successful query without rows | `(None, "No result returned")` |
| SQL failure | `(None, diagnostic)` with the driver error text and error code |
| Timeout or loss of connection | Raise a driver exception or report a clear infrastructure error |

An empty list paired with `None` is ambiguous in this protocol. Convert a confirmed empty result to the explicit marker. Finish consuming the result before reporting success, since some errors appear after the first row. Preserve warning and error information until the check completes.

```python
from postsqlfix import repair_query

def repair_one(sql, schema, db):
    return repair_query(
        sql,
        schema=schema,
        executor=db,
        dialect="mysql",
    )
```

The caller owns the connection and its resource controls. Use an isolated read-only account, enforce execution limits, and keep session settings stable. See the [MySQL example](mysql.md) for an optional adapter. PostgreSQL users can install `python -m pip install ".[postgres]"` for the experimental adapter.

## Model proposals

For optional model proposals, install `python -m pip install ".[llm]"` and explicitly pass `model=...` or `--model`. Configure `OPENAI_API_KEY` and, if needed, `OPENAI_BASE_URL` in the process environment. Review [data handling](../SECURITY.md) first.

SQLite uses `temperature=1.0`, `top_p=0.65` and up to 1,024 output tokens per proposal, including retries. Each repair state allows up to five proposals by default.

The public API enables model requests only when the caller passes a model ID. For example, after installing the `llm` extra and configuring the environment, call `repair_sqlite(sql, database, question=question, model=model_id)`. The library sends the prompt only when the planner needs a proposal. A proposal can be rejected. An empty or truncated response cannot provide a complete repair.

Invalid inputs can raise `ValueError`. Missing database files can raise `FileNotFoundError`. A configured model service that cannot complete a request raises `RepairServiceError`. Handle these exceptions separately from an ordinary `unresolved` result. A caller should always retain the input SQL.

## BEAVER on MySQL

Use the same schema and executor as above. Supply verified lookup metadata when available. The profile enables structured choices for candidate selection and gives the model a compact schema and retry instructions for SQL proposals.

```python
from postsqlfix import repair_query

def repair_beaver(sql, question, schema, db, model_id, seed):
    result = repair_query(
        sql,
        executor=db,
        schema=schema,
        dialect="mysql",
        profile="beaver",
        question=question,
        model=model_id,
        seed=seed,
    )
    print(result.status, result.attempts, result.model_requests, result.total_tokens)
    return result
```

Use a vLLM endpoint that supports structured choices. The BEAVER run used a 32K context window and a 4,096-token generation limit. If you supply a seed, the client increments it after each request.

Omit `max_attempts` for five proposals per state. Passing `max_attempts=5` also limits the entire query to five proposals. A deterministic proposal spends an attempt without calling the model. A rejected proposal spends an attempt without starting a new state.

## Scope of the interfaces

The names exported by `postsqlfix` form the public Python interface. Modules below it may change. The compatibility helper `api.validator_api.example_api` is a separate SQLite batch runner. It uses explicit `POSTSQLFIX_*` environment settings, including an optional `POSTSQLFIX_MODEL`, and writes predictions and separate alignment suggestions to designated JSON files. Use fresh output paths. The single-query API and CLI do not run this helper.

## SQLite and the command line

Use an existing SQLite file. The CLI opens it read-only. The input can come from `--sql`, `--file` or standard input.

SQLite repair accepts a single Markdown code block labeled `sql` or `sqlite`, even if generation stopped before the closing fence. If removing the fence is enough, the result is `repaired` with zero repair attempts.

```sh
postsqlfix repair invoices.sqlite --file query.sql --json
```

Without `--json` the command writes SQL to standard output and the status to standard error. Exit code 0 means the returned query executed, 1 means the repair was unresolved, and 2 indicates invalid input or an unavailable service. Check the exit code before passing the SQL to another command.

```python
from postsqlfix import repair_sqlite

result = repair_sqlite(
    "SELECT i.total_amount FROM invoices AS i WHERE id=1",
    "invoices.sqlite",
)
if result.executable:
    print(result.sql)
else:
    print(result.status)
```

| Status | Returned SQL | `empty` |
| --- | --- | --- |
| `unchanged` | Executable input | `True` or `False` |
| `repaired` | Verified terminal query | `True` or `False` |
| `unresolved` | Original input | `None` |
| `unavailable` | Original input after an infrastructure or executor failure | `None` |

`attempts` counts all proposals, including deterministic edits. Each accepted state gets up to five attempts. Rejections consume that state's budget. The initial number of distinct violations bounds the number of accepted steps, with one step available for an execution-only error. Pass `max_attempts` to impose an additional total cap. Omit it for the default per-state policy.

`model_requests` counts model calls. The Python result exposes `prompt_tokens`, `completion_tokens` and `total_tokens` across all proposals, including rejected ones. Missing server usage yields `None`.

## Inspect a query without executing it

```python
from postsqlfix import FormalSchema, validate

schema = FormalSchema(
    tables={"invoices"},
    columns={"invoices": {"id", "totalAmount"}},
    primary_keys={"invoices": {"id"}},
    foreign_keys=[],
    types={("invoices", "id"): "integer", ("invoices", "totalAmount"): "integer"},
)
report = validate("SELECT i.total_amount FROM invoices AS i", schema)
print([error.error_type for error in report.errors])  # ['COLUMN_NOT_FOUND']
```

`validate` has no database connection. Its checks cover declared properties of the supported SQL fragments. An empty diagnostic list alone cannot establish execution success.

### Reporting modes

```python
sql = "SELECT totalAmount / id FROM invoices"
standard = validate(sql, schema)  # mode="standard" by default
strict = validate(sql, schema, mode="strict")
```

| Division by zero | Standard (default) | Strict |
| --- | --- | --- |
| SQLite | Warning | Error |
| PostgreSQL, possible zero denominator | Warning | Error |
| PostgreSQL, literal zero denominator | Error | Error |
| MySQL | Warning | Warning |

The code stays `DIVISION_BY_ZERO_RISK`. A warning alone does not fail `is_valid()`. The mode changes the public report. The monitor excludes division risks from progress and history in both modes.

SQLite can interpret an unresolved double-quoted name as a string. Schema extraction checks the connection's DQS setting. If you supply a schema yourself, set `sqlite_dqs=True` only when the target connection enables this behavior for queries. Otherwise it defaults to false. With DQS enabled the validator warns about the fallback. Qualified references, bracketed names and backtick identifiers still require a binding.
