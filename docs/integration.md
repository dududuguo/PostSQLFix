# Integration guide

| Task | Entry point |
| --- | --- |
| Check SQL without running it | [`validate(sql, schema)`](#offline-schemas) |
| Repair a query in a SQLite file | [`repair_sqlite(sql, database)`](#sqlite-and-the-command-line) |
| Repair using your own database connection | [`repair_query(sql, executor=db, schema=schema)`](#provide-an-executor) |

The repair functions run one read-only `SELECT` or `WITH` query. If it executes, they return it unchanged, including when it returns no rows.

## SQLite and the command line

```python
from postsqlfix import repair_sqlite

result = repair_sqlite(
    "SELECT i.total_amount FROM invoices AS i WHERE id=1",
    "invoices.sqlite",
)
print(result.status, result.sql)
```

The CLI opens the database read-only. Pass SQL with `--sql`, `--file`, or standard input.

```sh
postsqlfix repair invoices.sqlite --file query.sql --json
```

Without `--json`, SQL goes to stdout and status to stderr. Exit codes are `0` for executable SQL, `1` for unresolved repairs, and `2` for invalid input or an unavailable service.

SQLite accepts a single Markdown code block labeled `sql` or `sqlite`. If removing the fence fixes the query, the result is `repaired` with zero attempts.

## Repair results

Use `result.executable` to check whether the returned SQL ran successfully.

| Status | Returned SQL | `empty` |
| --- | --- | --- |
| `unchanged` | Executable input | `True` or `False` |
| `repaired` | Repaired query that executed | `True` or `False` |
| `unresolved` | Original input | `None` |
| `unavailable` | Original input after an infrastructure or executor failure | `None` |

Each state allows five attempts by default. Rejections and deterministic edits both count. An accepted edit starts a new state. Pass `max_attempts=5` to cap the entire repair at five attempts.

`attempts` counts proposals. `model_requests` counts model calls. `prompt_tokens`, `completion_tokens`, and `total_tokens` include rejected proposals and may be `None` if the provider omits usage.

Invalid input can raise `ValueError`. Missing SQLite files raise `FileNotFoundError`. Model service failures raise `RepairServiceError`.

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

MySQL reports a missing nonnative function as an error only when it can inspect all routines and loadable functions. Otherwise it issues a warning.

## Offline schemas

Build a schema directly when you have no connection. The default dialect is SQLite.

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

Each foreign key has the form `((source_table, source_column), (target_table, target_column))`. Keep composite constraints grouped. Leave unavailable metadata as `None`. In particular, `functions=frozenset()` means a complete, empty inventory.

To specify a known MySQL session offline, pass `dialect_config=load_dialect_config("mysql").with_sql_mode("ONLY_FULL_GROUP_BY")` when building the schema. Import `load_dialect_config` from `postsqlfix`.

## Reporting modes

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

Warnings do not fail `is_valid()`. Both modes exclude `DIVISION_BY_ZERO_RISK` from repair progress and history.

SQLite can interpret an unresolved double-quoted name as a string. Schema extraction checks the connection's DQS setting. If you supply a schema yourself, set `sqlite_dqs=True` only when the target connection enables this behavior for queries. Otherwise it defaults to false. With DQS enabled the validator warns about the fallback. Qualified references, bracketed names and backtick identifiers still require a binding.

## Provide an executor

`repair_query` accepts a caller-owned object with an `execute(sql)` method. It can also implement `execute_candidate(sql)` for stricter checks on proposed SQL, such as checking MySQL truncation warnings. Both methods return a two-element tuple.

| Observation | Return value |
| --- | --- |
| Successful query with rows | `(rows, None)` with a nonempty list or tuple |
| Successful query without rows | `(None, "No result returned")` |
| SQL failure | `(None, diagnostic)` with the driver error text and error code |
| Timeout or loss of connection | Raise a driver exception or report a clear infrastructure error |

Consume the full result before reporting success. For zero rows, return the explicit empty marker.

```python
from postsqlfix import repair_query

result = repair_query(sql, schema=schema, executor=db, dialect="mysql")
```

The caller owns the connection and its resource controls. Use an isolated read-only account, enforce execution limits, and keep session settings stable. See the [MySQL example](mysql.md) for an optional adapter. PostgreSQL users can install `python -m pip install ".[postgres]"` for the experimental adapter.

## Model proposals

Install `python -m pip install ".[llm]"` and set `OPENAI_API_KEY`. For a compatible endpoint, also set `OPENAI_BASE_URL`.

```python
result = repair_sqlite(sql, database, question=question, model=model_id)
```

Model calls are disabled unless you pass `model=` or `--model`. See [data handling](../SECURITY.md).

### BEAVER on MySQL

Pass `profile="beaver"` to `repair_query` for additional MySQL repair plans. Use a model endpoint that supports structured choices. See the [joint repair example](mysql.md).

## Empty-result alignment

The SQLite batch runner `postsqlfix.api.validator_api.example_api` keeps the repaired SQL in the main output and writes suggestions to `<output>.alignment.json`. It uses `POSTSQLFIX_*` environment settings, including an optional `POSTSQLFIX_MODEL`. Use fresh output paths.

Alignment first looks for a filter column that matches the original value. If that fails, it checks for a unique spelling in the same column, such as `'blue'` → `'Blue'`. This step handles ASCII case and extra spaces at the ends of the input. The suggested query must pass validation and return rows. Call `align_if_empty(..., match_spelling=False)` for column alignment alone.
