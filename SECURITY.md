# Data handling and execution boundaries

- Use `validate` for static checks without executing a query. Both repair APIs execute the original SQL and may execute additional queries.
- Use disposable databases or restricted read-only accounts. Limit time, memory and result sizes outside the library. A SQL parser or an edit check cannot isolate arbitrary code running inside a database function.
- SQLite file repair opens an existing database read-only and installs a query authorizer. Use trusted database files. The demo creates a separate temporary database.
- Supplying a model ID can send the question, query text, literals, schema identifiers, database diagnostics and prior candidate details to the configured endpoint. Review the endpoint and remove sensitive content before opting in. The default single-query API and demo run locally.
- CLI output includes SQL text. Query literals, driver messages, filenames and model responses can contain sensitive data. Prefer a protected input file or standard input over command-line arguments for confidential SQL.
- Treat generated SQL as untrusted. Review a repair before reusing it under different credentials or on a different dataset.

## Reporting a problem

Keep credentials, customer data and exploit details out of public reports. Prepare a minimal reproduction with a synthetic schema and the affected version. Use a private reporting channel when available.
