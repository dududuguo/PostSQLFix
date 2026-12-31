# Development and testing

Use a fresh virtual environment with Python 3.12 or later. From the source root, run the following commands.

```sh
python -m pip install -e .
python -m unittest discover -s tests
python examples/quickstart.py
python examples/mysql_joint.py
```

The regression suite uses SQLite, synthetic schemas, recorded MySQL decisions and scripted model responses. It can run without a database server, an API key or a GPU. The MySQL example runs static analysis unless you supply an executor. [The live fixture](docs/mysql.md) describes a separate check.

To check formatting and imports, install Ruff in the development environment.

```sh
python -m pip install ruff
ruff check src tests examples
ruff format --check src tests examples
```

## Adding a rule

1. Start with a minimal failing query and a schema you can share. Record the dialect, relevant settings and exact error code.
2. Identify the property being repaired, the evidence that authorizes each edit, and the clauses that must be preserved.
3. Add a positive case and a nearby counterexample. Include an executable input, an empty result and an unrelated edit when applicable.
4. Test the full repair path. Verify the returned SQL and status, the number of attempts and whether any model call was necessary.
5. Check that a rejected candidate leaves accepted history intact. Keep any new dialect-specific behavior behind the appropriate configuration.

Keep database dumps, model output archives, credentials, local paths and generated build products out of changes. For a failure report, include a minimal synthetic reproduction and only the diagnostic text needed to reproduce it.

## Test data

The `tests/fixtures` directory contains synthetic rule tables and recorded classifications for MySQL 8.0.28. The `mysql8028-*.tsv` tables record engine decisions for generated statements. These are regression fixtures and provide no estimate of performance on user queries. Do not update expected decisions just to make a failing test pass.
