# A repair that needs four edits

Run `python examples/mysql_joint.py` from the installed source checkout to inspect the example offline. It reports `COLUMN_NOT_FOUND` and `NESTED_AGGREGATE_FUNCTION`. The server also rejects the cast syntax. Different stages can expose different failures.

## A disposable fixture

The example assumes MySQL 8.0.28 with `ONLY_FULL_GROUP_BY` enabled. Use a new, disposable database for these synthetic tables. Run setup separately from the read-only repair session.

```sql
CREATE TABLE t(a INT, b INT, c INT, u_key INT, v_key INT);
CREATE TABLE u(u_key INT PRIMARY KEY, amount INT);
INSERT INTO t VALUES (1,2,5,10,1), (1,3,4,10,2), (2,3,7,20,3);
INSERT INTO u VALUES (10,100), (20,200);
```

The input is one query.

```sql
SELECT t.amount AS dim, AVG(COUNT(CAST(t.c AS INT))) AS n
FROM t JOIN u ON t.u_key=u.u_key
```

## Why one edit is insufficient

1. MySQL rejects the `INT` cast target at this site. The matching syntax diagnostic permits the `SIGNED` target.
2. Only `u` exposes `amount` in this scope. Rebinding the reference leaves the existing join predicate intact.
3. The corrected projection identifies `u.amount` as the grouping key.
4. The outer `AVG` operates over the resulting counts with `OVER ()`.

In this fixture each nonempty proper subset of the four edits still fails. The combined plan can be checked as a single proposal. Its formatted result is shown below.

```sql
SELECT u.amount AS dim, AVG(COUNT(CAST(t.c AS SIGNED))) OVER () AS n
FROM t JOIN u ON t.u_key=u.u_key
GROUP BY u.amount
```

The two groups contain two rows and one row. Their average count is 1.5. The result contains `(100, 1.5000)` and `(200, 1.5000)` in unspecified order. The example illustrates one interpretation of an invalid aggregate. A different user intent could require a different query.

## Run the full example

[examples/mysql_joint.py](../examples/mysql_joint.py) provides `repair_with(executor)`. Supply a read-only executor connected to the fixture, following the [executor protocol](integration.md). Preserve the original MySQL error number, SQLSTATE, message and location. Replacing a detailed syntax diagnostic with the string `syntax error` can remove the evidence required by the cast rule.

To use the optional connector, install `python -m pip install ".[mysql]"`. From the source directory, supply the connection settings for the disposable fixture through the environment.

```python
import os

from examples.mysql_joint import repair_with
from postsqlfix.repair.repair_executor import MySQLExecutor

settings = {
    "host": os.environ["MYSQL_HOST"],
    "port": int(os.environ.get("MYSQL_PORT", "3306")),
    "user": os.environ["MYSQL_USER"],
    "password": os.environ["MYSQL_PASSWORD"],
    "database": os.environ["MYSQL_DATABASE"],
}
with MySQLExecutor(settings) as db:
    result = repair_with(db)
    print(result.status, result.attempts, result.model_requests)
    if result.status == "repaired":
        print(result.sql)
```

The example explicitly enables `profile="beaver"`. This profile includes MySQL-specific assumptions and additional plans, including joint repairs. Review [the configuration](../src/postsqlfix/diagnostics/dialect/configs/profiles/beaver.yaml) before applying it to another database. The default MySQL configuration leaves these additional plans off.
