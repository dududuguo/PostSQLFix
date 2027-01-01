# MySQL repair

Run `python examples/mysql_joint.py` to inspect the query offline. To run the repair, install the connector with `python -m pip install ".[mysql]"` and use a read-only account.

This example uses `profile="beaver"` to enable [joint repairs](../src/postsqlfix/diagnostics/dialect/configs/profiles/beaver.yaml). For the default MySQL configuration, see [repair_query](integration.md#provide-an-executor).

## Create the example tables

Use a disposable database with `ONLY_FULL_GROUP_BY` enabled. Run the setup separately from the read-only session.

```sql
CREATE TABLE t(a INT, b INT, c INT, u_key INT, v_key INT);
CREATE TABLE u(u_key INT PRIMARY KEY, amount INT);
INSERT INTO t VALUES (1,2,5,10,1), (1,3,4,10,2), (2,3,7,20,3);
INSERT INTO u VALUES (10,100), (20,200);
```

## Run the repair

Set the connection variables below and run this from the repository root.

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

For a [custom executor](integration.md#provide-an-executor), preserve the MySQL error number, SQLSTATE, message and location. The cast rule needs the original syntax diagnostic.

## What changes

```sql
SELECT t.amount AS dim, AVG(COUNT(CAST(t.c AS INT))) AS n
FROM t JOIN u ON t.u_key=u.u_key
```

The planner fixes four related issues in one proposal. It changes the cast target to `SIGNED`, binds `amount` to `u`, groups by that column and computes the average across groups.

```sql
SELECT u.amount AS dim, AVG(COUNT(CAST(t.c AS SIGNED))) OVER () AS n
FROM t JOIN u ON t.u_key=u.u_key
GROUP BY u.amount
```

The groups contain two rows and one row. Both output rows have an average count of `1.5`.
