"""Inspect a four-edit MySQL example offline or supply a read-only executor."""

from postsqlfix import FormalSchema, QueryExecutor, RepairResult, repair_query, validate

SQL = "SELECT t.amount AS dim, AVG(COUNT(CAST(t.c AS INT))) AS n FROM t JOIN u ON t.u_key=u.u_key"
COLUMNS = {"t": {"a", "b", "c", "u_key", "v_key"}, "u": {"u_key", "amount"}}
SCHEMA = FormalSchema(
    tables=set(COLUMNS),
    columns=COLUMNS,
    primary_keys={"u": {"u_key"}},
    foreign_keys=[],
    types={(table, col): "int" for table, cols in COLUMNS.items() for col in cols},
    grouping_keys={"t": (), "u": (("u_key",),)},
)


def repair_with(executor: QueryExecutor) -> RepairResult:
    """Use the two tables in docs/mysql.md. Keep the original driver diagnostic."""
    return repair_query(
        SQL,
        executor=executor,
        schema=SCHEMA,
        dialect="mysql",
        profile="beaver",
        max_attempts=1,
    )


if __name__ == "__main__":
    report = validate(SQL, SCHEMA, dialect="mysql", profile="beaver")
    print("Static diagnostics for the original query")
    for kind in sorted({error.error_type for error in report.errors}):
        print(" ", kind)
    print("See docs/mysql.md to run the joint repair with a live executor.")
