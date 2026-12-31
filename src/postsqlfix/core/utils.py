import sqlite3
from collections import Counter
from pathlib import Path
from typing import Any, Dict


def extract_sqlite_schema(db_path: str) -> Dict[str, Any]:
    """Read table names, columns, types and keys from an existing SQLite file."""
    conn = sqlite3.connect(Path(db_path).resolve(strict=True).as_uri() + "?mode=ro", uri=True)
    try:
        return sqlite_snapshot(conn)
    finally:
        conn.close()


def sqlite_snapshot(conn):
    """Read the open connection's main schema and its actual DQS setting."""
    cursor = conn.cursor()
    cursor.row_factory = None

    schema = {
        "tables": [],
        "columns": {},
        "primary_keys": {},
        "foreign_keys": [],
        "single_column_fks": [],
        "types": {},
    }

    try:
        # DQS is a connection option. Without a FROM clause the probe cannot
        # bind to a real column. Prefer the explicit SQLite setting if available.
        if hasattr(conn, "getconfig") and hasattr(sqlite3, "SQLITE_DBCONFIG_DQS_DML"):
            schema["sqlite_dqs"] = conn.getconfig(sqlite3.SQLITE_DBCONFIG_DQS_DML)
        else:
            try:
                schema["sqlite_dqs"] = cursor.execute('SELECT "dqs_probe"').fetchone() == (
                    "dqs_probe",
                )
            except sqlite3.OperationalError:
                schema["sqlite_dqs"] = False
        cursor.execute("""
            SELECT name FROM main.sqlite_master
            WHERE type IN ('table','view')
            AND name NOT GLOB 'sqlite_*'
            ORDER BY name
        """)
        tables = [row[0] for row in cursor.fetchall()]
        schema["tables"] = tables
        for table in tables:
            # Include generated columns (2, 3), exclude virtual hidden columns (1).
            cursor.execute("SELECT * FROM pragma_table_xinfo(?, 'main') WHERE hidden <> 1", (table,))
            columns_info = cursor.fetchall()
            columns = [col[1] for col in columns_info]
            schema["columns"][table] = columns
            types_dict = {col[1]: col[2] for col in columns_info}
            schema["types"][table] = types_dict
            primary_keys = [col[1] for col in columns_info if col[5] > 0]
            if primary_keys:
                schema["primary_keys"][table] = primary_keys
            cursor.execute("SELECT * FROM pragma_foreign_key_list(?, 'main')", (table,))
            foreign_keys_info = cursor.fetchall()
            widths = Counter(fk[0] for fk in foreign_keys_info)

            for fk in foreign_keys_info:
                foreign_key = [
                    [table, fk[3]],
                    [fk[2], fk[4]],
                ]
                schema["foreign_keys"].append(foreign_key)
                if widths[fk[0]] == 1 and fk[4] is not None:
                    schema["single_column_fks"].append(foreign_key)

    finally:
        cursor.close()

    return schema
