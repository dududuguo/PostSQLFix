"""Read metadata once from a caller-owned DB-API connection."""

from collections import Counter
from contextlib import closing
import re

from postsqlfix.analysis.mysql_catalog import GENERATED, UNIQUE
from postsqlfix.api.validator_api import get_schema
from postsqlfix.core.cqs import sqlite_name
from postsqlfix.core.sql_parser import sqlglot_dialect
from postsqlfix.core.utils import sqlite_snapshot
from postsqlfix.diagnostics.dialect.loader import load_dialect_config


def _rows(cursor, sql, args=None):
    if args is None:
        cursor.execute(sql)
    else:
        cursor.execute(sql, args)
    return tuple(cursor.fetchall())


def _optional(cursor, sql, args=None):
    """Denied or unsupported MySQL metadata is unknown. Propagate connection errors."""
    try:
        return _rows(cursor, sql, args)
    except Exception as exc:
        if getattr(exc, "errno", None) in {1044, 1109, 1142, 1143, 1146, 1227}:
            return None
        raise


def _functions(cur, database):
    # INFORMATION_SCHEMA.ROUTINES silently filters invisible routines. Never
    # infer absence from a restricted listing, even if it returns zero rows.
    grants = _optional(cur, "SHOW GRANTS FOR CURRENT_USER")
    if not grants:
        return None
    privileges = set()
    for (grant,) in grants:
        if grant.startswith("REVOKE "):
            return None
        match = re.match(r"GRANT ([A-Z_, ]+) ON \*\.\* TO ", grant)
        if match:
            privileges.update(part.strip() for part in match[1].split(","))
    if not privileges.intersection({"ALL PRIVILEGES", "SHOW_ROUTINE", "SELECT"}):
        return None
    if not _rows(cur, "SELECT @@performance_schema")[0][0]:
        return None
    stored = _optional(
        cur, "SELECT routine_name FROM information_schema.routines "
        "WHERE routine_schema=%s AND routine_type='FUNCTION'", (database,)
    )
    loaded = _optional(cur, "SELECT udf_name FROM performance_schema.user_defined_functions")
    if stored is None or loaded is None:
        return None
    return frozenset(name for (name,) in stored + loaded)


def _relations(columns, primary, foreign):
    result = dict(columns={}, types={}, primary_keys={}, foreign_keys=[], single_column_fks=[])
    for table, col, typ in columns:
        result["columns"].setdefault(table, []).append(col)
        result["types"].setdefault(table, {})[col] = typ
    for table, col in primary:
        result["primary_keys"].setdefault(table, []).append(col)
    widths = Counter((table, key) for table, _, _, _, key in foreign)
    for table, col, target, ref, key in foreign:
        edge = ((table, col), (target, ref))
        result["foreign_keys"].append(edge)
        if widths[table, key] == 1:
            result["single_column_fks"].append(edge)
    return result


def _mysql(cur, config):
    database, mode, folding = _rows(
        cur, "SELECT DATABASE(), @@SESSION.sql_mode, @@lower_case_table_names"
    )[0]
    if not database:
        raise ValueError("Select the database before reading the MySQL schema")
    args = (database,)
    columns = _rows(
        cur, "SELECT table_name,column_name,data_type FROM information_schema.columns "
        "WHERE table_schema=%s ORDER BY table_name,ordinal_position", args
    )
    foreign = _optional(
        cur, "SELECT table_name,column_name,referenced_table_name,referenced_column_name,"
        "constraint_name FROM information_schema.key_column_usage "
        "WHERE table_schema=%s AND referenced_table_schema=table_schema "
        "AND referenced_table_name IS NOT NULL ORDER BY table_name,constraint_name,ordinal_position",
        args,
    )
    indexes = _optional(cur, UNIQUE, args)
    # A prefix of a column is not a primary key of the whole column for grouping.
    parts = [(t, c, width) for t, idx, c, _, width in indexes or () if idx == "PRIMARY"]
    partial = {t for t, c, width in parts if width is not None or c is None}
    primary = [(t, c) for t, c, _ in parts if t not in partial]
    data = _relations(columns, primary, foreign or ())
    data.update(
        lower_case_table_names=int(folding),
        unique_indexes=indexes,
        generated_columns=_optional(cur, GENERATED, args),
        functions=_functions(cur, database),
        dialect_config=config.with_sql_mode(mode),
    )
    return data


def _postgres(cur, config):
    # pg_table_is_visible resolves shadowing in the session's search_path.
    columns = _rows(cur, """
        SELECT c.relname, a.attname, pg_catalog.format_type(a.atttypid, NULL)
        FROM pg_catalog.pg_class c JOIN pg_catalog.pg_attribute a ON a.attrelid=c.oid
        JOIN pg_catalog.pg_namespace n ON n.oid=c.relnamespace
        WHERE c.relkind IN ('r','p','v','m','f') AND a.attnum>0 AND NOT a.attisdropped
          AND n.nspname NOT IN ('pg_catalog','information_schema')
          AND pg_catalog.pg_table_is_visible(c.oid)
          AND pg_catalog.has_table_privilege(c.oid, 'SELECT')
        ORDER BY c.relname,a.attnum
    """)
    keys = _rows(cur, """
        SELECT c.contype, t.relname, a.attname, r.relname, b.attname, c.oid
        FROM pg_catalog.pg_constraint c JOIN pg_catalog.pg_class t ON t.oid=c.conrelid
        JOIN LATERAL pg_catalog.generate_subscripts(c.conkey, 1) AS pos(i) ON true
        JOIN pg_catalog.pg_attribute a ON a.attrelid=t.oid AND a.attnum=c.conkey[pos.i]
        LEFT JOIN pg_catalog.pg_class r ON r.oid=c.confrelid
        LEFT JOIN pg_catalog.pg_attribute b ON b.attrelid=r.oid AND b.attnum=c.confkey[pos.i]
        WHERE c.contype IN ('p','f') AND c.convalidated AND NOT c.condeferrable
          AND pg_catalog.pg_table_is_visible(t.oid)
          AND (c.contype='p' OR pg_catalog.pg_table_is_visible(r.oid))
        ORDER BY c.oid,pos.i
    """)
    pk = [(t, c) for kind, t, c, *_ in keys if kind == "p"]
    fk = [(t, c, u, ref, key) for kind, t, c, u, ref, key in keys if kind == "f"]
    # A visible overload in another namespace can change the built-in signature.
    functions = _rows(cur, """
        SELECT DISTINCT p.proname, n.nspname = 'pg_catalog'
        FROM pg_catalog.pg_proc p
        JOIN pg_catalog.pg_namespace n ON n.oid = p.pronamespace
        WHERE pg_catalog.pg_function_is_visible(p.oid)
    """)
    names = {name for name, _ in functions}
    metadata = {"overloads": sorted({name for name, builtin in functions if not builtin})}
    if names:
        metadata["absent_functions"] = sorted(set(config.native_rules.get("require_catalog", ())) - names)
    return dict(_relations(columns, pk, fk), dialect_config=config, dialect_metadata=metadata)


def read_schema(connection, dialect, tables=None):
    name = sqlglot_dialect(dialect.lower())
    if name not in ("mysql", "sqlite", "postgres"):
        raise ValueError("Expected sqlite, mysql or postgres")
    config = load_dialect_config(name)
    if name == "sqlite":
        data = dict(sqlite_snapshot(connection), dialect_config=config)
    else:
        with closing(connection.cursor()) as cursor:
            data = _mysql(cursor, config) if name == "mysql" else _postgres(cursor, config)
        if name == "mysql":
            version = getattr(connection, "server_version", None)
            if isinstance(version, tuple) and len(version) >= 3 and all(
                isinstance(n, int) for n in version[:3]
            ):
                data["dialect_metadata"] = {"server_version": version[:3]}
    normalize = str
    if name == "sqlite":
        normalize = sqlite_name
    elif data.get("lower_case_table_names"):
        normalize = str.lower
    selected = set(data["columns"])
    if tables is not None:
        if isinstance(tables, str):
            raise TypeError("tables must be a collection of table names")
        requested = {normalize(t) for t in tables}
        selected = {t for t in selected if normalize(t) in requested}
        if requested != {normalize(t) for t in selected}:
            raise ValueError("Requested tables are missing or not visible")
    data["tables"] = sorted(selected)
    if name == "sqlite":
        meta = data["dialect_metadata"]
        meta["rowid_tables"] = sorted(selected.intersection(meta["rowid_tables"]))
        for label in ("comparison_keys", "total_keys"):
            if label in meta:
                meta[label] = {t: keys for t, keys in meta[label].items() if t in selected}
    for key in ("columns", "types", "primary_keys"):
        data[key] = {t: values for t, values in data[key].items() if t in selected}
    for key in ("foreign_keys", "single_column_fks"):
        data[key] = [edge for edge in data[key] if all(t in selected for t, _ in edge)]
    for key in ("unique_indexes", "generated_columns"):
        if data.get(key) is not None:
            data[key] = tuple(row for row in data[key] if row[0] in selected)
    return get_schema(data)
