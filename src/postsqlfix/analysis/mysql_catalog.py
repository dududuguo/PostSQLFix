"""UNIQUE keys and generated columns from information_schema of MySQL 8.0."""

import re
from dataclasses import dataclass, replace

from postsqlfix.diagnostics.error_model import ErrorLevel

GENERATED = (
    "SELECT table_name,column_name,generation_expression FROM information_schema.columns "
    "WHERE table_schema=%s AND generation_expression<>'' ORDER BY table_name,ordinal_position"
)
UNIQUE = (
    "SELECT table_name,index_name,column_name,nullable,sub_part FROM information_schema.statistics "
    "WHERE table_schema=%s AND non_unique=0 ORDER BY table_name,index_name,seq_in_index"
)


def unique_keys(rows):
    """Keys of the tables that are fully known, conditional keys, unused indexes.

    A nullable or an expression part leaves a table out of the first result, as
    before. All its keys are then in the second one, with their nullable columns.
    MySQL takes no dependency from an index on an expression or on a prefix.
    """
    parts, partial, unused = {}, set(), {}
    for table, index, column, nullable, prefix in rows:
        if column is None or nullable == "YES":
            partial.add(table)
        if column is None or prefix is not None:
            unused.setdefault(table, set()).add(index)
        else:
            parts.setdefault((table, index), []).append((column.casefold(), nullable == "YES"))
    known, conditional = {}, {table: [] for table in partial}
    for (table, index), columns in parts.items():
        key, nullable = {c for c, _ in columns}, {c for c, null in columns if null}
        if index in unused.get(table, ()):
            continue
        if table in partial:
            conditional[table].append((key, nullable))
        else:
            known.setdefault(table, []).append(key)
    return known, conditional, unused


def generated_columns(rows, columns):
    """The columns that each generated column reads, or a few more.

    The server quotes every column of the expression. A name that occurs in a
    string counts as read, which only weakens the dependency.
    """
    result = {}
    for table, column, text in rows:
        if table not in columns:
            continue
        names = {c.casefold() for c in columns[table]}
        words = {
            quoted.replace("``", "`") or word
            for quoted, word in re.findall(r"`((?:[^`]|``)+)`|(\w+)", text)
        }
        # A backtick in a literal may consume the opening quote of the next
        # identifier. Check catalog spellings independently of token boundaries.
        rendered = text.casefold()
        quoted = {
            q.replace("``", "`") for q in re.findall(r"(?<!`)(?=`((?:[^`]|``)+)`(?!`))", rendered)
        } & names
        result.setdefault(table, {})[column.casefold()] = (
            {w.casefold() for w in words} & names
        ) | quoted
    return result


@dataclass(frozen=True)
class MySQLCatalog:
    """MySQL 8 metadata for validation only. None denotes unavailable evidence."""

    sql_mode: str
    indexes: tuple | None = None
    generated: tuple | None = None
    functions: frozenset[str] | None = None

    @classmethod
    def from_connection(cls, connection, *, include_functions=False):
        """Read one snapshot. Opt in only with visibility of *all* stored and loadable functions."""
        with connection.cursor() as cur:
            cur.execute("SELECT DATABASE(), @@SESSION.sql_mode")
            database, mode = cur.fetchone()
            if not database:
                raise ValueError("Select the database before reading the MySQL catalog")
            cur.execute(UNIQUE, (database,))
            indexes = tuple(cur.fetchall())
            cur.execute(GENERATED, (database,))
            generated = tuple(cur.fetchall())
            functions = None
            if include_functions:
                cur.execute(
                    "SELECT ROUTINE_NAME FROM information_schema.routines "
                    "WHERE routine_schema=%s AND routine_type='FUNCTION'", (database,)
                )
                names = {row[0] for row in cur.fetchall()}
                cur.execute("SELECT UDF_NAME FROM performance_schema.user_defined_functions")
                functions = frozenset(names.union(row[0] for row in cur.fetchall()))
        return cls(mode, indexes, generated, functions)

    def attach(self, schema, config):
        """Compatibility adapter for explicit snapshots created by earlier releases."""
        return replace(
            schema,
            dialect_config=config.with_sql_mode(self.sql_mode),
            unique_indexes=self.indexes,
            generated_columns=self.generated,
            functions=self.functions,
        )

    def validation_view(self, schema, config):
        bound = self.attach(schema, config)
        return validation_schema(bound), bound.dialect_config

    def check_functions(self, report, config):
        return check_functions(self, report, config)


def validation_schema(schema):
    """Derive grouping facts only for the checker, never for repair authorization."""
    if schema.unique_indexes is None or schema.generated_columns is None:
        return schema
    keys, nullable, unused = unique_keys(
        (schema.table_key(table), *parts) for table, *parts in schema.unique_indexes
        if schema.has_table(table)
    )
    generated = generated_columns(
        ((schema.table_key(t), c, expr) for t, c, expr in schema.generated_columns), schema.columns
    )
    return replace(
        schema, diagnostic_keys=keys, nullable_keys=nullable,
        unused_indexes=unused, generated=generated,
    )


def check_functions(schema, report, config):
    """Only promote known nonnative, bare calls with complete absence evidence."""
    if schema.functions is None:
        return report
    installed = {name.upper() for name in schema.functions}
    result = replace(report, errors=list(report.errors), warnings=[])
    for warning in report.warnings:
        name = warning.target
        if (
            warning.error_type == "MYSQL_FUNCTION_HINT"
            and name in config.incompatible_functions
            and name not in installed
        ):
            result.errors.append(replace(
                warning, level=ErrorLevel.ERROR, error_type="MYSQL_UNKNOWN_FUNCTION",
                message=f"{name} is not built in or installed in this MySQL catalog.",
                suggestion=config.incompatible_functions[name].get("alternative"),
                context={"function_site": warning.context["function_site"], "diagnostic_only": True},
            ))
        else:
            result.warnings.append(warning)
    return result
