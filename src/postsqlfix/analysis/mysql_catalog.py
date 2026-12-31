"""UNIQUE keys and generated columns from information_schema of MySQL 8.0."""

import re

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
