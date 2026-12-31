"""Resolve PRAGMA function_list arities using SQLite's matchQuality convention."""


def overloads(options, argc, legacy_min=0):
    """Exact arity takes priority, then prefer an application override at equal rank."""
    matches = [row for row in options if row[1] == argc]
    if not matches:
        for row in options:
            _, code, builtin = row
            # Older engines advertise all variadic calls as -1. For built-ins
            # -3 means 1+, -4 means 2+, etc. -2 is a lookup sentinel.
            if code == -1 and (not builtin or argc >= legacy_min):
                matches.append(row)
            elif builtin and code <= -3 and argc >= -2 - code:
                matches.append(row)
    return [row for row in matches if not row[2]] or matches
