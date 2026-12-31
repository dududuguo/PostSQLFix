"""Normalize the executor's (rows, error) protocol before a repair decision."""

import re

EMPTY = "No result returned"
_INFRA = re.compile(
    r"(?i)\b(?:timed?\s*out|timeouterror|timeout|statement timeout|lost connection|"
    r"not connected|closed database|database (?:is )?(?:locked|busy)|"
    r"server has gone away|connection (?:failed|refused|closed|reset|lost|error)|"
    r"cannot connect|can't connect|too many connections|access denied|permission denied|"
    r"query execution was interrupted|maximum statement execution time exceeded|"
    r"deadlock found|canceling statement|unable to open database file)\b"
)
_SQL = re.compile(
    r"(?i)^(?:unknown (?:column|function|table)|no such (?:column|function|table)|"
    r"syntax error|invalid (?:column|identifier|use of group function)|"
    r"ambiguous column|division by zero|column .* does not exist|"
    r"relation .* does not exist|function .* does not exist|"
    r"operator does not exist|invalid reference to FROM-clause|aggregate functions? |misuse of |near .*syntax error|"
    r"column .* must appear in the group by|subquery returns more than 1 row)"
)
_SQL_CODE = re.compile(
    r"^(?:105[0245]|106[046]|1136|114[06]|1111|1222|1235|124[128]|1250|1305|1353|1582|1630|3593)\b"
)


def infrastructure(error):
    if error is None or error == EMPTY:
        return False
    if not isinstance(error, str) or not error.strip():
        return True
    detail = error.removeprefix("Error executing SQL:").strip()
    if detail.startswith(("Malformed executor response", "Executor exception (")):
        return True
    code = re.match(r"^(\d{4})\b", detail)
    if code and int(code[1]) in {
        1040,
        1044,
        1045,
        1142,
        1205,
        1213,
        1317,
        2002,
        2003,
        2006,
        2013,
        3024,
    }:
        return True
    # A column, literal or function in a concrete SQL diagnostic can be
    # called "timeout". Do not mistake the identifier for a transport error.
    if _SQL_CODE.match(detail) or _SQL.match(detail):
        return False
    return bool(_INFRA.search(detail)) or detail.startswith("Expected one read-only")


def sql_failure(error):
    """Execution-only proposals require a concrete SQL diagnostic."""
    if not error or error == EMPTY or infrastructure(error):
        return False
    detail = error.removeprefix("Error executing SQL:").strip()
    return bool(_SQL.match(detail) or _SQL_CODE.match(detail))


def candidate_response(executor, sql):
    """Candidate receipts can be stricter than execution of the original."""
    if callable(getattr(type(executor), "execute_candidate", None)):
        return executor.execute_candidate(sql)
    return executor.execute(sql)


def observe(executor, sql, *, candidate=False):
    """An exception's text never constitutes a successful execution receipt."""
    try:
        response = candidate_response(executor, sql) if candidate else executor.execute(sql)
    except Exception as exc:
        return None, f"Executor exception ({type(exc).__name__}): {exc}"
    return normalize_response(response)


def normalize_response(response):
    """Accept the same explicit row/empty protocol in repair and alignment."""
    if isinstance(response, tuple) and len(response) == 2:
        rows, error = response
        if error is None and isinstance(rows, (list, tuple)) and rows:
            return rows, None
        if (
            isinstance(error, str)
            and error.strip()
            and (rows is None or (isinstance(rows, (list, tuple)) and not rows))
        ):
            return None, error
    return None, "Malformed executor response"
