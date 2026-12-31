"""Command line access to the local SQLite repair loop."""

import argparse
import json
import sqlite3
import sys
from contextlib import closing
from dataclasses import asdict
from pathlib import Path
from tempfile import TemporaryDirectory

from postsqlfix.public import RepairResult, repair_sqlite
from postsqlfix.repair.llm_client import RepairServiceError


def _demo() -> int:
    cases = (
        ("SELECT i.total_amount FROM invoices AS i", "repaired"),
        ("SELECT id FROM invoices WHERE 0", "unchanged"),
        ("SELECT i.missing FROM invoices AS i", "unresolved"),
    )
    with TemporaryDirectory() as folder:
        path = Path(folder) / "demo.sqlite"
        with closing(sqlite3.connect(path)) as connection:
            connection.executescript(
                "CREATE TABLE invoices (id INTEGER PRIMARY KEY, totalAmount INTEGER, customer_id INTEGER);"
                "INSERT INTO invoices VALUES (1, 42, 7);"
            )
        print("Offline demo with invoices(id, totalAmount, customer_id)")
        ok = True
        for sql, expected in cases:
            result = repair_sqlite(sql, path)
            print(f"\n  input   {sql}")
            print(f"  output  {result.sql}")
            print(
                f"  {result.status}  empty={result.empty}  attempts={result.attempts}"
                f"  model_requests={result.model_requests}"
            )
            ok &= result.status == expected and not result.model_requests
        return 0 if ok else 1


def _render(result: RepairResult, as_json: bool) -> int:
    if as_json:
        data = asdict(result)
        if result.model_requests:
            data["total_tokens"] = result.total_tokens
        else:
            del data["prompt_tokens"], data["completion_tokens"]
        print(json.dumps(data))
    else:
        print(result.sql)
        print(
            f"{result.status}  empty={result.empty}  attempts={result.attempts}"
            f"  model_requests={result.model_requests}",
            file=sys.stderr,
        )
    if result.status == "unavailable":
        return 2
    return 0 if result.executable else 1


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        prog="postsqlfix", description="Inspect and repair one SQLite SELECT."
    )
    commands = parser.add_subparsers(dest="command", required=True)
    commands.add_parser("demo", help="Run three offline examples in a temporary database")
    repair = commands.add_parser(
        "repair", help="Read one query from --sql, --file or standard input"
    )
    repair.add_argument("database", type=Path, help="Existing SQLite database, opened read-only")
    source = repair.add_mutually_exclusive_group()
    source.add_argument("--sql", help="A single SELECT, including WITH queries")
    source.add_argument("--file", type=Path, help="Read a UTF-8 SQL file")
    repair.add_argument("--json", action="store_true", help="Print SQL and status as JSON")
    repair.add_argument(
        "--max-attempts", type=int, help="Optional total cap in addition to five attempts per state"
    )
    repair.add_argument(
        "--model", help="Opt in to sending prompts to this model via the optional SDK"
    )
    repair.add_argument("--question", default="", help="Optional context for repair")
    args = parser.parse_args(argv)
    if args.command == "demo":
        return _demo()

    try:
        sql = args.sql
        if args.file is not None:
            with args.file.open("r", encoding="utf-8-sig", newline="") as source_file:
                sql = source_file.read()
        if sql is None:
            if sys.stdin.isatty():
                parser.error("Supply --sql, --file or a query on standard input")
            sql = sys.stdin.read()
        result = repair_sqlite(
            sql,
            args.database,
            question=args.question,
            max_attempts=args.max_attempts,
            model=args.model,
        )
        return _render(result, args.json)
    except RepairServiceError as exc:
        print(f"postsqlfix: {exc}", file=sys.stderr)
    except (OSError, sqlite3.Error, UnicodeError):
        print("postsqlfix: check the input file, its encoding and database access", file=sys.stderr)
    except ValueError:
        print(
            "postsqlfix: expected an existing database, one SELECT, a positive budget"
            " and a nonempty model ID if supplied",
            file=sys.stderr,
        )
    return 2
