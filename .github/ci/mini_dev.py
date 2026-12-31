"""Compile public BIRD Mini-Dev queries against temporary, empty tables."""

import hashlib
import json
import os
import re
import sqlite3
import time
import urllib.request
from contextlib import ExitStack, closing

from postsqlfix import FormalSchema, validate
from postsqlfix.repair.repair_executor import MySQLExecutor, PostgreSQLExecutor

BASE = "https://huggingface.co/datasets/birdsql/bird_mini_dev/resolve/5b256b5a9c17478f06ed6912612e9a14d17065c8/"
HASHES = {
    "mysql": (
        "5b02cc1dcef5d505687ed5e02964fe6c7708aa755e9abc70a17a1243f858e0ce",
        "4012f6afbcbe12733e64ac563192ff80d87a2664d55f41fe55a3bc71e15cfdc6",
    ),
    "postgresql": (
        "32b57c6e29601c6b6da629f38472c63b057279a14c4bb2678a20d4663a1d0799",
        "ff8b561724d8e643bc906434e9e612cc43a782a385764f1c288ffe82c73cbc2c",
    ),
    "sqlite": (
        "5176e324a72e80a8a37a12285596d123e0ba6c310dceaa9f13a1e413ee88ff5b",
        "926af2a0d1b47e5d0d15a7aa8a34d4721007f4550a881555b6a89496b54a2606",
    ),
}

# Public question IDs only. A new false positive fails even if another one disappears.
KNOWN_POSTGRES = {
    20,
    70,
    73,
    75,
    86,
    90,
    107,
    174,
    181,
    184,
    187,
    205,
    206,
    216,
    219,
    225,
    227,
    230,
    235,
    239,
    276,
    304,
    315,
    321,
    326,
    330,
    377,
    438,
    478,
}


def fetch(path, digest):
    for attempt in range(3):
        try:
            with urllib.request.urlopen(BASE + path, timeout=40) as response:
                data = response.read(2_000_000)
            break
        except OSError:
            if attempt == 2:
                raise
            time.sleep(3 * (attempt + 1))
    if hashlib.sha256(data).hexdigest() != digest:
        raise ValueError(f"Unexpected Mini-Dev file: {path}")
    return data


def tables(ddl):
    # Keep columns, native types and primary keys. FK order only matters for loading rows.
    for block in re.split(r"(?m)^\);", ddl.strip()):
        if not block.strip():
            continue
        header, *lines = block.strip().splitlines()
        name = header.split()[2]
        fields = [
            line.split("--", 1)[0].strip().rstrip(",")
            for line in lines
            if line.strip() and not line.strip().startswith("FOREIGN KEY")
        ]
        yield name, header + ",".join(fields) + ")"


def run(conn, engine):
    dialect = "postgresql" if engine == "postgres" else engine
    schema_hash, query_hash = HASHES[dialect]
    schemas = json.loads(fetch(f"baseline_inference/schemas/{dialect}.json", schema_hash))
    queries = [
        json.loads(line)
        for line in fetch(f"data/mini_dev_{dialect}.jsonl", query_hash).splitlines()
    ]
    if (
        sorted(q["question_id"] for q in queries) != list(range(500))
        or {q["db_id"] for q in queries} != schemas.keys()
    ):
        raise ValueError("Incomplete Mini-Dev split")
    flagged = set()
    rejected = set()
    with closing(conn.cursor()) as cur:
        for db, ddl in schemas.items():
            names = []
            for name, statement in tables(ddl):
                cur.execute(statement)
                names.append(name)
            schema = FormalSchema.from_connection(
                conn, dialect=engine, tables=[n[1:-1] for n in names]
            )
            for q in queries:
                if q["db_id"] != db:
                    continue
                sql = q["SQL"].strip().removesuffix(";")
                if not re.match(r"(?i)^(select|with)\b", sql) or ";" in sql:
                    raise ValueError(q["question_id"])
                errors = validate(sql, schema).errors
                try:
                    cur.execute("EXPLAIN " + sql)
                    cur.fetchall()
                except Exception as err:
                    # INTERSECT is unavailable on the 8.0.28 service.
                    if (
                        engine != "mysql"
                        or q["question_id"] != 152
                        or getattr(err, "errno", None) != 1064
                    ):
                        raise
                    if "SET_OPERATOR_UNSUPPORTED" not in {e.error_type for e in errors}:
                        raise AssertionError("Missed unsupported INTERSECT") from err
                    rejected.add(q["question_id"])
                else:
                    if errors:
                        flagged.add(q["question_id"])
            for name in names:
                cur.execute("DROP TABLE " + name)
    expected = (
        {152} if engine == "mysql" and os.environ.get("EXPECTED_VERSION") == "8.0.28" else set()
    )
    if rejected != expected:
        raise AssertionError(f"Unexpected engine rejections: {rejected}")
    print(
        f"BIRD Mini-Dev {engine}: 500 checked, engine errors {len(rejected)}, false positives {len(flagged)}"
    )
    if flagged:
        print(f"::warning::Mini-Dev {engine} false positives: {sorted(flagged)}")
    new = flagged - (KNOWN_POSTGRES if engine == "postgres" else set())
    if new:
        raise AssertionError(f"New false positives: {sorted(new)}")


if __name__ == "__main__":
    engine = os.environ["ENGINE"]
    with ExitStack() as stack:
        if engine == "sqlite":
            conn = stack.enter_context(closing(sqlite3.connect(":memory:")))
        else:
            cls = {"mysql": MySQLExecutor, "postgres": PostgreSQLExecutor}[engine]
            conn = stack.enter_context(
                cls(
                    dict(
                        host="127.0.0.1",
                        port=int(os.environ["DB_PORT"]),
                        user="tester",
                        password=os.environ["DB_PASSWORD"],
                        database="postsqlfix",
                    )
                )
            ).conn
            conn.autocommit = True
        run(conn, engine)
