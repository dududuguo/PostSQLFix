"""Run fixed SQLite receipt tests with a pinned BRonen/sqlite-lean checkout."""

import argparse
import os
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
REV = "5b9091e8a3b6043f0f5b5d15f63c3ba6ed5dd547"


def check(repo, out):
    env = os.environ.copy()
    env["ELAN_TOOLCHAIN"] = (ROOT / "Kernel/lean-toolchain").read_text().strip()
    env["LEAN_PATH"] = str(out)
    prefix = Path(subprocess.check_output(["lean", "--print-prefix"], cwd=out, env=env,
                                          text=True).strip())
    env["PATH"] = str(prefix / "bin") + os.pathsep + env["PATH"]

    def run(*args):
        subprocess.run(args, cwd=out, env=env, check=True)

    # Build the recorded revision, independently of any edits in the checkout.
    for name in ["SQLite/FFI.lean", "native/sqliteffi.c", "native/sqlite3.c",
                 "native/sqlite3.h", "native/sqlite3ext.h"]:
        path = out / name
        path.parent.mkdir(exist_ok=True)
        path.write_bytes(subprocess.check_output(
            ["git", "-C", repo, "show", f"{REV}:{name}"], cwd=out
        ))

    run("lean", "-o", "SQLite/FFI.olean", "-c", "ffi.c", "SQLite/FFI.lean")
    run("lean", "-R", ROOT / "Dialects", "-o", "SQLiteReceipt.olean",
        "-c", "receipt.c", ROOT / "Dialects/SQLiteReceipt.lean")
    run("lean", "-R", ROOT.parent / "examples", "-c", "check.c",
        ROOT.parent / "examples/CheckSQLite.lean")
    cc = env.get("CC", "gcc" if os.name == "nt" else "cc")
    for name in ["sqliteffi", "sqlite3"]:
        run(cc, "-O1", "-I", prefix / "include", "-I", "native",
            "-c", f"native/{name}.c", "-o", f"{name}.o")
    exe = out / ("check.exe" if os.name == "nt" else "check")
    libs = ["-ldl", "-lpthread", "-lm"] if sys.platform.startswith("linux") else []
    run("leanc", "-o", exe, "check.c", "ffi.c", "receipt.c", "sqliteffi.o", "sqlite3.o", *libs)
    run(exe)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checkout", type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        check(args.checkout.resolve(), Path(tmp))
