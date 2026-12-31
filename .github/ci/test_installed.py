"""Run the installed distribution against a verified SQLite runtime."""

import os
import sqlite3
import unittest
from contextlib import closing
from importlib.metadata import distribution
from pathlib import Path

import postsqlfix

ROOT = Path(__file__).resolve().parents[2]
REQUIRED = {
    "test_schema_defaults.Defaults.test_catalog_view_keeps_the_repair_snapshot",
    "test_sqlite_sources.SQLiteSources.test_live_conditional_and_extrema",
    "test_sqlite_sources.SQLiteSources.test_sibling_cte_bindings",
    "test_sqlite_sources.SQLiteSources.test_rowid_must_be_exported",
    "test_structural_frame.StructuralFrameTests.test_identical_sibling_references_have_separate_grants",
    "test_monitor_identity.MonitorIdentityTests.test_cross_round_identity_and_retirement_are_branch_local",
    "test_monitor_runtime.MonitorRuntimeTests.test_malformed_or_stale_receipts_do_not_publish",
    "test_binding_lift.BindingLiftTests.test_real_fix_can_follow_the_lift",
    "test_loop_contract.LoopContract.test_initial_execution_wins_over_a_bad_hint",
}


def check_runtime():
    package = Path(postsqlfix.__file__).resolve()
    installed = distribution("postsqlfix").locate_file("postsqlfix/__init__.py").resolve()
    if package != installed or package.is_relative_to(ROOT / "src"):
        raise RuntimeError(f"Expected the installed wheel, imported {package}")
    with closing(sqlite3.connect(":memory:")) as db:
        version, source = db.execute("SELECT sqlite_version(), sqlite_source_id()").fetchone()
        if (
            version != os.environ["EXPECTED_SQLITE"]
            or source.split()[-1] != os.environ["SOURCE_ID"]
        ):
            raise RuntimeError(f"Unexpected SQLite build: {version} {source}")
        db.execute("CREATE TABLE t(x INTEGER)")
        schema = postsqlfix.FormalSchema.from_connection(db, dialect="sqlite")
        # Compare real overloads with validation, including both sides of each bound.
        for name in ("min", "max", "iif", "coalesce", "concat", "concat_ws"):
            for n in range(7):
                sql = f"SELECT {name}({','.join(['x'] * n)}) FROM t"
                try:
                    db.execute("EXPLAIN " + sql).fetchall()
                    valid = True
                except sqlite3.OperationalError as exc:
                    if "wrong number of arguments" not in str(exc):
                        raise
                    valid = False
                for mode in ("standard", "strict"):
                    errors = postsqlfix.validate(sql, schema, mode=mode).errors
                    if bool(errors) == valid:
                        raise AssertionError((version, mode, sql, valid, errors))
    print(f"SQLite {version} ({source}), package {package}", flush=True)


def test_ids(suite):
    for item in suite:
        if isinstance(item, unittest.TestSuite):
            yield from test_ids(item)
        else:
            yield item.id()


def run_suite():
    suite = unittest.defaultTestLoader.discover(str(ROOT / "tests"))
    ids = list(test_ids(suite))
    missing = REQUIRED.difference(ids)
    if missing:
        raise RuntimeError(f"Missing regression tests: {sorted(missing)}")
    if len(ids) < 827 or len(ids) != len(set(ids)):
        raise RuntimeError(
            f"Expected at least 827 distinct tests, got {len(set(ids))} of {len(ids)}"
        )
    result = unittest.TextTestRunner().run(suite)
    if not result.wasSuccessful() or result.testsRun != len(ids):
        raise SystemExit(1)
    if result.skipped or result.expectedFailures:
        raise SystemExit(
            f"Skipped or expected failures: {result.skipped}, {result.expectedFailures}"
        )


if __name__ == "__main__":
    check_runtime()
    run_suite()
