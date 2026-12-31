"""A failed binding can need a 1055 even when the static checker notices it."""

import io
import unittest
from contextlib import redirect_stdout

from compare_grouping_mysql import SCHEMA

from postsqlfix.api.validator_api import verified_output
from postsqlfix.diagnostics.dialect.loader import load_dialect_config
from postsqlfix.repair.repair_context import RepairContext
from postsqlfix.repair.repair_orchestrator import RepairOrchestrator

QUERIES = (
    "SELECT q.c FROM (SELECT b, c, (SELECT MAX(m) FROM u WHERE n = b) AS x "
    "FROM t WHERE c = 1) q JOIN u GROUP BY m",
    "SELECT u.m FROM (SELECT a, NOW() AS x FROM t) q JOIN u ON u.k = q.x GROUP BY x",
)


def diagnostic(col):
    return (
        "Error executing SQL: 1055 (42000): Expression #1 of SELECT list is not in "
        f"GROUP BY clause and contains nonaggregated column '{col}' which is not "
        "functionally dependent on columns in GROUP BY clause; this is incompatible "
        "with sql_mode=only_full_group_by"
    )


class GroupContinuation(unittest.TestCase):
    def trial(
        self,
        q,
        *,
        committed=False,
        budget=2,
        receipt="valid",
        final_error=None,
        extra="",
        drift=False,
        enabled=True,
        state_limit=5,
    ):
        col = q.split()[1]
        bad = col[:2] + ("zz" if committed else q[-1])
        src = q.replace(col, bad, 1)
        draft = q + extra
        initial = f"Error executing SQL: 1054 (42S22): Unknown column '{bad}' in 'field list'"
        seen, calls = [], []

        class Engine:
            join_snapshot = 1

            def execute(self, sql):
                if sql == src:
                    return None, initial
                seen.append(sql)
                if sql == draft:
                    if drift:
                        self.join_snapshot += 1
                    if receipt is None:
                        return [(1,)], None
                    return None, diagnostic(col) if receipt == "valid" else receipt
                if sql.strip() == q + ", " + col and not final_error:
                    return [(1,)], None
                return None, final_error or "1064"

        class Model:
            def fix_sql(self, **kw):
                calls.append(1)
                return draft

        db = Engine()
        cfg = load_dialect_config("mysql", profile="beaver" if enabled else None)
        loop = RepairOrchestrator(
            db,
            "mysql",
            llm_client=Model(),
            dialect_config=cfg,
            max_candidates_per_state=state_limit,
            k_max=budget,
        )
        ctx = RepairContext("q", src, "psf", SCHEMA, execution_error=initial)
        with redirect_stdout(io.StringIO()):
            final, _ = verified_output(src, initial, loop.repair(ctx).current_sql, loop, db)
        self.assertLessEqual(loop.audit["attempts"], budget)
        return src, final, seen, calls, loop

    def test_uncommitted_draft_is_never_installed(self):
        for q in QUERIES:
            src, final, seen, calls, loop = self.trial(q)
            self.assertEqual(final.strip(), q + ", " + q.split()[1])
            self.assertEqual(seen, [q, final])
            self.assertEqual(calls, [1])
            self.assertEqual([s.sql for s in loop.monitor.steps], [src, final])
            self.assertEqual([e["accepted"] for e in loop.audit["events"]], [False, True])
            self.assertEqual(loop.audit["events"][-1]["proposal"], "group_feedback")

    def test_committed_tip_uses_ordinary_frame(self):
        for q in QUERIES:
            src, final, seen, calls, loop = self.trial(q, committed=True, state_limit=1)
            self.assertEqual(final.strip(), q + ", " + q.split()[1])
            self.assertEqual(seen, [q, final])
            self.assertEqual(calls, [1])
            self.assertEqual([s.sql for s in loop.monitor.steps], [src, q, final])
            self.assertEqual(loop.audit["accepted"], 2)

    def test_no_budget_or_grant_no_probe(self):
        for opts in (
            dict(budget=1),
            dict(state_limit=1),
            dict(enabled=False),
            dict(extra=" LIMIT 1"),
        ):
            src, final, seen, _, loop = self.trial(QUERIES[0], **opts)
            self.assertEqual(src, final)
            self.assertFalse(seen, opts)
            self.assertEqual(loop.audit["accepted"], 0)

    def test_wrong_or_stale_receipt_does_not_grant_a_key(self):
        for opts in (
            dict(receipt=None),
            dict(receipt="1055"),
            dict(receipt="3024 timeout"),
            dict(receipt=diagnostic("q.b")),
            dict(drift=True),
            dict(receipt=diagnostic("q.c").replace("#1", "#2")),
        ):
            src, final, seen, _, loop = self.trial(QUERIES[0], **opts)
            self.assertEqual(src, final)
            self.assertEqual(seen, [QUERIES[0]], opts)
            self.assertEqual(loop.audit["accepted"], 0)

    def test_terminal_failure_retains_original(self):
        for committed in (False, True):
            src, final, seen, _, loop = self.trial(
                QUERIES[0], committed=committed, final_error="1064"
            )
            self.assertEqual(len(seen), 2)
            self.assertEqual(src, final)
            self.assertIsNone(loop.last_verified_execution)
            self.assertEqual(loop.audit["attempts"], 2)
