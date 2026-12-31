"""Branch-specific MySQL grouping retries after a rejected binding."""

import io
import unittest
from contextlib import redirect_stdout
from dataclasses import replace

from compare_grouping_mysql import SCHEMA

from postsqlfix.api.validator_api import verified_output
from postsqlfix.diagnostics.dialect.loader import load_dialect_config
from postsqlfix.repair.frame import check_frame
from postsqlfix.repair.mysql_group_feedback import GroupRetry, rebuild, union_probe
from postsqlfix.repair.repair_context import RepairContext
from postsqlfix.repair.repair_orchestrator import RepairOrchestrator
from postsqlfix.validation.validator import HierarchicalValidator

LEFT = "SELECT t.b, SUM(t.c) AS s FROM t WHERE t.c=-1"
RIGHT = "SELECT x.a, 0 AS s FROM t x"
PAIR = LEFT + " UNION ALL " + RIGHT
MSG = (
    "1140 (42000): In aggregated query without GROUP BY, expression #1 of SELECT list "
    "contains nonaggregated column 'psf.t.b'; this is incompatible with sql_mode=only_full_group_by"
)


class UnionEvidence(unittest.TestCase):
    def setUp(self):
        self.cfg = load_dialect_config("mysql", profile="beaver")
        self.val = HierarchicalValidator(SCHEMA, "mysql", dialect_config=self.cfg)

    def trial(self, draft=PAIR, receipt=MSG, budget=2, extra="", failed=False):
        original = draft.replace("t.b", "t.zz", 1)
        seen = []
        error = "1054 (42S22): Unknown column 't.zz' in 'field list'"

        class Model:
            def fix_sql(self, **kwargs):
                return draft + extra

        class Engine:
            def execute(self, sql):
                if sql == original:
                    return None, error
                seen.append(sql)
                if sql == draft:
                    return None, receipt
                return (None, "1064") if failed else ([(1, 2)], None)

        db = Engine()
        ctx = RepairContext("q", original, "psf", SCHEMA, execution_error=error)
        loop = RepairOrchestrator(
            db, "mysql", llm_client=Model(), dialect_config=self.cfg, k_max=budget
        )
        with redirect_stdout(io.StringIO()):
            final, _ = verified_output(original, error, loop.repair(ctx).current_sql, loop, db)
        self.assertNotIn(draft, [s.sql for s in loop.monitor.steps])
        self.assertLessEqual(loop.audit["attempts"], budget)
        if final == original:
            self.assertEqual(len(loop.monitor.steps), 1)
            self.assertIsNone(loop.last_verified_execution)
        return final, seen, loop

    def test_both_arms_and_order(self):
        for sql in (PAIR, RIGHT + " UNION ALL " + LEFT + " ORDER BY a"):
            final, seen, loop = self.trial(sql)
            self.assertEqual(" ".join(final.split()), sql.replace(LEFT, LEFT + " GROUP BY t.b"))
            self.assertEqual(seen, [sql, final])
            self.assertEqual([e["accepted"] for e in loop.audit["events"]], [False, True])

    def test_second_key_requires_local_analysis(self):
        sql = PAIR.replace("t.b,", "t.b, t.k,").replace("x.a,", "x.a, x.b,")
        final, seen, _ = self.trial(sql)
        self.assertIn("GROUP BY t.b, t.k", " ".join(final.split()))
        self.assertEqual(seen, [sql, final])
        src = sql.replace("t.b", "t.zz", 1)
        old = self.val.validate_sql(src).errors
        new = self.val.validate_sql(sql).errors
        probe = union_probe(old, new)
        self.assertIsNotNone(probe)
        narrow = replace(probe, sites=frozenset({("t", "b")}))
        self.assertIsNone(rebuild(GroupRetry(sql, (MSG,), narrow), SCHEMA, self.cfg))
        forged = replace(probe, path=(("expression", None),))
        self.assertIsNone(rebuild(GroupRetry(sql, (MSG,), forged), SCHEMA, self.cfg))
        for p in (None, narrow, forged, replace(probe, sites=probe.sites | {("t", "c")})):
            self.assertTrue(
                check_frame(
                    src,
                    final,
                    "mysql",
                    old,
                    allow_restructure=False,
                    certified_lift=False,
                    terminal=True,
                    schema=SCHEMA,
                    closing=(GroupRetry(sql, (MSG,), p), self.cfg),
                )
            )

    def test_skip_or_reject_without_publication(self):
        for opts in (
            dict(budget=1),
            dict(extra=" LIMIT 1"),
            dict(draft=PAIR.replace(" ALL", "")),
            dict(receipt=MSG.replace("#1", "#2")),
            dict(receipt=MSG.replace("1140", "1055")),
            dict(receipt=MSG.replace("t.b", "t.k")),
            dict(receipt="3024 timeout"),
            dict(draft=PAIR.replace(RIGHT, "SELECT t.b, 0 FROM t")),
            dict(failed=True),
        ):
            final, seen, _ = self.trial(**opts)
            self.assertIn("t.zz", final, opts)
            if "budget" in opts or "extra" in opts or " ALL " not in opts.get("draft", PAIR):
                self.assertFalse(seen, opts)
            self.assertLessEqual(seen.count(opts.get("draft", PAIR)), 1)
