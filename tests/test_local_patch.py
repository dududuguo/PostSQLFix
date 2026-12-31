"""Scoped proposals and extraction against the real analyzer and monitor."""

from contextlib import redirect_stdout
from io import StringIO
from unittest import TestCase
from unittest.mock import Mock

from postsqlfix.api.validator_api import verified_output
from postsqlfix.core.cqs import FormalSchema
from postsqlfix.repair.local_patch import local_patch
from postsqlfix.repair.repair_context import RepairContext
from postsqlfix.repair.repair_orchestrator import RepairOrchestrator
from postsqlfix.validation.validator import HierarchicalValidator


class LocalPatchTests(TestCase):
    def setUp(self):
        cols = {"t": {"a", "b", "priceTotal"}, "u": {"id", "c"}, "w": {"onlyname"}}
        self.schema = FormalSchema(set(cols), cols, {}, [], {})

    def propose(self, sql, draft=None, dialect="mysql"):
        errors = HierarchicalValidator(self.schema, dialect).validate_sql(sql).errors
        return local_patch(sql, errors, self.schema, dialect, draft)

    def run_one(self, sql, replies, budget=5, error=None, dialect="mysql"):
        client, db = Mock(), Mock()
        client.fix_sql.side_effect = replies
        db.execute.return_value = (None, error) if error else ([(1,)], None)
        context = RepairContext(
            "question", sql, "db", self.schema, dialect=dialect, execution_error="1054"
        )
        loop = RepairOrchestrator(
            db, dialect, llm_client=client, k_max=budget, max_candidates_per_state=5
        )
        with redirect_stdout(StringIO()):
            loop.repair(context)
        result = verified_output(sql, "1054", context.current_sql, loop, db)[0]
        return result, loop, client, db

    def test_spelling_preserves_tokens_and_repeated_sites(self):
        q = "SELECT x.price_total, 'x.price_total' FROM t x WHERE x.price_total>0 /* x.price_total */"
        for dialect, quote in (("sqlite", '"'), ("mysql", "`")):
            expected = q.replace("x.price_total,", f"x.{quote}priceTotal{quote},").replace(
                "x.price_total>", f"x.{quote}priceTotal{quote}>"
            )
            result, loop, client, db = self.run_one(q, [], dialect=dialect)
            self.assertEqual(expected, result)
            self.assertEqual(loop.audit["events"][0]["proposal"], "spelling")
            client.fix_sql.assert_not_called()
            db.execute.assert_called_once_with(expected)

    def test_one_complete_fk_endpoint_skips_model(self):
        fk = (("t", "b"), ("u", "id"))
        self.schema.foreign_keys = [fk]
        self.schema.primary_keys = {"u": {"id"}}
        self.schema.single_column_fks = frozenset([fk])
        for d, quote in (("mysql", "`"), ("sqlite", '"')):
            for eq in ("x.bad=y.id", "y.id=x.bad"):
                q = f"SELECT x.a FROM t x LEFT JOIN u y ON {eq} WHERE x.a>2"
                result, loop, client, db = self.run_one(q, [], dialect=d)
                self.assertEqual(result, q.replace("x.bad", f"x.{quote}b{quote}"))
                self.assertEqual(loop.audit["events"][0]["proposal"], "fk_endpoint")
                client.fix_sql.assert_not_called()
                db.execute.assert_called_once_with(result)

    def test_missing_proof_or_multiple_matching_keys(self):
        fk = (("t", "b"), ("u", "id"))
        other = (("t", "a"), ("u", "id"))
        self.schema.foreign_keys = [fk, other]
        self.schema.primary_keys = {"u": {"id"}}
        q = "SELECT x.a FROM t x JOIN u y ON x.bad=y.id"
        for singles in (None, frozenset(), frozenset([fk, other])):
            self.schema.single_column_fks = singles
            self.assertIsNone(self.propose(q))
        self.schema.single_column_fks = frozenset([fk])
        self.assertIsNone(self.propose(q + " OR y.id=x.a"))
        self.assertIsNone(self.propose(q + " WHERE x.bad > 2"))
        self.assertIsNone(self.propose(q.replace("y.id", "y.c")))
        self.assertIsNone(
            self.propose(q.replace("t x", "w z").replace("y.id", "y.id JOIN t x ON x.a=y.c"))
        )

    def test_sqlite_fk_metadata_does_not_split_composite_keys(self):
        import sqlite3
        from pathlib import Path
        from tempfile import TemporaryDirectory

        from postsqlfix.api.validator_api import get_schema
        from postsqlfix.core.utils import extract_sqlite_schema

        with TemporaryDirectory() as tmp:
            path = Path(tmp) / "db.sqlite"
            c = sqlite3.connect(path)
            c.executescript(
                "CREATE TABLE u(id INTEGER PRIMARY KEY, c INT, UNIQUE(id,c));"
                "CREATE TABLE t(a INT,b INT, FOREIGN KEY(a,b) REFERENCES u(id,c));"
            )
            c.close()
            self.schema = get_schema(extract_sqlite_schema(str(path)))
            self.assertEqual(self.schema.single_column_fks, frozenset())
            self.assertIsNone(
                self.propose("SELECT x.a FROM t x JOIN u y ON x.bad=y.id", dialect="sqlite")
            )

    def test_ambiguous_normalization_and_no_fuzzy_guess(self):
        self.schema.columns["t"].add("pri_ceTotal")
        self.assertIsNone(self.propose("SELECT t.price_total FROM t"))
        self.assertIsNone(self.propose("SELECT t.price_amount FROM t"))
        self.assertIsNone(self.propose("SELECT price_total FROM t"))
        self.assertIsNone(self.propose("SELECT x.bad FROM t x", "SELECT x.a FROM t x LIMIT 2"))

    def test_owner_shadowing_and_on_barrier(self):
        q = "SELECT x.c FROM t x JOIN u y ON x.a=y.id WHERE EXISTS (SELECT x.c FROM u x)"
        self.assertEqual(self.propose(q).sql, q.replace("x.c", "y.`c`", 1))
        self.assertIsNone(self.propose("SELECT x.a FROM t x JOIN u y ON x.c=y.c"))
        self.assertIsNone(
            self.propose("SELECT x.c FROM t x JOIN u y ON x.a=y.id JOIN u z ON x.b=z.id")
        )
        self.schema.columns["t"].add("id")
        self.assertIsNone(self.propose("SELECT x.c,id FROM t x JOIN u y ON x.a=y.id"))
        self.assertIsNone(self.propose("WITH q AS (SELECT x.price_total FROM t x) SELECT * FROM q"))

    def test_rejected_binding_cannot_export_other_changes(self):
        q = "SELECT x.bad FROM w x WHERE x.bad > 2"
        bad = "SELECT x.onlyname FROM w x WHERE x.onlyname > 1"
        self.assertIsNone(self.propose(q, "SELECT x.onlyname FROM w x WHERE 1=1"))
        result, loop, client, db = self.run_one(q, [bad])
        self.assertEqual(result, q.replace("x.bad", "x.`onlyname`"))
        self.assertEqual([e["accepted"] for e in loop.audit["events"]], [False, True])
        self.assertEqual(loop.audit["events"][1]["proposal"], "extract_binding")
        self.assertEqual(client.fix_sql.call_count, 1)
        db.execute.assert_called_once_with(result)

    def test_group_rebuilds_from_committed_sql(self):
        q = "WITH q AS (SELECT a FROM t WHERE b>1 GROUP BY b) SELECT a FROM q"
        draft = (
            q.replace("b>1", "b>2")
            .replace("GROUP BY b", "GROUP BY a,b")
            .replace("SELECT a FROM q", "SELECT 0 FROM q")
        )
        result, loop, _, db = self.run_one(q, [draft])
        self.assertEqual(result, q.replace("GROUP BY b", "GROUP BY b, `a`"))
        self.assertEqual(loop.audit["events"][-1]["proposal"], "extract_group")
        self.assertEqual([e["attempt"] for e in loop.audit["events"]], [1, 2])
        db.execute.assert_called_once_with(result)

    def test_no_stale_or_unbudgeted_extraction(self):
        q = "SELECT a FROM t GROUP BY b"
        draft = "SELECT a FROM t WHERE b=7 GROUP BY b,a"
        result, loop, _, db = self.run_one(q, [draft], budget=1)
        self.assertEqual(result, q)
        self.assertEqual(loop.audit["attempts"], 1)
        self.assertFalse(loop.monitor.resolved)
        db.execute.assert_not_called()
        ctx = RepairContext("question", "SELECT 9", "db", self.schema, dialect="mysql")
        loop.k_max = 2
        self.assertFalse(loop._attempt_local(self.propose(q, draft), ctx, None, None))
        self.assertEqual(loop.audit["attempts"], 1)

    def test_terminal_failure_is_never_published(self):
        q = "SELECT a FROM t GROUP BY b"
        draft = "SELECT a FROM t WHERE b=7 GROUP BY b,a"
        result, loop, _, db = self.run_one(
            q, [draft], budget=2, error="Error executing SQL: unknown column a"
        )
        self.assertEqual(result, q)
        self.assertEqual([e["accepted"] for e in loop.audit["events"]], [False, False])
        self.assertEqual(len(loop.monitor.steps), 1)
        self.assertFalse(loop.monitor.resolved)
        self.assertIsNone(loop.last_verified_execution)
        db.execute.assert_called_once()

    def test_ambiguous_or_expanded_group_draft_is_not_copied(self):
        q = "SELECT a FROM t GROUP BY b"
        for draft in (
            "SELECT a FROM t GROUP BY a,b,a",
            "SELECT a FROM t GROUP BY a",
            "SELECT a FROM t GROUP BY a,b WITH ROLLUP",
            "SELECT a FROM u GROUP BY b,a",
            "SELECT a FROM t GROUP BY b,a; SELECT 1",
        ):
            self.assertIsNone(self.propose(q, draft), draft)
        q = "SELECT a,priceTotal FROM t GROUP BY b"
        self.assertIsNone(self.propose(q, q + ",a,priceTotal"))

    def test_discard_bad_on_but_reject_role_changes(self):
        q = "SELECT x.a FROM t x JOIN u y ON x.b=y.id GROUP BY x.b"
        draft = q.replace("x.b=y.id", "x.a=y.c").replace("BY x.b", "BY x.a,x.b")
        self.assertEqual(self.propose(q, draft).sql, q + ", `x`.`a`")
        for modified in (
            draft.replace("JOIN", "LEFT JOIN"),
            draft.replace("u y", "u z"),
            draft.replace("u y", "w y"),
            draft.replace("t x", "t X"),
        ):
            self.assertIsNone(self.propose(q, modified))

    def test_multiple_independent_suggestions_need_selection(self):
        q = "SELECT x.zz,x.yy FROM w x WHERE x.onlyname>2"
        draft = "SELECT x.onlyname,x.onlyname FROM w x WHERE x.onlyname>1"
        self.assertIsNone(self.propose(q, draft))

    def test_menu_keeps_first_choice_and_extracts_only_witnessed_owner(self):
        q = "SELECT x.c FROM t x JOIN u y ON x.a=y.id WHERE x.a=3"
        draft = q.replace("x.c", "y.c").replace("=3", "=4")
        self.assertIsNone(self.propose(q, draft.replace("y.c", "y.id")))

        class Menu:
            structured_choices = True

            def fix_sql(self, **kw):
                return draft

            def choose_lookup(self, *args, **kwargs):
                raise AssertionError("The draft already witnessed the unique owner")

        db = Mock()
        db.execute.return_value = ([(1,)], None)
        ctx = RepairContext(
            "question", q, "db", self.schema, dialect="mysql", execution_error="1054"
        )
        loop = RepairOrchestrator(db, "mysql", llm_client=Menu(), k_max=2)
        with redirect_stdout(StringIO()):
            loop.repair(ctx)
        self.assertEqual([e["kind"] for e in loop.audit["events"]], ["llm", "auto"])
        self.assertEqual(loop.audit["events"][-1]["proposal"], "extract_qualifier")
        db.execute.assert_called_once_with(q.replace("x.c", "y.`c`"))

    def test_rejected_extraction_spends_state_budget(self):
        q = "SELECT a FROM t GROUP BY b"
        draft = "SELECT a FROM t WHERE a>2 GROUP BY b,a"
        db = Mock()
        db.execute.return_value = (None, "Error executing SQL: unknown column a")
        client = Mock()
        client.fix_sql.return_value = draft
        ctx = RepairContext(
            "question", q, "db", self.schema, dialect="mysql", execution_error="1054"
        )
        loop = RepairOrchestrator(db, "mysql", llm_client=client, max_candidates_per_state=2)
        with redirect_stdout(StringIO()):
            loop.repair(ctx)
        self.assertEqual(ctx.current_sql, q)
        self.assertEqual(loop.audit["stop"], "state_limit")
        self.assertEqual(client.fix_sql.call_count, 1)
        self.assertEqual(loop.audit["attempts"], 2)
