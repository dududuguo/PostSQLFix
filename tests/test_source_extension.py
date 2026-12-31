import io
import sqlite3
import unittest
from contextlib import redirect_stdout
from dataclasses import replace
from unittest.mock import Mock

from postsqlfix.analysis.mysql_extensions import profile_extensions, profile_suffixes
from postsqlfix.analysis.mysql_lookup import CompositeEdge, LookupEdge
from postsqlfix.core.cqs import FormalSchema
from postsqlfix.core.sql_parser import SQLParser
from postsqlfix.diagnostics.dialect.loader import load_dialect_config
from postsqlfix.repair.frame import check_frame
from postsqlfix.repair.mysql_close import exact_plan
from postsqlfix.repair.repair_context import RepairContext
from postsqlfix.repair.repair_orchestrator import RepairOrchestrator
from postsqlfix.repair.source_extension import proposal
from postsqlfix.validation.validator import HierarchicalValidator


class Picker:
    structured_choices = True

    def __init__(self, answer):
        self.answer = answer
        self.prompts = []
        self.calls = 0

    def fix_sql(self, **kw):
        self.calls += 1
        return "give up"

    def choose_lookup(self, prompt, temperature, *, option_count):
        self.prompts.append(prompt)
        assert option_count == 1
        return self.answer() if callable(self.answer) else self.answer


class BallotPicker(Picker):
    def choose_lookup(self, prompt, temperature, *, option_count):
        assert option_count == 2
        self.prompts.append(prompt)
        return self.answer() if callable(self.answer) else self.answer


class ExtensionTests(unittest.TestCase):
    q = "SELECT s.id,s.hours FROM sess s ORDER BY s.id"
    failure = "Error executing SQL: 1054 (42S22): Unknown column 's.hours' in 'field list'"
    rule = dict(
        sources=["sess"],
        target="facts",
        keys=[["id", "id"], ["yr", "yr"]],
        corroborate=["title", "title"],
        fields=["hours", "students"],
        role="same session",
        canonical=True,
    )

    def setUp(self):
        cols = {
            "sess": {"id", "yr", "title"},
            "facts": {"id", "yr", "title", "hours", "students"},
            "labels": {"yr", "name"},
        }
        self.sc = FormalSchema(
            set(cols), cols, {}, [], {(t, c): "int" for t in cols for c in cols[t]}
        )
        self.cfg = load_dialect_config("mysql", profile="beaver")
        self.val = HierarchicalValidator(self.sc, "mysql", dialect_config=self.cfg)
        self.db = sqlite3.connect(":memory:")
        self.addCleanup(self.db.close)
        self.db.executescript("""
          CREATE TABLE sess(id INT,yr INT,title INT);
          CREATE TABLE facts(id INT,yr INT,title INT,hours INT,students INT);
          CREATE TABLE labels(yr INT,name INT);
          INSERT INTO sess VALUES(1,1,10),(1,1,10),(2,2,20);
          INSERT INTO facts VALUES(1,1,10,3,4),(2,2,20,5,6),(2,1,10,100,200);
          INSERT INTO labels VALUES(1,15),(2,25);
        """)
        self.profile()

    def profile(self, *rules):
        self.sc.source_extensions = profile_extensions(
            self.sc, self.db.cursor(), rules or [self.rule]
        )

    def errors(self, q):
        return self.val.validate_sql(q).errors

    def plan(self, q):
        return proposal(q, self.errors(q), self.sc, self.cfg)

    def test_exact_bag_and_multifield(self):
        label = dict(
            sources=["sess"],
            target="labels",
            keys=[["yr", "yr"]],
            fields=["name"],
            canonical=True,
            role="same year",
        )
        self.profile(self.rule, label)
        q = (
            "WITH c AS (SELECT s.id,s.hours,s.students,s.name FROM sess AS s) "
            "SELECT id,hours,students,name FROM c ORDER BY id"
        )
        p = self.plan(q)
        self.assertTrue(p.automatic)
        self.assertEqual(p.sql.count("LEFT JOIN"), 2)
        self.assertEqual(
            self.db.execute(p.sql).fetchall(), [(1, 3, 4, 15), (1, 3, 4, 15), (2, 5, 6, 25)]
        )
        self.assertFalse(self.errors(p.sql))
        self.assertEqual(
            self.db.execute(self.plan("SELECT SUM(hours) FROM sess").sql).fetchone(), (11,)
        )

    def test_profile_conflict_fanout_and_nulls(self):
        self.db.execute("INSERT INTO facts VALUES(2,2,20,5,6)")
        self.profile()
        self.assertIsNone(self.plan(self.q))
        self.profile(dict(self.rule, distinct=True))
        self.assertEqual(len(self.db.execute(self.plan(self.q).sql).fetchall()), 3)
        self.db.execute("UPDATE facts SET title=90 WHERE id=2")
        self.profile(dict(self.rule, distinct=True))
        self.assertIsNone(self.plan(self.q))
        self.db.execute("DELETE FROM facts WHERE id=2")
        self.profile()
        p = self.plan(self.q)
        self.assertFalse(p.automatic)
        self.assertEqual(self.db.execute(p.sql).fetchall(), [(1, 3), (1, 3), (2, None)])
        self.assertIn("2/3", p.prompt(self.q, "total"))
        self.db.execute("INSERT INTO facts VALUES(2,2,20,NULL,6)")
        self.profile()
        self.assertFalse(self.plan(self.q).automatic)
        self.assertTrue(self.plan(self.q.replace("hours", "students")).automatic)

    def test_shadow_capture_and_ambiguity(self):
        for q in [
            "SELECT s.*,s.hours FROM sess s",
            "SELECT s.hours FROM sess s NATURAL JOIN labels l",
            "SELECT s.hours FROM sess s JOIN labels l USING(yr)",
            "SELECT s.id FROM sess s JOIN labels l ON s.hours=s.id",
            "SELECT s.id FROM sess s JOIN labels l ON s.hours=l.name OR s.id>0",
            "SELECT s.hours FROM sess s JOIN facts f ON s.id=f.id WHERE hours>3",
            "SELECT s.hours FROM sess s WHERE EXISTS (SELECT 1 FROM facts f WHERE hours>3)",
            "WITH facts AS (SELECT 2 AS hours) " + self.q,
            "SELECT s.hours FROM sess s WHERE s.missing=1",
            "SELECT s.hours FROM db.sess s",
        ]:
            self.assertIsNone(self.plan(q), q)
        self.assertIsNone(
            proposal(self.q, self.errors(self.q), self.sc, load_dialect_config("mysql"))
        )
        r = self.sc.source_extensions[0]
        self.sc.source_extensions += (replace(r, dimension=replace(r.dimension, role="other")),)
        self.assertIsNone(self.plan(self.q))

    def test_scope_and_join(self):
        q = "SELECT s.id FROM sess s JOIN labels d ON s.hours=d.name AND s.yr=d.yr"
        p = self.plan(q)
        self.assertTrue(p.in_on)
        self.assertFalse(p.automatic)
        self.assertTrue(p.sql.endswith(" ON s.hours=d.name AND s.yr=d.yr"))
        q = "SELECT s.hours FROM sess s UNION ALL SELECT s.hours FROM sess s"
        p = self.plan(q)
        self.assertEqual(p.sql.count("LEFT JOIN"), 2)
        self.assertEqual(len(self.db.execute(p.sql).fetchall()), 6)
        q = "SELECT s.hours FROM sess s WHERE EXISTS (SELECT 1 FROM facts s WHERE s.hours=5)"
        self.assertEqual(self.plan(q).sql.count("LEFT JOIN"), 1)
        q = "SELECT s.id FROM sess s WHERE EXISTS (SELECT 1 FROM labels l WHERE l.name>s.hours)"
        self.assertEqual(self.plan(q).sql.count("LEFT JOIN"), 1)

    def test_alternative_requires_independent_evidence(self):
        self.db.execute("DELETE FROM facts WHERE id=2 AND yr=1")
        self.sc.lookup_edges = (LookupEdge("sess", "id", "facts", "id", 3, 3),)
        self.assertEqual(self.errors(self.q)[0].error_type, "COLUMN_NOT_FOUND_NEEDS_JOIN")
        p = self.plan(self.q)
        self.assertTrue(p.alternate)
        self.assertFalse(p.automatic)
        self.assertIn("_pf_base.`yr` = _pf_dim0.`yr`", p.sql)
        es = self.errors(self.q)
        self.assertTrue(exact_plan(self.q, p.sql, es, self.sc, "source_extension", self.cfg))
        original = es[0].context["lookup_plans"][0]
        for changed in [
            replace(original, block=4),
            replace(original, alias="other"),
            replace(original, reference="s.id"),
            replace(original, column="students"),
            replace(original, edge=replace(original.edge, target="labels")),
        ]:
            es[0].context["lookup_plans"] = (changed,)
            self.assertIsNone(proposal(self.q, es, self.sc, self.cfg))
        es[0].context["lookup_plans"] = ()
        self.assertIsNone(proposal(self.q, es, self.sc, self.cfg))
        self.sc.source_extensions = tuple(
            replace(r, dimension=replace(r.dimension, keys=(("id", "id"),)))
            for r in self.sc.source_extensions
        )
        self.assertIsNone(self.plan(self.q))

    def test_declined_single_key_can_use_an_explicit_pair(self):
        class Pair(Picker):
            def choose_field(self, prompt, temperature):
                self.prompts.append(prompt)
                return self.answer

            def choose_lookup(self, prompt, *args, **kwargs):
                self.prompts.append(prompt)
                return 0

        self.db.execute("DELETE FROM facts WHERE id=2 AND yr=1")
        self.sc.lookup_edges = (LookupEdge("sess", "id", "facts", "id", 3, 3),)
        for k, answer, ok in [(1, 1, False), (2, 1, True), (2, 0, False)]:
            loop, ctx, c = self.exercise(answer, k=k, picker=Pair)
            self.assertEqual(ctx.current_sql != self.q, ok, loop.audit)
            self.assertEqual(loop.audit["attempts"], k)
            self.assertEqual(len(c.prompts), k)
            self.assertNotIn("s.yr = facts.yr", c.prompts[0])
            if k == 2:
                self.assertIn("s.yr = facts.yr", c.prompts[1])

    def test_catalog_suffix(self):
        fields = {"offering": {"subject", "code"}, "catalog": {"subject", "num"}}
        schema = FormalSchema(
            set(fields), fields, {}, [], {(t, c): "varchar(127)" for t in fields for c in fields[t]}
        )
        validator = HierarchicalValidator(schema, "mysql", dialect_config=self.cfg)
        rule = dict(
            sources=["offering"],
            references=["catalog"],
            identifier="subject",
            prefix="code",
            field="num",
        )
        cursor = Mock()
        for source, catalog, ok in [
            ((8, 8), (70, 70), True),
            ((8, 7), (70, 70), False),
            ((8, 8), (70, 69), False),
            ((8, 8), (0, 0), False),
        ]:
            cursor.fetchone.side_effect = [catalog, source]
            schema.source_extensions = profile_suffixes(schema, cursor, [rule])
            q = "SELECT x.num FROM offering x"
            p = proposal(q, validator.validate_sql(q).errors, schema, self.cfg)
            self.assertEqual(bool(p), ok)
            if p:
                self.assertFalse(p.automatic)
                self.assertNotIn("JOIN", p.sql)
                self.assertIn("SUBSTRING_INDEX(_pf_base.`subject`,'.',-1)", p.sql)
                self.assertIn("leading zeros", p.binary_prompt("subject number"))
                self.assertFalse(validator.validate_sql(p.sql).errors)

    def test_exact_frame(self):
        p = self.plan(self.q)
        es = self.errors(self.q)
        self.assertTrue(exact_plan(self.q, p.sql, es, self.sc, "source_extension", self.cfg))
        for candidate in (
            p.sql.replace("LEFT JOIN", "JOIN"),
            p.sql.replace("s.hours", "s.id"),
            p.sql.replace("ORDER BY s.id", ""),
            p.sql + " LIMIT 1",
        ):
            self.assertFalse(
                exact_plan(self.q, candidate, es, self.sc, "source_extension", self.cfg)
            )
        self.assertTrue(
            check_frame(
                self.q,
                p.sql,
                "mysql",
                es,
                allow_restructure=True,
                certified_lift=False,
                terminal=True,
                schema=self.sc,
                mysql_config=self.cfg,
            )
        )
        self.sc.source_extensions = ()
        self.assertFalse(exact_plan(self.q, p.sql, es, self.sc, "source_extension", self.cfg))

    def test_binding_then_group_uses_only_current_sites(self):
        self.sc.grouping_keys = {t: () for t in self.sc.columns}
        self.db.execute("INSERT INTO labels VALUES(10,1),(20,2)")
        sql = "SELECT d.yr,SUM(s.hours) FROM labels d JOIN sess s ON s.id=d.name ORDER BY d.yr"
        p = self.plan(sql)
        self.assertTrue(p.mixed)
        self.assertFalse(p.automatic)
        self.assertEqual(p.group.keys, (("d", "yr", "labels"),))
        self.assertIn("group by d.yr", p.binary_prompt("session hours per year"))
        self.assertIn("group by d.yr", p.last_option(1))
        self.assertFalse(self.errors(p.sql))
        self.assertEqual(self.db.execute(p.sql).fetchall(), [(10, 6), (20, 5)])
        es = self.errors(sql)
        self.assertTrue(exact_plan(sql, p.sql, es, self.sc, "source_extension", self.cfg))
        extra = p.sql.replace("GROUP BY `d`.`yr`", "GROUP BY `d`.`yr`,s.id")
        self.assertNotEqual(extra, p.sql)
        self.assertFalse(exact_plan(sql, extra, es, self.sc, "source_extension", self.cfg))
        group = next(e for e in es if e.error_type == "MYSQL_GROUP_INPUT")
        self.assertIsNone(proposal(sql, es + [group], self.sc, self.cfg))
        group.context["scope_path"] = (("with", None),)
        self.assertIsNone(proposal(sql, es, self.sc, self.cfg))
        group.context["scope_path"] = ()
        group.context["group_site"] = ("d", "name")
        self.assertIsNone(proposal(sql, es, self.sc, self.cfg))

    def test_no_stale_group_key_when_projection_changes_analysis(self):
        self.sc.grouping_keys = {t: () for t in self.sc.columns}
        sql = "SELECT s.yr,SUM(s.hours) FROM sess s"
        p = self.plan(sql)
        self.assertTrue(p.mixed)
        self.assertIsNone(p.group)
        self.assertNotIn("GROUP BY", p.sql)
        self.assertFalse(p.automatic)

    def test_projected_owner_is_local_and_visible(self):
        self.sc.grouping_keys = {t: () for t in self.sc.columns}
        self.sc.column_order = {t: tuple(sorted(cols)) for t, cols in self.sc.columns.items()}
        old = repr(self.sc)
        sql = "SELECT s.yr,SUM(s.hours) FROM sess s"
        p = self.plan(sql)
        self.assertEqual(p.group.keys, (("s", "yr", "sess"),))
        oracle = (
            "SELECT s.yr,SUM(f.hours) FROM sess s LEFT JOIN facts f "
            "ON s.id=f.id AND s.yr=f.yr GROUP BY s.yr"
        )
        self.assertCountEqual(self.db.execute(p.sql).fetchall(), self.db.execute(oracle).fetchall())
        self.assertEqual(repr(self.sc), old)
        # A second instance of this table is outside the extension. Even
        # with the same base-table name it must not acquire a virtual field.
        q = sql + " WHERE EXISTS (SELECT 1 FROM sess t WHERE t.id=1)"
        self.assertIsNone(self.plan(q).group)
        # A computed display value is not the raw grouping dimension.
        other = self.plan(sql.replace("s.yr,", "s.yr+1 AS next_yr,"))
        self.assertTrue(other is None or other.group is None)
        self.assertEqual(repr(self.sc), old)

    def test_atomic_group_choice_and_failed_receipt(self):
        self.sc.grouping_keys = {t: () for t in self.sc.columns}
        self.q = "SELECT d.yr,SUM(s.hours) FROM labels d JOIN sess s ON s.id=d.name"
        plan = self.plan(self.q)
        for reply, error, ok in [(1, None, True), (1, "1140 grouping", False), (0, None, False)]:
            loop, ctx, client = self.exercise(reply, new=error, k=5, repeat=True)
            self.assertEqual(ctx.current_sql, plan.sql if ok else self.q, loop.audit)
            self.assertEqual(loop.audit["attempts"], 5)
            self.assertEqual(loop.audit["accepted"], int(ok))
            self.assertEqual(len(loop.monitor.steps), 1 + int(ok))
            self.assertEqual(bool(loop.monitor.resolved), ok)
            self.assertEqual(bool(loop.last_verified_execution), ok)
            self.assertTrue(any("group by d.yr" in t for t in client.prompts))

    def exercise(self, answer, old=failure, new=None, k=1, repeat=False, picker=Picker):
        client = picker(answer)
        if repeat:
            client.fix_sql = Mock(return_value=self.q)
        engine = Mock()

        def execute(q):
            e = old if q == self.q else new
            return (None, e) if e else ([(1,)], None)

        engine.execute.side_effect = execute
        loop = RepairOrchestrator(
            engine,
            "mysql",
            llm_client=client,
            dialect_config=self.cfg,
            max_candidates_per_state=5,
            k_max=k,
        )
        ctx = RepairContext("session hours", self.q, "dw", self.sc, execution_error=old)
        with redirect_stdout(io.StringIO()):
            loop.repair(ctx)
        self.assertIsNone(getattr(loop, "_role_grant", None))
        self.assertLessEqual(loop.audit["attempts"], k)
        return loop, ctx, client

    def test_last_empty_slot_preserves_the_first_four(self):
        self.profile(dict(self.rule, canonical=False))
        loop, ctx, client = self.exercise(1, k=5, repeat=True)
        self.assertEqual(client.fix_sql.call_count, 4)
        self.assertEqual(len(client.prompts), 1)
        self.assertEqual(loop.audit["events"][-1]["attempt"], 5)
        self.assertEqual(ctx.current_sql, self.plan(self.q).sql)
        loop, ctx, _ = self.exercise(0, k=5, repeat=True)
        self.assertEqual(loop.audit["attempts"], 5)
        self.assertEqual(ctx.current_sql, self.q)

    def test_choose_last_with_existing_paired_option(self):
        self.profile(dict(self.rule, canonical=False))
        self.sc.composite_lookups = (
            CompositeEdge("sess", "id", "facts", "id", 3, 3, additional=(("yr", "yr"),)),
        )
        for choice, accepted, tail in [
            (1, True, False),
            (2, True, True),
            (0, False, False),
            (True, False, False),
            (3, False, False),
        ]:
            loop, ctx, c = self.exercise(choice, k=5, repeat=True, picker=BallotPicker)
            self.assertEqual(loop.audit["attempts"], 5)
            self.assertEqual(len(c.prompts), 1)
            self.assertIn("B. Supply all listed fields", c.prompts[0])
            self.assertEqual(bool(loop.last_verified_execution), accepted, loop.audit)
            self.assertEqual(ctx.current_sql == self.plan(self.q).sql, tail)

    def test_stale_last_ballot_cannot_commit(self):
        self.profile(dict(self.rule, canonical=False))
        self.sc.composite_lookups = (
            CompositeEdge("sess", "id", "facts", "id", 3, 3, additional=(("yr", "yr"),)),
        )

        def stale():
            self.sc.source_extensions = ()
            return 2

        loop, ctx, c = self.exercise(stale, k=5, repeat=True, picker=BallotPicker)
        self.assertIn("B. Supply all listed fields", c.prompts[0])
        self.assertEqual(ctx.current_sql, self.q)
        self.assertEqual(loop.audit["attempts"], 5)
        self.assertFalse(loop.last_verified_execution)

    def test_last_local_menu_rechecks_the_committed_tip(self):
        from unittest.mock import patch

        from postsqlfix.analysis.mysql_lookup import RebindPlan

        self.profile(dict(self.rule, canonical=False))
        original = "SELECT s.id,s.hours,s.bad FROM sess s ORDER BY s.id"
        tip = original.replace("s.bad", "s.title")
        first = self.failure.replace("s.hours", "s.bad")
        local = RebindPlan(0, "s.hours", "s", "sess", "yr")

        class Retry(Picker):
            def fix_sql(client, *args, **kwargs):
                return tip

            def choose_lookup(client, prompt, temperature, *, option_count):
                client.prompts.append(option_count)
                if option_count == 2:
                    self.assertIn("A. Block", prompt)
                    self.assertIn("B. Supply", prompt)
                    self.assertNotIn("Choose ONE local column correction", prompt)
                return client.answer if len(client.prompts) == 4 else None

        for vote, receipt, expected in [
            (0, self.failure, None),
            (1, self.failure, "local_retry"),
            (2, self.failure, "source_extension"),
            (2, first, None),
            (2, "3024 timeout", None),
            (2, None, None),
        ]:
            picker = Retry(vote)
            db = Mock()

            def execute(s):
                if s == original:
                    return None, first
                if s == tip and receipt is not None:
                    return None, receipt
                return [(1, 2, 3)], None

            db.execute.side_effect = execute
            loop = RepairOrchestrator(
                db,
                "mysql",
                llm_client=picker,
                dialect_config=self.cfg,
                max_candidates_per_state=5,
                k_max=None,
            )
            ctx = RepairContext(
                "session hours", original, "dw", self.sc, execution_error=first, max_iterations=2
            )
            menu = [local]
            with (
                redirect_stdout(io.StringIO()),
                patch("postsqlfix.repair.repair_orchestrator.retry_bindings", return_value=menu),
            ):
                loop.repair(ctx)
            if receipt == "3024 timeout":
                self.assertEqual(loop.audit["stop"], "unavailable")
                self.assertEqual(loop.audit["attempts"], 1)
                self.assertEqual(ctx.current_sql, tip)
                self.assertFalse(picker.prompts)
                self.assertIsNone(loop.last_verified_execution)
                continue
            self.assertEqual([e["attempt"] for e in loop.audit["events"]], [1, 1, 2, 3, 4, 5])
            self.assertEqual(picker.prompts, [1, 1, 1, 2 if receipt == self.failure else 1])
            self.assertEqual(loop.audit["events"][-1].get("proposal"), expected)
            self.assertEqual(bool(loop.last_verified_execution), bool(expected))
            self.assertIn(tip, [call.args[0] for call in db.execute.call_args_list])
            self.assertFalse(any(p is not local for p in menu))
            if expected == "source_extension":
                self.assertEqual(ctx.current_sql, self.plan(tip).sql)
            if expected is None:
                self.assertEqual(ctx.current_sql, tip)

    def test_binary_is_opt_in_and_requires_exact_one(self):
        class Binary(Picker):
            def choose_field(self, prompt, temperature):
                self.prompts.append(prompt)
                return self.answer

            def choose_lookup(self, *args, **kwargs):
                raise AssertionError("wrong choice protocol")

        self.profile(dict(self.rule, canonical=False))
        for choice in [1, True, "1", None, 0, 2]:
            loop, ctx, c = self.exercise(choice, k=2, picker=Binary)
            self.assertEqual(ctx.current_sql != self.q, type(choice) is int and choice == 1)
            self.assertEqual(loop.audit["attempts"], 2)
            self.assertEqual(len(c.prompts), 1)
            self.assertIn("s.hours", c.prompts[0])
            self.assertIn("1 or 0", c.prompts[0])

    def test_recheck_evidence_after_engine(self):
        engine = Mock()

        def execute(q):
            if q == self.q:
                return None, self.failure
            self.sc.source_extensions = ()
            return [(1,)], None

        engine.execute.side_effect = execute
        loop = RepairOrchestrator(
            engine, "mysql", llm_client=Picker(1), dialect_config=self.cfg, k_max=1
        )
        ctx = RepairContext("session hours", self.q, "dw", self.sc, execution_error=self.failure)
        with redirect_stdout(io.StringIO()):
            loop.repair(ctx)
        self.assertEqual(ctx.current_sql, self.q)
        self.assertIsNone(loop.last_verified_execution)
        self.assertEqual(loop.audit["attempts"], 1)
        self.assertEqual(loop.audit["accepted"], 0)

    def test_live_authority(self):
        loop, ctx, c = self.exercise(0)
        self.assertEqual(ctx.current_sql, self.plan(self.q).sql, loop.audit)
        self.assertFalse(c.prompts or c.calls)
        self.assertEqual(loop.audit["attempts"], 1)
        self.db.execute("DELETE FROM facts WHERE id=2")
        self.profile()
        # A free-form decline already consumed the only allowed proposal.
        limited, unchanged, no_menu = self.exercise(1, k=1)
        self.assertEqual(unchanged.current_sql, self.q)
        self.assertEqual(limited.audit["attempts"], 1)
        self.assertEqual(no_menu.prompts, [])
        for answer, old, new, ok in [
            (1, self.failure, None, True),
            (0, self.failure, None, False),
            (True, self.failure, None, False),
            (2, self.failure, None, False),
            (1, None, None, False),
            (1, self.failure, "1055", False),
            (1, "1054: Unknown column 'x.hours'", None, False),
        ]:
            loop, ctx, client = self.exercise(answer, old, new, k=2)
            self.assertEqual(ctx.current_sql != self.q, ok, loop.audit)
            if ok:
                self.assertIn("NONE", client.prompts[0])
                self.assertEqual(loop.audit["events"][-1]["proposal"], "source_extension")
            if answer == 0:
                self.assertEqual(loop.audit["attempts"], 2)
                ok, _ = loop._verify_repair_candidate(
                    self.q,
                    self.plan(self.q).sql,
                    ctx.validation_errors,
                    SQLParser("mysql"),
                    self.val,
                    True,
                    closing="source_extension",
                )
                self.assertFalse(ok)

    def test_receipts_changed_during_choice(self):
        self.profile(dict(self.rule, canonical=False))

        def stale():
            self.sc.source_extensions = ()
            return 1

        loop, ctx, _ = self.exercise(stale, k=2)
        self.assertEqual(ctx.current_sql, self.q)
        self.assertEqual(loop.audit["stop"], "stale_state")
