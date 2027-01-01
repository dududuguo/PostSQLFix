"""Source-derived plans must survive both the monitor and native SQLite."""

import sqlite3
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

from postsqlfix import FormalSchema, repair_sqlite
from postsqlfix.repair.dialects.sqlite import catalog_choices, catalog_patch
from postsqlfix.repair.repair_orchestrator import (
    HierarchicalValidator,
    RepairOrchestrator,
    SQLParser,
)


class SQLiteJointTests(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.path = Path(temp.name) / "joins.sqlite"
        self.db = sqlite3.connect(self.path)
        self.addCleanup(self.db.close)
        self.db.executescript("""
            PRAGMA foreign_keys=ON;
            CREATE TABLE offices(office_id INTEGER PRIMARY KEY);
            CREATE TABLE users(uid INTEGER PRIMARY KEY, name TEXT);
            CREATE TABLE membership(uid INT REFERENCES users(uid),
              office_id INT REFERENCES offices(office_id));
            CREATE TABLE visits(visit INTEGER PRIMARY KEY, office_id INT REFERENCES offices(office_id),
              score INT);
            INSERT INTO offices VALUES (10),(20);
            INSERT INTO users VALUES (1,'one'),(2,'two'),(3,'three');
            INSERT INTO membership VALUES (1,10),(2,20);
            INSERT INTO visits VALUES (41,10,40),(42,20,50),(43,20,60);
        """)
        self.schema = FormalSchema.from_connection(self.db, dialect="sqlite")
        self.validator = HierarchicalValidator(self.schema, dialect="sqlite")

    def errors(self, sql):
        return RepairOrchestrator._validate_sql(None, sql, SQLParser("sqlite"), self.validator)[
            "errors"
        ]

    def plan(self, sql, candidate=None):
        return catalog_patch(
            sql,
            self.errors(sql),
            self.schema,
            self.validator.dialect_config,
            candidate=candidate,
        )

    def deterministic(self, sql, expected):
        with self.assertRaises(sqlite3.Error):
            self.db.execute(sql).fetchall()
        with patch("postsqlfix.public.LLMClient.fix_sql", return_value="give up") as model:
            result = repair_sqlite(sql, self.path, max_attempts=1)
            self.assertEqual(result.status, "repaired", sql)
            self.assertEqual(result.attempts, 1)
            self.assertEqual(self.db.execute(result.sql).fetchall(), expected, result.sql)
            model.assert_not_called()
        return result.sql

    def test_chain_both_directions_and_qualified_uses(self):
        for on in (
            "v.office_id=u.office_id",
            "u.office_id=v.office_id",
            "v.uid=u.uid",
            "u.uid=v.uid",
        ):
            with self.subTest(on=on):
                query = (
                    f"SELECT v.visit FROM visits v INNER JOIN users u ON {on} WHERE u.name='one'"
                )
                self.deterministic(query, [(41,)])
        self.deterministic(
            "SELECT AVG(v.score) FROM visits v JOIN users u ON v.uid=u.uid WHERE v.uid=2",
            [(55.0,)],
        )

    def test_join_retains_valid_bare_name(self):
        self.deterministic(
            "SELECT office_id FROM offices WHERE score>45 GROUP BY office_id ORDER BY COUNT(score)",
            [(20,)],
        )

    def test_subquery_and_cte_propagate_the_same_hidden_field(self):
        self.deterministic(
            "SELECT b.visit FROM (SELECT office_id FROM offices) a "
            "JOIN (SELECT visit FROM visits WHERE score < 60) b ON a.office_id=b.office_id "
            "WHERE a.office_id=20",
            [(42,)],
        )
        self.deterministic(
            "WITH x AS (SELECT visit FROM visits WHERE score>40), y AS (SELECT visit FROM x) "
            "SELECT y.office_id,y.visit FROM y ORDER BY y.visit",
            [(20, 42), (20, 43)],
        )

    def test_correlated_export_and_repeated_outer_uses(self):
        self.deterministic(
            "SELECT x.visit FROM (SELECT visit FROM visits) x WHERE EXISTS "
            "(SELECT 1 FROM offices o WHERE o.office_id=x.office_id AND o.office_id=10)",
            [(41,)],
        )
        self.deterministic(
            "SELECT x.visit FROM visits x WHERE EXISTS "
            "(SELECT 1 FROM offices o WHERE o.office_id=x.bad AND x.bad=20) ORDER BY x.visit",
            [(42,), (43,)],
        )

    def test_group_and_order_resolve_to_one_key(self):
        self.deterministic(
            "SELECT office_id FROM offices o JOIN visits v ON o.office_id=v.office_id "
            "GROUP BY office_id ORDER BY office_id DESC",
            [(20,), (10,)],
        )

    def test_inverse_key_retains_all_matching_children(self):
        original = "SELECT v.visit FROM offices o JOIN visits v ON o.visit=v.visit "
        self.deterministic(original + "WHERE o.office_id=20 ORDER BY v.visit", [(42,), (43,)])
        self.deterministic(original + "WHERE o.office_id=10", [(41,)])
        self.db.execute("INSERT INTO visits VALUES(90,NULL,10)")
        self.db.commit()
        self.deterministic(original + "WHERE o.office_id=10", [(41,)])

    def test_missing_relay_does_not_remove_predicates(self):
        sql = (
            "SELECT v.visit FROM visits v JOIN bridge ON v.office_id=bridge.office_id "
            "JOIN offices o ON bridge.office_id=o.office_id WHERE o.office_id=20 ORDER BY v.visit"
        )
        fixed = self.deterministic(sql, [(42,), (43,)])
        self.assertIn("v.office_id=bridge.office_id", fixed)
        self.assertIn("bridge.office_id=o.office_id", fixed)
        for other in (
            sql.replace("o.office_id=20", "bridge.office_id=20"),
            sql.replace("JOIN bridge", "LEFT JOIN bridge"),
            sql.replace("bridge.office_id=o", "bridge.other=o"),
            sql.replace("v.office_id=", "v.visit="),
        ):
            with self.subTest(query=other):
                self.assertIsNone(self.plan(other))

    def test_only_complete_unique_equality_keys(self):
        self.db.executescript("""
            CREATE TABLE parent(id INTEGER PRIMARY KEY, code TEXT UNIQUE, alt TEXT, raw TEXT);
            CREATE UNIQUE INDEX some_rows ON parent(alt) WHERE alt IS NOT NULL;
            CREATE UNIQUE INDEX computed ON parent(lower(raw));
            CREATE TABLE child(k TEXT REFERENCES parent(code), quantity INTEGER);
            INSERT INTO parent VALUES(1,'key1',NULL,NULL), (2,NULL,NULL,NULL), (3,NULL,NULL,NULL);
            INSERT INTO child VALUES ('key1',3), (NULL,9);
        """)
        snap = FormalSchema.from_connection(self.db, dialect="sqlite", tables=["parent", "child"])
        keys = snap.dialect_metadata["comparison_keys"]
        self.assertEqual(set(keys), {"parent", "child"})
        self.assertEqual(set(keys["parent"]), {"id", "code"})
        self.assertNotIn("code", snap.dialect_metadata["total_keys"]["parent"])
        self.assertFalse(snap.grouping_keys)
        self.deterministic("SELECT id FROM parent WHERE quantity>1", [(1,)])

    def test_nullable_identity_and_non_unique_keys_cannot_authorize_an_image(self):
        self.db.executescript("""
            CREATE TABLE listings(code TEXT PRIMARY KEY, office_id REFERENCES offices(office_id));
            CREATE TABLE rating(score INTEGER, office_id REFERENCES offices(office_id));
        """)
        self.schema = FormalSchema.from_connection(self.db, dialect="sqlite")
        self.validator = HierarchicalValidator(self.schema, dialect="sqlite")
        for q in (
            "SELECT l.code FROM listings l JOIN offices o ON o.code=l.code",
            "SELECT r.score FROM offices o JOIN rating r ON o.score=r.score",
        ):
            self.assertIsNone(self.plan(q))

    def refresh(self, ddl):
        self.db.executescript(ddl)
        self.schema = FormalSchema.from_connection(self.db, dialect="sqlite")
        self.validator = HierarchicalValidator(self.schema, dialect="sqlite")

    def test_export_group_key_only(self):
        q = (
            "SELECT x.n,o.office_id FROM (SELECT COUNT(v.visit) AS n FROM visits v "
            "GROUP BY v.office_id HAVING COUNT(v.visit)>1) x JOIN offices o "
            "ON x.office_id=o.office_id"
        )
        result = self.deterministic(q, [(2, 20)])
        self.assertIn("GROUP BY v.office_id HAVING COUNT(v.visit)>1", result)
        for other in (
            q.replace("BY v.office_id", "BY v.visit"),
            q.replace("BY v.office_id", "BY v.office_id + 1"),
            q.replace("BY v.office_id", "BY v.office_id,v.visit"),
            q.replace("COUNT(v.visit) AS n", "DISTINCT COUNT(v.visit) AS n"),
            q.replace("x.n,o.office_id", "x.*"),
        ):
            with self.subTest(sql=other):
                self.assertIsNone(self.plan(other))

    def test_key_roles_and_combined_demand(self):
        self.refresh("""
            CREATE TABLE company(id INTEGER PRIMARY KEY, title TEXT);
            CREATE TABLE ledger(id INT REFERENCES company(id), amount INT);
            CREATE TABLE bills(id INT REFERENCES company(id), "bills date" TEXT);
            CREATE TABLE tax(rate INT, id INT REFERENCES company(id));
            INSERT INTO company VALUES (1,'Acme'),(2,'Other');
            INSERT INTO ledger VALUES (1,25),(2,50);
            INSERT INTO bills VALUES (1,'2024-06-07');
            INSERT INTO tax VALUES (9,1),(20,2);
        """)
        self.deterministic(
            "SELECT l.amount FROM ledger l JOIN bills b ON l.company_id=b.company_id",
            [(25,)],
        )
        self.deterministic(
            "SELECT c.title FROM bills b JOIN company c ON b.company_id=c.id "
            "WHERE b.date='2024-06-07'",
            [("Acme",)],
        )
        self.deterministic(
            "SELECT c.title FROM bills b JOIN company c ON b.company_id=c.id WHERE b.rate<10",
            [("Acme",)],
        )
        for q in (
            "SELECT l.amount FROM ledger l JOIN bills b ON l.company_id=b.other_id",
            "SELECT l.amount FROM ledger l JOIN bills b ON l.company_id=l.company_id",
            "SELECT l.amount FROM ledger l LEFT JOIN bills b ON l.company_id=b.company_id",
        ):
            with self.subTest(q=q):
                self.assertIsNone(self.plan(q))

    def test_fan_in_from_distinct_roles(self):
        self.refresh("""
            CREATE TABLE sales(sid INTEGER PRIMARY KEY, amount INT);
            CREATE TABLE managers(mid INTEGER PRIMARY KEY, department TEXT);
            CREATE TABLE rates(manager_id INT REFERENCES managers(mid), k INT PRIMARY KEY);
            CREATE TABLE purchases(sale_id INT REFERENCES sales(sid), rate_id INT REFERENCES rates(k));
            INSERT INTO managers VALUES(12,'Finance');
            INSERT INTO sales VALUES(80,250);
            INSERT INTO rates VALUES(12,16);
            INSERT INTO purchases VALUES(80,16),(80,16);
        """)
        key = " FROM purchases p JOIN rates r ON p.rate_id=r.k"
        sql = "SELECT p.amount,r.department" + key
        out = self.deterministic(sql, [(250, "Finance"), (250, "Finance")])
        self.assertIn(key, out)
        self.assertIsNone(self.plan(sql.replace("JOIN", "LEFT JOIN")))

    def test_hyphen_requires_two_missing_identifiers(self):
        self.refresh("""
            CREATE TABLE marks("raw-score" INTEGER, id INT, "raw-id" INT);
            INSERT INTO marks VALUES(42,1,35);
        """)
        q = "SELECT m.raw-score FROM marks m WHERE m.raw-score>15"
        self.deterministic(q, [(42,)])
        for invalid in (
            q.replace("raw-score", "raw - score"),
            q.replace("raw-score", "raw-id"),
            q.replace("raw-score", "raw-/*keep*/score"),
        ):
            self.assertIsNone(self.plan(invalid))

    def test_lift_keeps_the_same_group_and_filter(self):
        sql = "SELECT AVG(COUNT(v.visit)) AS n FROM visits v WHERE v.score>20 GROUP BY v.office_id"
        self.deterministic(sql, [(1.5,)])

    def test_qualified_spelling_and_versioned_menu(self):
        self.refresh("""
            CREATE TABLE ratings("ratings kind" TEXT, "test (low)" INT, "test (high)" INT);
            INSERT INTO ratings VALUES ('a',3,6),('b',4,5);
        """)
        self.deterministic("SELECT r.kind FROM ratings r ORDER BY r.kind", [("a",), ("b",)])
        q = 'SELECT r."ratings kind" FROM ratings r ORDER BY r.test ASC LIMIT 1'
        with patch("postsqlfix.public.LLMClient.fix_sql", return_value="give up") as model:
            repaired = repair_sqlite(
                q, self.path, question="Order by `test (high)`.", max_attempts=1
            )
            self.assertEqual(repaired.status, "repaired")
            self.assertEqual(self.db.execute(repaired.sql).fetchall(), [("b",)])
            model.assert_not_called()

    def test_count_parent_witness_retains_multiplicity(self):
        self.db.execute("INSERT INTO offices VALUES(30)")
        self.db.execute("INSERT INTO visits VALUES(46,20,50)")
        self.db.commit()
        q = "SELECT COUNT(office_id) FROM offices WHERE score>=50 AND office_id>5"
        fixed = self.deterministic(q, [(1,)])
        self.assertIn("EXISTS", fixed)
        self.assertIn("AND office_id>5", fixed)
        self.assertEqual(
            self.db.execute(
                "SELECT COUNT(o.office_id) FROM offices o JOIN visits v ON o.office_id=v.office_id "
                "WHERE v.score>=50 AND o.office_id>5"
            ).fetchall(),
            [(3,)],
        )
        for sql in (
            q.replace(" AND ", " OR "),
            q.replace("score>=50", "NOT (score>=50)"),
            q.replace("score>=50", "score>=office_id"),
            q.replace("score>=50", "score>=50 AND score<55"),
        ):
            plan = self.plan(sql)
            self.assertNotEqual(getattr(plan, "action", None), "count_witness")

    def test_count_roles_are_separate_options(self):
        q = "SELECT COUNT(o.office_id) FROM offices o WHERE o.score>45"
        menu = catalog_choices(q, self.errors(q), self.schema, self.validator.dialect_config)
        self.assertEqual(len(menu), 2)
        self.assertEqual({self.db.execute(p.sql).fetchone()[0] for p in menu}, {1, 2})
        self.assertIsNone(self.plan(q))
        for index, answer in enumerate(menu, 1):
            with patch("postsqlfix.public.LLMClient.fix_sql", return_value=f"Option {index}"):
                self.assertEqual(repair_sqlite(q, self.path, max_attempts=1).sql, answer.sql)
        for bad in ("Option 0", "Option 3", "Option 1: SELECT 1", "Option 2; SELECT 1"):
            with patch("postsqlfix.public.LLMClient.fix_sql", return_value=bad):
                self.assertEqual(repair_sqlite(q, self.path, max_attempts=1).sql, q)

    def test_unique_named_lookup_preserves_orphans_and_bags(self):
        self.refresh("""
            CREATE TABLE agents(agentId INTEGER PRIMARY KEY, city TEXT);
            CREATE TABLE contracts(ref INTEGER PRIMARY KEY, agentID INTEGER);
            INSERT INTO agents VALUES(1,'a'),(2,'b');
            INSERT INTO contracts VALUES(1,1),(2,1),(3,2);
        """)
        q = "SELECT c.city FROM contracts c WHERE c.ref>0"
        fixed = self.deterministic(q, [("a",), ("a",), ("b",)])
        self.assertIn("LEFT JOIN", fixed)
        self.db.execute("INSERT INTO contracts VALUES(4,99)")
        self.db.commit()
        self.assertEqual(self.db.execute(fixed).fetchall(), [("a",), ("a",), ("b",), (None,)])
        with patch("postsqlfix.public.LLMClient.fix_sql", return_value="give up") as model:
            result = repair_sqlite(q, self.path, max_attempts=1)
            self.assertEqual(result.sql, q)
            model.assert_called_once()
        self.assertIsNone(self.plan(q, fixed.replace("c.ref>0", "c.ref>1")))
        self.assertIsNone(self.plan(q, fixed.replace("LEFT JOIN", "JOIN")))

    def test_alternate_key_lookup_pins_the_good_operand(self):
        self.refresh("""
            CREATE TABLE regions(id INTEGER PRIMARY KEY, code TEXT NOT NULL UNIQUE, desc_ TEXT);
            CREATE TABLE tracks(num INT, regionCode TEXT);
            INSERT INTO regions VALUES (1,'a','a'),(2,'b','b');
            INSERT INTO tracks VALUES(4,'a'),(5,'a'),(6,'b');
        """)
        q = "SELECT t.num FROM tracks t JOIN regions r ON t.region_id=r.id WHERE r.code='a'"
        fixed = self.deterministic(q, [(4,), (5,)])
        self.assertIn("=r.id WHERE r.code='a'", fixed)
        self.assertIsNone(self.plan(q, fixed.replace("r.code='a'", "r.code='b'")))
        for bad in ("t.region_id=r.code", "t.wrong=r.id", "t.region_id=t.num"):
            sql = q.replace("t.region_id=r.id", bad)
            menu = catalog_choices(
                sql, self.errors(sql), self.schema, self.validator.dialect_config
            )
            self.assertFalse(any(p.action == "alternate_key" for p in menu))

    def test_reserved_role_and_filter_literal_are_independent(self):
        self.refresh("""
            CREATE TABLE "order"(n INTEGER PRIMARY KEY);
            CREATE TABLE names(k TEXT, phone TEXT);
            INSERT INTO "order" VALUES(7);
            INSERT INTO names VALUES ('order','911'),('other','000');
        """)
        q = "SELECT order.n FROM order WHERE order.n=7 AND 1 IN (SELECT 1 FROM names WHERE bad='order')"
        r = self.deterministic(q, [(7,)])
        self.assertIn("'order'", r)
        self.assertIn("order", r)
        self.assertIn("n=7", r)

    def test_report_alias_must_not_hide_second_owner(self):
        self.refresh('CREATE TABLE rating("rating note" TEXT);')
        q = "SELECT a.note FROM rating a JOIN rating b ON a.rowid=b.rowid ORDER BY a.note"
        self.assertIsNone(self.plan(q))

    def test_joined_value_witness_uses_real_join_membership(self):
        self.refresh("""
            CREATE TABLE depot(id INTEGER PRIMARY KEY, tag TEXT);
            CREATE TABLE parcel(id INTEGER PRIMARY KEY, site INT, label TEXT);
            INSERT INTO depot VALUES(1,'dock'), (2,'other');
            INSERT INTO parcel VALUES (20,1,'heavy'), (21,9,'dock');
        """)
        q = "SELECT p.id FROM parcel p JOIN depot d ON d.id=p.site WHERE p.unknown='dock'"
        fixed = self.deterministic(q, [(20,)])
        self.assertIn("d.id=p.site", fixed)
        self.assertIn("'dock'", fixed)
        self.db.execute("INSERT INTO parcel VALUES (22,2,'dock')")
        self.db.commit()
        with patch("postsqlfix.public.LLMClient.fix_sql", return_value="give up") as model:
            result = repair_sqlite(q, self.path, max_attempts=1)
            self.assertEqual(result.sql, q)
            model.assert_called_once()

    def test_shared_prefix_only_if_both_columns_match(self):
        q = (
            "SELECT u.uid FROM users u JOIN membership m ON m.uid=u.uid "
            "JOIN offices o ON u.uid=o.uid WHERE o.office_id=20"
        )
        self.deterministic(q, [(2,)])
        for variant in (
            q.replace("m.uid=u.uid", "m.office_id=u.uid"),
            q.replace("m.uid=u.uid", "m.uid=u.uid OR m.uid=1"),
            q.replace("JOIN membership", "LEFT JOIN membership"),
        ):
            result = self.plan(variant)
            self.assertNotEqual(getattr(result, "action", None), "shared_key")

    def test_hints_do_not_authorize_changes(self):
        self.refresh("""
            CREATE TABLE summary(code1 TEXT, code2 TEXT);
            INSERT INTO summary VALUES ('alpha','beta');
        """)
        q = "SELECT s.item_name, s.item_group FROM summary s"
        question = "Name refers to code2; group refers to code1."
        with patch("postsqlfix.public.LLMClient.fix_sql", return_value="give up") as model:
            r = repair_sqlite(q, self.path, question=question, max_attempts=1)
            self.assertEqual(r.status, "repaired")
            self.assertEqual(self.db.execute(r.sql).fetchall(), [("beta", "alpha")])
            self.assertIsNone(self.plan(q, r.sql + " WHERE 0"))
            model.assert_not_called()

    def test_no_lookup_when_text_keys_collapse_as_numbers(self):
        self.refresh("""
            CREATE TABLE target(ref TEXT UNIQUE, color TEXT);
            CREATE TABLE zones(zoneId INTEGER PRIMARY KEY, code TEXT);
            CREATE TABLE locations(id INTEGER PRIMARY KEY, z INT REFERENCES zones(zoneId));
            CREATE TABLE links(track INT REFERENCES target(ref), site INT REFERENCES locations(id));
            INSERT INTO target VALUES('01','red'),('1','blue');
            INSERT INTO zones VALUES(1,'west');
            INSERT INTO locations VALUES(1,1);
            INSERT INTO links VALUES(1,1);
        """)
        q = "SELECT l.color,p.code FROM links l JOIN locations p ON l.site=p.id"
        widened = (
            "SELECT t.color,z.code FROM links l JOIN locations p ON l.site=p.id "
            "JOIN target t ON l.track=t.ref JOIN zones z ON p.z=z.zoneId"
        )
        self.assertEqual(len(self.db.execute(widened).fetchall()), 2)
        self.assertIsNone(self.plan(q))
        self.assertIsNone(self.plan(q, widened))

    def test_simple_output_menu_does_not_grant_extra_edits(self):
        from postsqlfix.repair.dialects.sqlite.fields import projection_options

        q = "SELECT u.unknown FROM users u WHERE u.uid=1"
        options = projection_options(q, self.errors(q), self.schema)
        self.assertEqual(len(options), 2)
        with patch("postsqlfix.public.LLMClient.fix_sql", return_value="Option 1"):
            r = repair_sqlite(q, self.path, question="Which user?", max_attempts=1)
            self.assertEqual(self.db.execute(r.sql).fetchall(), [(1,)])
        for draft in ("Option 3", options[0].sql.replace("uid=1", "uid=2")):
            with patch("postsqlfix.public.LLMClient.fix_sql", return_value=draft):
                r = repair_sqlite(q, self.path, max_attempts=1)
                self.assertEqual(r.sql, q)

    def test_two_child_predicates_need_independent_roles(self):
        self.refresh("""
            CREATE TABLE bookings(office_id INT REFERENCES offices(office_id), seats INT);
            INSERT INTO bookings VALUES (10,1),(20,3),(20,4),(20,9);
        """)
        q = "SELECT COUNT(*) FROM offices WHERE score>=45 AND seats>2"
        fixed = self.deterministic(q, [(1,)])
        self.assertEqual(fixed.upper().count("EXISTS("), 2)
        # No single child satisfies both terms, despite individual witnesses.
        bad = "SELECT COUNT(*) FROM offices WHERE seats>6 AND seats<6"
        plan = self.plan(bad)
        if plan is not None:
            self.assertEqual(self.db.execute(plan.sql).fetchall(), [(0,)])
            self.assertNotEqual(plan.action, "count_witness")

    def test_named_field_keeps_the_first_open_proposal(self):
        q = "SELECT u.full_name FROM users u WHERE u.uid=1"
        good = q.replace("full_name", "name")
        with patch("postsqlfix.public.LLMClient.fix_sql", return_value=good) as model:
            result = repair_sqlite(
                q, self.path, question="What is the name of user 1?", max_attempts=1
            )
            self.assertEqual(result.sql, good)
            self.assertNotIn("Option 1:", model.call_args.kwargs["errors"])

    def test_no_projection_or_role_capture(self):
        for sql in (
            "SELECT x.office_id FROM (SELECT DISTINCT visit FROM visits) x",
            "SELECT x.office_id FROM (SELECT visit FROM visits GROUP BY visit) x",
            "SELECT x.office_id FROM (SELECT visit FROM visits LIMIT 1) x",
            "SELECT x.*,x.office_id FROM (SELECT visit FROM visits) x",
            "SELECT x.office_id FROM (SELECT visit FROM visits UNION ALL SELECT visit FROM visits) x",
            "WITH x AS (SELECT visit FROM visits) SELECT a.office_id FROM x a JOIN x b ON a.visit=b.visit",
            "WITH x(id) AS (SELECT visit FROM visits) SELECT x.office_id FROM x",
            "SELECT v.visit FROM visits v LEFT JOIN users u ON v.uid=u.uid",
            "SELECT * FROM visits v JOIN users u ON v.uid=u.uid",
            "SELECT v.visit FROM visits v JOIN users u ON v.uid=u.uid OR v.score=20",
            "SELECT v.visit FROM visits v JOIN users u ON v.uid=u.name",
            "SELECT v.visit FROM visits v JOIN users u ON v.uid=v.office_id",
            "SELECT v.visit FROM visits v JOIN users u ON v.uid=u.bad",
            "SELECT v.visit FROM visits v WHERE EXISTS (SELECT 1 FROM users v WHERE v.bad=v.uid)",
        ):
            with self.subTest(sql=sql):
                self.assertIsNone(self.plan(sql))

    def test_ambiguous_paths_require_an_explicit_selection(self):
        self.db.executescript("""
            CREATE TABLE contractors(uid INT REFERENCES users(uid),
              office_id INT REFERENCES offices(office_id));
            INSERT INTO contractors VALUES (1,20);
        """)
        self.schema = FormalSchema.from_connection(self.db, dialect="sqlite")
        self.validator = HierarchicalValidator(self.schema, dialect="sqlite")
        sql = "SELECT v.visit FROM visits v JOIN users u ON v.office_id=u.office_id WHERE u.uid=1"
        choices = catalog_choices(sql, self.errors(sql), self.schema, self.validator.dialect_config)
        self.assertEqual(len(choices), 2)
        self.assertIsNone(self.plan(sql))
        answer = next(p.sql for p in choices if '"membership"' in p.sql)
        with patch("postsqlfix.public.LLMClient.fix_sql", return_value=answer) as model:
            result = repair_sqlite(sql, self.path, max_attempts=1)
            self.assertEqual(result.sql, answer)
            self.assertIn('"contractors"', model.call_args.kwargs["errors"])
            self.assertEqual(self.db.execute(result.sql).fetchall(), [(41,)])
        for draft in (
            answer.replace("uid=1", "uid=2"),
            answer.split(" WHERE ")[0],
            answer + " UNION SELECT 42",
            "SELECT 1",
        ):
            with patch("postsqlfix.public.LLMClient.fix_sql", return_value=draft):
                result = repair_sqlite(sql, self.path, max_attempts=1)
                self.assertEqual(result.sql, sql)
                self.assertEqual(result.attempts, 1)
