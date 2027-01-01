"""SQLite repairs preserve the query text outside the identified fault."""

import sqlite3
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

from postsqlfix import FormalSchema, repair_sqlite
from postsqlfix.public import HierarchicalValidator, RepairOrchestrator, SQLParser
from postsqlfix.repair.dialects.sqlite import catalog_choices, catalog_patch
from postsqlfix.repair.dialects.sqlite.input import recover_body, restore_cte_header
from postsqlfix.repair.frame import check_frame


class SQLiteCompletionTests(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.path = Path(folder.name) / "roles.sqlite"
        self.db = sqlite3.connect(self.path)
        self.addCleanup(self.db.close)
        self.refresh("""
            CREATE TABLE notes(author_id INTEGER REFERENCES authors, page INTEGER);
            CREATE TABLE authors(author_id INTEGER PRIMARY KEY, given_name TEXT, "year-born" INTEGER);
            INSERT INTO authors VALUES(1,'A',2000), (2,'B',1989);
            INSERT INTO notes VALUES(1,1),(1,2),(2,3);
        """)

    def refresh(self, ddl):
        self.db.executescript(ddl)
        self.schema = FormalSchema.from_connection(self.db, dialect="sqlite")
        self.validator = HierarchicalValidator(self.schema, dialect="sqlite")
        self.cfg = self.validator.dialect_config

    def errors(self, sql):
        return RepairOrchestrator._validate_sql(None, sql, SQLParser("sqlite"), self.validator)[
            "errors"
        ]

    def plan(self, sql):
        return catalog_patch(sql, self.errors(sql), self.schema, self.cfg)

    def choices(self, sql):
        return catalog_choices(sql, self.errors(sql), self.schema, self.cfg)

    def select(self, sql):
        choices = self.choices(sql)
        self.assertEqual(len(choices), 1)
        with patch("postsqlfix.public.LLMClient.fix_sql", return_value="Option 1"):
            candidate = repair_sqlite(sql, self.path, max_attempts=1)
        self.assertEqual(candidate.status, "repaired")
        self.assertEqual(candidate.sql, choices[0].sql)
        return candidate.sql

    def check(self, src, expected):
        with patch("postsqlfix.public.LLMClient.fix_sql", side_effect=AssertionError) as model:
            result = repair_sqlite(src, self.path)
        model.assert_not_called()
        self.assertEqual(result.status, "repaired", result)
        self.assertEqual(self.db.execute(result.sql).fetchall(), expected)
        self.assertLessEqual(result.attempts, 1)
        return result.sql

    def denied(self, src, draft):
        reasons = check_frame(
            src,
            draft,
            "sqlite",
            self.errors(src),
            allow_restructure=False,
            certified_lift=False,
            terminal=True,
            schema=self.schema,
            adapter_config=self.cfg,
        )
        self.assertTrue(reasons, draft)

    def test_one_payload_preserves_conditions(self):
        sql = "SELECT page FROM notes WHERE page > 1 ORDER BY page"
        lead = "Select the page for 'A'. Here is the SQL query:  "
        note = " This query returns the requested pages."
        mark = "```"
        for raw in (
            lead + mark + "sql " + sql,
            lead + mark + "sql " + sql + " " + mark + note,
            sql + " " + mark + note + mark + "sql " + sql + " " + mark + note,
            '["Here is the SQL query: ' + mark + "sql " + sql + " " + mark + note + '"]',
        ):
            self.assertEqual(self.check(raw, [(2,), (3,)]), sql)

    def test_sibling_ctes_must_each_witness_the_join(self):
        self.refresh("""
            CREATE TABLE regions(reg INTEGER PRIMARY KEY);
            CREATE TABLE teams(tid INTEGER PRIMARY KEY, reg INTEGER REFERENCES regions);
            CREATE TABLE players(pid INTEGER PRIMARY KEY, tid INTEGER REFERENCES teams);
            INSERT INTO regions VALUES (1),(2);
            INSERT INTO teams VALUES (4,1),(5,2);
            INSERT INTO players VALUES (100,4),(101,4),(102,5);
        """)
        body = (
            " FROM teams t JOIN players p ON p.tid=t.tid "
            "JOIN regions r ON p.reg=r.reg WHERE r.reg IN (SELECT reg FROM relevant)"
        )
        sql = (
            "SELECT reg FROM regions WHERE reg=1), "
            f"a AS (SELECT COUNT(*) AS hits{body} AND p.pid>100), "
            f"b AS (SELECT COUNT(*) AS total{body}) "
            "SELECT hits::REAL / total::REAL FROM a,b"
        )
        fixed = self.check(sql, [(0.5,)])
        self.assertEqual(fixed.count('"t"."reg"'), 2)
        for changed in (
            fixed.replace("pid>100", "pid>99"),
            fixed.replace("=r.reg", "=p.tid", 1),
            fixed.replace("total AS REAL", "hits AS REAL"),
        ):
            self.denied(sql, changed)
        for modified in (
            sql.replace("p.tid=t.tid", "p.pid=t.tid", 1),
            sql.replace("JOIN regions", "LEFT JOIN regions", 1),
            sql.replace("p.reg=r.reg", "p.reg=r.reg OR p.pid=101", 1),
        ):
            draft = self.plan(modified)
            self.assertTrue(draft is None or "p.reg" in draft.sql)
            self.assertNotEqual(repair_sqlite(modified, self.path).status, "repaired")

    def test_sibling_column_needs_matching_declarations(self):
        self.refresh("""
            CREATE TABLE tasks (task INTEGER PRIMARY KEY, taskReviewCode INTEGER);
            INSERT INTO tasks VALUES (1, 4), (2, 6);
        """)
        sql = (
            "SELECT task FROM tasks WHERE taskCode=4), "
            "totalTaskReviewCode AS (SELECT COUNT(*) AS n FROM tasks WHERE taskCode=4) "
            "SELECT task, n FROM taskReviewCodes, totalTaskReviewCode"
        )
        fixed = self.check(sql, [(1, 1)])
        self.assertEqual(fixed.count('"taskReviewCode"'), 2)
        self.denied(sql, fixed.replace("=4", "=6", 1))
        self.assertNotEqual(
            repair_sqlite(sql.replace("totalTaskReviewCode", "stats"), self.path).status, "repaired"
        )

    def test_text_spelling_defaults_to_one_literal_and_can_be_disabled(self):
        from postsqlfix.api.validator_api import align_if_empty
        from postsqlfix.repair.feedback import EMPTY
        from postsqlfix.repair.repair_executor import SQLiteExecutor

        self.refresh("""
            CREATE TABLE tags(id INTEGER PRIMARY KEY, author_id INTEGER REFERENCES authors, tag TEXT);
            INSERT INTO tags VALUES(1,1,'Blue'),(2,1,'Blue'),(3,1,'O''Brien'),(4,2,'=');
        """)
        with SQLiteExecutor(
            {"database": str(self.path), "read_only": True, "first_result_only": True}
        ) as ex:
            for raw, stored, expected in (
                ("'blue'", "'Blue'", [(1,), (2,)]),
                ("'o''brien'", "'O''Brien'", [(3,)]),
                ("' = '", "'='", [(4,)]),
            ):
                source = (
                    "SELECT x.id FROM tags x JOIN authors a ON x.author_id=a.author_id "
                    f"WHERE x.tag={raw} AND a.author_id>0 ORDER BY x.id"
                )
                self.assertEqual(repair_sqlite(source, self.path).sql, source)
                self.assertEqual(
                    align_if_empty(source, EMPTY, ex, self.validator, match_spelling=False),
                    (source, "unchanged"),
                )
                actual, status = align_if_empty(source, EMPTY, ex, self.validator)
                self.assertEqual(status, "applied")
                self.assertEqual(actual, source.replace(raw, stored))
                self.assertEqual(self.db.execute(actual).fetchall(), expected)
                self.assertEqual(
                    align_if_empty(source, EMPTY, ex, self.validator, {"tags": ["id", "tag"]}),
                    (source, "unchanged"),
                )
                self.denied(source, actual)

    def test_spelling_requires_unique_value_and_fresh_receipts(self):
        from postsqlfix.api.validator_api import align_if_empty
        from postsqlfix.repair.feedback import EMPTY
        from postsqlfix.repair.repair_executor import SQLiteExecutor

        self.refresh("""
            CREATE TABLE labels(code TEXT PRIMARY KEY, tag TEXT, shade TEXT);
            INSERT INTO labels VALUES ('First','Blue','Dark'),('Other','BLUE','Light'),
                                      ('Third','Amber ',' Pale'),('Fourth','Gold','White'),
                                      ('Fifth','Gold ','White');
        """)
        with SQLiteExecutor(
            {"database": str(self.path), "read_only": True, "first_result_only": True}
        ) as ex:
            for condition in (
                "tag='blue'",
                "tag='Amber'",
                "shade='Pale'",
                "tag='gold'",
                "code='first'",
                "shade='drak'",
                "shade='dark' AND code='Other'",
                "shade='dark' OR tag='purple'",
                "NOT shade='Dark'",
                "shade='Dark'",
                "shade LIKE 'Dark'",
                "shade IN ('dark')",
                "lower(shade)='DARK'",
            ):
                source = "SELECT code FROM labels WHERE " + condition
                result, _ = align_if_empty(source, EMPTY, ex, self.validator, match_spelling=True)
                self.assertEqual(result, source)
            empty = "SELECT code FROM labels WHERE shade='dark'"
            self.assertEqual(
                align_if_empty(empty, "timeout", ex, self.validator, match_spelling=True),
                (empty, "skipped"),
            )
            execute = ex.execute

            def fail_late(text, *args, **kwargs):
                if text == empty.replace("'dark'", "'Dark'"):
                    return None, "database is locked"
                return execute(text, *args, **kwargs)

            with patch.object(ex, "execute", side_effect=fail_late):
                self.assertEqual(
                    align_if_empty(empty, EMPTY, ex, self.validator, match_spelling=True)[0], empty
                )

    def test_conflicting_payloads(self):
        lead = "Select the results. Here is the SQL query: "
        note = " This query returns a count. "
        for raw in (
            "SELECT 1 ```" + note + "```sql SELECT 2 ```",
            "SELECT 1 ```" + note + "```sql SELECT 1 ``` WHERE 0",
            lead + "```sql SELECT 1; SELECT 2 ```",
            lead + "```sql DELETE FROM notes ```",
            lead + "```sql SELECT 1 ``` UNION SELECT 2",
            "SELECT page FROM notes; Here is the SQL query: ```sql SELECT 2 ```",
        ):
            self.assertIsNone(recover_body(raw, extended=True), raw)

    def test_cte_header_recovers_only_the_missing_prefix(self):
        sql = (
            "SELECT page FROM notes WHERE page>1), "
            "counted AS (SELECT count(*) AS n FROM recent) "
            "SELECT n FROM counted WHERE n<4"
        )
        actual = self.check(sql, [(2,)])
        self.assertEqual(actual, 'WITH "recent" AS (' + sql)
        for draft in (actual.replace("page>1", "page>0"), actual.replace("n<4", "n>4")):
            self.denied(sql, draft)
        repeated = (
            "SELECT page FROM notes) SELECT a.page FROM v a JOIN v b ON a.page=b.page ORDER BY 1"
        )
        self.check(repeated, [(1,), (2,), (3,)])

    def test_cte_missing_or_ambiguous_witness(self):
        for sql in (
            "SELECT page FROM notes) SELECT page FROM notes",
            "SELECT page FROM notes) SELECT * FROM a, b",
            "SELECT page FROM x) SELECT page FROM x",
            "SELECT page FROM notes) SELECT page FROM x; SELECT 1",
            "SELECT page FROM notes) SELECT page FROM main.other",
            "SELECT 1) SELECT 2",
            "SELECT 1), unused AS (SELECT 1) SELECT * FROM only_one",
            "SELECT 1), notes AS (SELECT 2) SELECT * FROM notes, other",
            "SELECT 1), x AS (SELECT * FROM y), y AS (SELECT * FROM z) SELECT * FROM x",
        ):
            self.assertIsNone(restore_cte_header(sql, self.schema), sql)

    def test_implicit_single_key_is_complete_only(self):
        self.refresh("""
            CREATE TABLE pair(a INT,b INT,PRIMARY KEY(a,b));
            CREATE TABLE partial(x INT REFERENCES pair);
            CREATE TABLE split(x INT,y INT,FOREIGN KEY(x,y) REFERENCES pair);
            CREATE TABLE no_key(x INT UNIQUE);
            CREATE TABLE orphan(x INT REFERENCES no_key);
        """)
        self.assertEqual(
            self.schema.single_column_fks,
            {(("notes", "author_id"), ("authors", "author_id"))},
        )
        self.check("SELECT page FROM notes WHERE given_name='A' ORDER BY page", [(1,), (2,)])

    def test_joined_hyphen_requires_two_unbound_components(self):
        sql = "SELECT a.year-born FROM authors a JOIN notes n ON n.author_id=a.author_id WHERE n.page=1"
        self.check(sql, [(2000,)])
        self.refresh("ALTER TABLE notes ADD COLUMN born INT")
        self.assertIsNone(self.plan(sql))

    def test_domain_witness_and_image(self):
        self.refresh("""
            CREATE TABLE regions(code TEXT UNIQUE NOT NULL);
            CREATE TABLE labels(regionCode TEXT REFERENCES regions(code), description TEXT);
            CREATE TABLE cities(sid TEXT UNIQUE NOT NULL, regionCode TEXT, zone TEXT);
            CREATE TABLE links(sid TEXT REFERENCES cities(sid));
            INSERT INTO regions VALUES('a'),('b');
            INSERT INTO labels VALUES('a','l1'),('a','l2'),('b','l3'),(NULL,'none');
            INSERT INTO cities VALUES('x','a','north'),('y','a','south'),('z',NULL,'north');
            INSERT INTO links VALUES('x'),('x'),('y'),('z');
        """)
        sql = "SELECT c.sid FROM cities c JOIN regions r ON c.code=r.code WHERE r.code='a'"
        fixed = self.select(sql)
        self.assertCountEqual(self.db.execute(fixed), [("x",), ("y",)])
        self.denied(sql, fixed.replace("r.code='a'", "r.code='b'"))
        self.assertFalse(self.choices(sql.replace("c.code", "c.unknown")))
        sql = (
            "SELECT c.sid, l.description FROM cities c LEFT JOIN labels l ON c.sid=l.sid "
            "ORDER BY c.sid, l.description"
        )
        fixed = self.select(sql)
        self.assertIn("ON c.sid=l.sid", fixed)
        self.assertEqual(
            self.db.execute(fixed).fetchall(),
            [("x", "l1"), ("x", "l2"), ("y", "l1"), ("y", "l2"), ("z", None)],
        )
        self.denied(sql, fixed.split(" ORDER")[0])
        self.assertFalse(self.choices(sql.replace("c.sid, l.description FROM", "* FROM")))
        q = "SELECT x.sid FROM links x JOIN labels l ON x.sid=l.sid WHERE x.zone='north'"
        fixed = self.select(q)
        self.assertEqual(self.db.execute(fixed).fetchall(), [("x",)] * 4)
        self.assertFalse(self.choices(q.replace(" JOIN ", " LEFT JOIN ")))

    def test_nonunique_carrier_is_insufficient(self):
        self.refresh("""
            CREATE TABLE regions(code TEXT UNIQUE);
            CREATE TABLE labels(regionCode TEXT REFERENCES regions(code), txt TEXT);
            CREATE TABLE cities(sid TEXT, regionCode TEXT);
        """)
        q = "SELECT l.txt FROM cities c JOIN labels l ON c.sid=l.sid"
        self.assertFalse(self.choices(q))
        self.refresh("CREATE UNIQUE INDEX partial ON cities(sid) WHERE regionCode IS NOT NULL")
        self.assertFalse(self.choices(q))

    def test_multiple_filter_lookups(self):
        self.refresh("""
            CREATE TABLE buyers(buyerId INTEGER PRIMARY KEY, zone TEXT);
            CREATE TABLE agents(agentId INTEGER PRIMARY KEY, surname TEXT);
            CREATE TABLE sales(buyerId INTEGER, agentId INTEGER, price INTEGER);
            INSERT INTO buyers VALUES(1, 'S');
            INSERT INTO agents VALUES(2, 'Snow');
            INSERT INTO sales VALUES(1, 2, 10),(1, 2, 5),(3, 2, 7),(1, NULL, 8);
        """)
        sql = "SELECT SUM(price) FROM sales WHERE zone='S' AND surname='Snow'"
        fixed = self.select(sql)
        self.assertEqual(self.db.execute(fixed).fetchone(), (15,))
        self.denied(sql, fixed.replace("SUM(price)", "SUM(0)"))
        self.assertFalse(self.choices(sql.replace(" AND ", " OR ")))

    def test_repeated_observations_count_each_association_once(self):
        self.refresh("""
            CREATE TABLE panels(panel INTEGER PRIMARY KEY, label TEXT);
            CREATE TABLE reviews(
                panel INTEGER REFERENCES panels,
                reviewer_1 INTEGER REFERENCES authors,
                reviewer_2 INTEGER REFERENCES authors
            );
            INSERT INTO panels VALUES(9,'X'),(10,'Y');
            INSERT INTO reviews VALUES(9,1,2),(9,1,2),(9,2,1),(10,1,NULL),(NULL,1,1);
        """)
        q = (
            "SELECT a.given_name, p.label FROM authors a JOIN panels p "
            "ON a.panel=p.panel ORDER BY p.label, a.given_name"
        )
        self.assertIsNone(self.plan(q))
        options = self.choices(q)
        self.assertEqual([p.action for p in options], ["joint_path", "joint_path", "membership"])
        with patch("postsqlfix.public.LLMClient.fix_sql", return_value="Option 3"):
            sql = repair_sqlite(q, self.path, max_attempts=1).sql
        self.assertEqual(sql, options[2].sql)
        self.assertEqual(self.db.execute(sql).fetchall(), [("A", "X"), ("B", "X"), ("A", "Y")])
        self.denied(q, sql.replace(" UNION ", " UNION ALL "))
        self.assertFalse(self.choices(q.replace("a.panel", "a.unknown")))
        self.assertFalse(self.choices(q.replace("JOIN", "LEFT JOIN")))
        with patch("postsqlfix.public.LLMClient.fix_sql", return_value="give up"):
            self.assertEqual(repair_sqlite(q, self.path).sql, q)

    def test_lexical_issues_preserve_cast_operand_and_table_role(self):
        self.refresh('CREATE TABLE "group"(n INT); INSERT INTO "group" VALUES(2);')
        q = "SELECT g.n::REAL / 4 FROM group g WHERE g.n=2"
        self.check(q, [(0.5,)])
        self.assertFalse(self.errors("SELECT 'group', 'x::REAL' FROM notes /* x::REAL */"))
        self.assertFalse(self.errors('SELECT g.n FROM "group" g'))
        self.assertIsNone(self.plan("SELECT foo()::REAL FROM notes"))
        self.denied(q, 'SELECT CAST(g.n AS REAL) / 8 FROM "group" g WHERE g.n=2')

    def test_out_of_scope_order_diagnosis_creates_no_new_edit(self):
        from dataclasses import replace

        q = "SELECT page FROM notes ORDER BY authors.given_name"
        err = self.errors(q)
        report = next(e for e in err if e.component == "ORDER_BY" and not e.context)
        anchored = [e for e in err if e is not report]
        self.assertTrue(anchored)
        self.assertIsNone(catalog_patch(q, [report], self.schema, self.cfg))
        self.assertIsNone(
            catalog_patch(
                q, [*anchored, replace(report, replacement="other")], self.schema, self.cfg
            )
        )
        self.assertTrue(self.choices(q) or self.plan(q))

    def test_dictionary_preserves_multiplicity_and_original_filter(self):
        self.refresh("""
            CREATE TABLE subjects(faculty TEXT);
            INSERT INTO subjects VALUES('a'),('b'),('a'),(NULL);
        """)
        sql = (
            "SELECT COUNT(*) FROM subjects s JOIN faculty f "
            "ON s.faculty=f.faculty_name WHERE f.faculty_name='a'"
        )
        fixed = self.select(sql)
        self.assertEqual(self.db.execute(fixed).fetchone(), (2,))
        self.assertFalse(self.choices(sql.split(" WHERE")[0]))
        self.assertFalse(self.choices(sql.replace("faculty_name", "owner")))
        self.denied(sql, fixed.replace("DISTINCT ", ""))
        self.denied(sql, fixed.replace("='a'", "='b'"))

    def test_evidence_can_rank_a_date_but_cannot_rewrite_a_filter(self):
        self.refresh("""
            CREATE TABLE records(posted DATE, revised DATETIME, code TEXT);
            CREATE TABLE archive(creationDate DATE);
            INSERT INTO records VALUES('2020-04-03','2021-01-01','x');
        """)
        sql = "SELECT code FROM records WHERE creationDate LIKE '2020-04-03%'"
        evidence = "The publication date is posted LIKE '2020-04-03%'."
        with patch("postsqlfix.public.LLMClient.fix_sql", return_value="give up"):
            fixed = repair_sqlite(sql, self.path, question=evidence, max_attempts=1)
            self.assertEqual(fixed.status, "repaired")
            self.assertEqual(self.db.execute(fixed.sql).fetchall(), [("x",)])
            for hint in (
                evidence.replace("03%", "04%"),
                evidence.replace("posted", "code"),
                evidence + evidence.replace("posted", "revised"),
            ):
                self.assertEqual(
                    repair_sqlite(sql, self.path, question=hint, max_attempts=1).sql, sql
                )
        self.denied(sql, fixed.sql.replace("LIKE", "NOT LIKE"))
        self.denied(sql, fixed.sql.replace("2020-", "2021-"))

    def test_two_slots_require_one_witness_even_with_duplicate_rows(self):
        self.refresh("""
            CREATE TABLE rounds(rid INTEGER PRIMARY KEY, kind TEXT);
            CREATE TABLE pairs(rid INTEGER REFERENCES rounds, author_id INTEGER REFERENCES authors,
                author_id2 INTEGER REFERENCES authors);
            INSERT INTO rounds VALUES(1,'A'),(2,'B');
            INSERT INTO pairs VALUES(1,1,1),(1,2,2),(2,1,2),(2,1,2),(2,NULL,2);
        """)
        sql = (
            "SELECT r.kind FROM authors a JOIN authors b ON a.author_id<b.author_id "
            "JOIN rounds r ON a.author_id=r.author_id1 AND b.author_id=r.author_id2"
        )
        chosen = self.select(sql)
        self.assertEqual(self.db.execute(chosen).fetchall(), [("B",)])
        self.assertEqual(chosen.count(" IN ("), 1)
        self.denied(sql, chosen.replace('"author_id2"', '"author_id"'))
        self.assertFalse(self.choices(sql.replace(" AND ", " OR ")))
        self.assertFalse(self.choices(sql.replace("r.author_id2", "r.author_id3")))
        left = self.select(sql.replace("JOIN rounds", "LEFT JOIN rounds"))
        self.assertEqual(self.db.execute(left).fetchall(), [("B",)])
        self.db.execute("DELETE FROM pairs WHERE rid=2")
        self.assertEqual(self.db.execute(left).fetchall(), [(None,)])

    def test_coordinated_read_cannot_split_between_owners(self):
        self.refresh("""
            CREATE TABLE samples(author_id INT REFERENCES authors, "Lab Value" INT);
            INSERT INTO samples VALUES(1,10),(1,10),(2,25);
        """)
        q = "SELECT COUNT(*) FROM authors a WHERE a.Lab_Value<>25"
        plans = self.choices(q)
        self.assertEqual([p.action for p in plans], ["joint_path", "count_choice"])
        self.assertEqual([self.db.execute(p.sql).fetchone()[0] for p in plans], [2, 1])
        self.denied(q, plans[1].sql.replace("25", "24"))

    def test_both_scopes_must_bind_their_own_reference(self):
        self.refresh("""
            CREATE TABLE marks(author_id INTEGER REFERENCES authors, score INTEGER);
            INSERT INTO marks VALUES(1,2),(2,5);
        """)
        q = "SELECT given_name FROM authors WHERE score=(SELECT MAX(score) FROM authors)"
        fixed = self.check(q, [("B",)])
        self.assertEqual(fixed.count('JOIN "marks"'), 2)
        self.denied(q, fixed.replace('MAX("marks"."score")', 'MIN("marks"."score")'))

    def test_real_call_not_argument_name(self):
        from postsqlfix import validate

        self.refresh("CREATE TABLE measures(year INTEGER,dt TEXT);")
        for q in (
            "SELECT CASE WHEN year=1 THEN 1 ELSE 0 END FROM measures",
            "SELECT COALESCE(year,0) FROM measures",
            "SELECT abs(year) FROM measures",
        ):
            self.db.execute(q)
            self.assertFalse(validate(q, self.schema).errors)
        real = "SELECT EXTRACT(YEAR FROM dt) FROM measures"
        self.assertTrue(validate(real, self.schema).errors)
        self.check(real, [])

    def test_scalar_membership_list_preserves_ordering(self):
        q = (
            "SELECT page FROM notes WHERE page IN "
            "(SELECT page FROM notes ORDER BY page LIMIT 1, "
            "SELECT page FROM notes ORDER BY page DESC LIMIT 1) ORDER BY page"
        )
        fixed = self.check(q, [(1,), (3,)])
        self.denied(q, fixed.replace("DESC", "ASC"))
        self.assertIsNone(self.plan(q.replace("LIMIT 1,", "LIMIT 2,")))
        self.assertIsNone(self.plan(q.replace("LIMIT 1,", "LIMIT 1;")))

    def test_missing_namespace_requires_a_corresponding_foreign_key(self):
        q = "SELECT page FROM notes JOIN authors ON notes.authors.author_id=authors.author_id ORDER BY page"
        self.check(q, [(1,), (2,), (3,)])
        self.assertIsNone(self.plan(q.replace("notes.authors", "other.authors")))
        self.assertFalse(self.errors("SELECT main.notes.page FROM notes"))
        self.db.execute("ATTACH ':memory:' AS library")
        self.db.execute("CREATE TABLE library.docs(page INTEGER)")
        self.refresh("")
        self.assertFalse(
            any(
                e.context.get("sqlite_token") == "qualifier"
                for e in self.errors("SELECT library.notes.page FROM notes")
            )
        )

    def test_named_foreign_key_in_group_preserves_output_label(self):
        self.refresh("""
            CREATE TABLE tasks(ownerAuthor_Id INTEGER REFERENCES authors,
                               editorAuthor_Id INTEGER REFERENCES authors);
            INSERT INTO tasks VALUES(1,2),(1,2),(2,2);
        """)
        sql = (
            "SELECT a.given_name FROM authors a JOIN "
            "(SELECT author_id FROM tasks GROUP BY author_id HAVING COUNT(author_id)>1) t "
            "ON a.author_id=t.author_id"
        )
        options = self.choices(sql)
        self.assertEqual(len(options), 2)
        self.assertEqual({self.db.execute(p.sql).fetchone()[0] for p in options}, {"A", "B"})
        self.denied(sql, options[0].sql.replace(")>1", ")>2"))
        self.denied(sql, options[0].sql.replace("t.author_id", "t.id"))

    def test_cte_header_and_key_lookup_are_atomic(self):
        q = (
            "SELECT 1 AS n), best AS (SELECT author_id FROM notes GROUP BY author_id "
            "ORDER BY MAX(given_name) LIMIT 1) SELECT n, author_id FROM one, best"
        )
        fixed = self.check(q, [(1, 1)])
        self.assertIn("LEFT JOIN", fixed)
        self.denied(q, fixed.replace("MAX(", "MIN("))
        self.denied(q, fixed.replace("LIMIT 1", "LIMIT 2"))

    def test_single_cte_aggregate_export(self):
        sql = (
            "WITH pages AS (SELECT author_id, SUM(page) AS total FROM notes GROUP BY author_id), "
            "totals AS (SELECT SUM(page) AS n FROM pages) SELECT n FROM totals"
        )
        fixed = self.check(sql, [(6,)])
        self.denied(sql, fixed.replace("AS n", "AS different"))
        self.assertIsNone(self.plan(sql.replace("SUM(page) AS n", "AVG(page) AS n")))
        self.assertIsNone(self.plan(sql.replace(" AS total", " AS total,SUM(page) AS other")))

    def test_membership_inside_cte_matches_each_parent_once(self):
        sql = (
            "WITH chosen AS (SELECT author_id FROM authors WHERE page IN "
            "(SELECT page FROM notes WHERE page < 3)) SELECT author_id FROM chosen"
        )
        fixed = self.check(sql, [(1,)])
        self.assertIn("page < 3", fixed)
        self.denied(sql, fixed.replace("page < 3", "page < 4"))

    def test_paired_dimensions_do_not_invent_cross_slot_matches(self):
        self.refresh("""
            CREATE TABLE houses(code TEXT PRIMARY KEY NOT NULL, occFName1 TEXT, occLName1 TEXT,
                                occFName2 TEXT, occLName2 TEXT);
            INSERT INTO houses VALUES('a','Ann','First','Bob','Second'),('b','Ann','Second',NULL,NULL);
        """)
        q = (
            "SELECT h.code FROM houses h JOIN occupants o ON h.code=o.houseCode "
            "WHERE o.occupantFName='Ann' AND o.occupantLName='Second'"
        )
        fixed = self.select(q)
        self.assertEqual(self.db.execute(fixed).fetchall(), [("b",)])
        self.denied(q, fixed.replace("occLName1", "occLName2"))
        self.assertFalse(self.choices(q.replace("occupantLName", "unsupported")))

    def test_ordered_pair_of_filters_uses_the_same_lookup(self):
        self.refresh("""
            CREATE TABLE thresholds(author_id INTEGER PRIMARY KEY REFERENCES authors,
                                    "Low Score" INT, "High Score" INT);
            INSERT INTO thresholds VALUES(1,4,9),(2,3,10);
        """)
        q = "SELECT a.given_name FROM authors a WHERE a.lowest_score=4 AND a.highest_score=9"
        fixed = self.select(q)
        self.assertEqual(self.db.execute(fixed).fetchall(), [("A",)])
        self.assertFalse(self.choices(q.replace("highest_score", "greatest_score")))

    def test_interval_on_timestamps_is_not_a_field_lookup(self):
        self.refresh("""
            CREATE TABLE epochs(t DATETIME, started DATETIME);
            INSERT INTO epochs VALUES('2020-05-01 00:00','2020-05-01 03:00');
        """)
        q = "SELECT (MAX(e.t)-MIN(e.started)).days FROM epochs e"
        funcs = self.schema.dialect_metadata.get("signatures", {})
        if not funcs.get("floor"):
            self.assertIsNone(self.plan(q))
        else:
            fixed = self.check(q, [(-1,)])
            self.denied(q, fixed.replace("MAX", "MIN"))
        self.assertIsNone(self.plan("SELECT (MAX(a.page)-MIN(a.page)).days FROM notes a"))

    def test_payload_must_come_from_the_witnessing_bridge(self):
        self.refresh("""
            CREATE TABLE series(sid INTEGER PRIMARY KEY);
            CREATE TABLE writers(wid INTEGER PRIMARY KEY, sid INTEGER REFERENCES series, tag TEXT);
            CREATE TABLE works(num INTEGER PRIMARY KEY, wid INTEGER REFERENCES writers);
            INSERT INTO series VALUES(1),(2);
            INSERT INTO writers VALUES(8,1,'x'),(9,2,'y');
            INSERT INTO works VALUES(100,8),(101,9);
        """)
        sql = "SELECT s.sid FROM series s JOIN works w ON s.sid=w.sid WHERE w.tag='x'"
        fixed = self.check(sql, [(1,)])
        self.denied(sql, fixed.replace("'x'", "'y'"))
        self.refresh("ALTER TABLE series ADD COLUMN tag TEXT")
        self.assertIsNone(self.plan(sql))

    def test_foreign_projection_spelling(self):
        self.check("SELECT n.givenName FROM notes n WHERE page=1", [("A",)])
        self.refresh("ALTER TABLE authors ADD COLUMN given__name TEXT")
        self.assertIsNone(self.plan("SELECT n.givenName FROM notes n WHERE page=1"))

    def test_join_in_conjunction_and_sibling_subquery(self):
        self.refresh("""
            CREATE TABLE topics(topic INTEGER PRIMARY KEY, title TEXT);
            CREATE TABLE tags(author_id INTEGER REFERENCES authors, topic INTEGER REFERENCES topics);
            INSERT INTO topics VALUES(11,'X'),(22,'Y');
            INSERT INTO tags VALUES(1,11),(2,22);
        """)
        sql = (
            "SELECT a.given_name FROM authors a JOIN topics t "
            "ON t.topic=a.topic AND a.author_id>0 "
            "WHERE t.topic=(SELECT MIN(topic) FROM topics local)"
        )
        # Qualify the child read to exclude any possible capture by the new relation.
        sql = sql.replace("MIN(topic)", "MIN(local.topic)")
        actual = self.check(sql, [("A",)])
        self.denied(sql, actual.replace("a.author_id>0", "a.author_id>1"))
        for changed in (
            sql.replace(" AND ", " OR "),
            sql.replace("MIN(local.topic)", "MIN(author_id)"),
            sql.replace("MIN(local.topic)", "MIN(tags.topic)"),
            sql.replace("JOIN", "LEFT JOIN"),
        ):
            self.assertIsNone(self.plan(changed))
