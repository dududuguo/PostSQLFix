import sqlite3
import unittest
from dataclasses import replace

from postsqlfix.core.cqs import FormalSchema
from postsqlfix.diagnostics.dialect.loader import load_dialect_config
from postsqlfix.repair.joint_aggregate import Measure, offers, prompt
from postsqlfix.repair.mysql_close import exact_plan
from postsqlfix.validation.validator import HierarchicalValidator


class ScopedFactTests(unittest.TestCase):
    q = (
        "SELECT p.g, COUNT(*) AS basis, SUM(p.units) AS u, MAX(p.n) AS peak "
        "FROM programs p WHERE p.n>3 GROUP BY p.g "
        "HAVING COUNT(*)>1 AND SUM(p.units)>7 ORDER BY MAX(p.n) DESC"
    )
    ddl = (
        "CREATE TEMPORARY TABLE programs(g INT,c INT,d INT);"
        "CREATE TEMPORARY TABLE facts(id INT,yr INT,c INT,d INT,units INT,n INT);"
        "INSERT INTO programs VALUES(1,2,9),(1,2,9),(1,1,8),(1,NULL,9),(2,2,8),(3,3,9),(3,3,9);"
        "INSERT INTO facts VALUES(1,10,2,9,4,5),(2,10,2,9,4,8),(1,11,2,9,20,2),"
        "(3,10,2,8,100,100),(4,11,NULL,9,1000,700),(5,12,3,9,3,7);"
    )

    def setUp(self):
        cols = {"programs": {"g", "c", "d"}, "facts": {"id", "yr", "c", "d", "units", "n"}}
        self.sc = FormalSchema(
            set(cols), cols, {}, [], {(t, c): "int" for t in cols for c in cols[t]}
        )
        self.cfg = load_dialect_config("mysql", profile="beaver")
        self.validator = HierarchicalValidator(self.sc, "mysql", dialect_config=self.cfg)
        self.sc.scoped_measures = tuple(
            Measure("programs", "facts", f, "id", "yr", (("c", "c"), ("d", "d")), 6, 5)
            for f in ["units", "n"]
        )

    def plans(self, q):
        return offers(q, self.validator.validate_sql(q).errors, self.sc)

    def test_distinct_values_are_not_distinct_facts(self):
        with sqlite3.connect(":memory:") as db:
            db.executescript(self.ddl)
            (p,) = self.plans(self.q)
            got = db.execute(p.sql.replace("<=>", "IS")).fetchall()
            self.assertEqual(got, [(1, 2, 8, 8)])
            # Group 1 has two identical witnesses, two different four-unit
            # records, one failing the predicate and two false cross matches.
            self.assertEqual(p.sql.count("SUM(_pf_f."), 2)
            self.assertEqual(p.sql.count("MAX(_pf_f."), 2)
            self.assertEqual(p.sql.count("_pf_f.`n`>3"), 5)
            q = "WITH c AS (" + self.q + ") SELECT u,peak FROM c"
            (p,) = self.plans(q)
            self.assertEqual(db.execute(p.sql.replace("<=>", "IS")).fetchall(), [(8, 8)])
            self.assertIn("p.units", prompt([p], q, "total"))
            self.assertIn("p.n", prompt([p], q, "total"))
            self.assertEqual(set(p.coverage), {("units", 5), ("n", 5)})

    def test_exact_scope(self):
        q = "SELECT c.u,c.peak FROM (" + self.q + ") AS c WHERE c.peak>2"
        (p,) = self.plans(q)
        self.assertTrue(p.sql.endswith(") AS c WHERE c.peak>2"))
        es = self.validator.validate_sql(q).errors

        def permitted(candidate):
            return exact_plan(q, candidate, es, self.sc, "joint_aggregate", self.cfg)

        self.assertTrue(permitted(p.sql))
        self.assertFalse(permitted(p.sql.replace("peak>2", "peak>0")))
        self.assertFalse(permitted(p.sql.replace(">3", ">2", 1)))
        self.assertFalse(permitted(p.sql.replace("COUNT(*)>1", "COUNT(*)>0")))
        self.assertFalse(permitted(p.sql.replace("SUM(_pf_f.", "AVG(_pf_f.", 1)))

    def test_no_shared_population(self):
        u, n = self.sc.scoped_measures
        for changed in [
            replace(n, target="other"),
            replace(n, period="id"),
            replace(n, keys=(("c", "d"), ("d", "c"))),
            replace(n, matched=0),
        ]:
            self.sc.scoped_measures = u, changed
            self.assertFalse(self.plans(self.q))

    def test_no_capture_or_mixing(self):
        for q in [
            "WITH facts AS (SELECT 1 AS id), c AS (" + self.q + ") SELECT * FROM c",
            "SELECT * FROM programs x WHERE EXISTS ("
            + self.q.replace("p.n>3", "p.n>3 AND p.g=x.g")
            + ")",
            self.q.replace("p.n>3", "p.n>3 OR p.g=1"),
            self.q.replace("p.n>3", "p.n>3 AND RAND()>0"),
            self.q.replace("p.n>3", "p.n>3 AND p.units>0"),
            self.q.replace("SUM(p.units)>7", "p.units>7"),
            self.q.replace("SUM(p.units) AS", "SUM(DISTINCT p.units) AS"),
            self.q.replace("MAX(p.n) AS", "MAX(p.n) OVER () AS"),
        ]:
            self.assertFalse(self.plans(q), q)
