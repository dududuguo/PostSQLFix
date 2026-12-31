"""Exercise BEAVER lookup configuration with duplicates and missing rows."""

import sqlite3
import unittest

from postsqlfix.analysis.mysql_extensions import profile_extensions
from postsqlfix.core.cqs import FormalSchema
from postsqlfix.diagnostics.dialect.loader import load_dialect_config
from postsqlfix.repair.source_extension import proposal
from postsqlfix.validation.validator import HierarchicalValidator


class ProjectedLookupTests(unittest.TestCase):
    sql = "SELECT h.HR_ORG_UNIT_ID, h.ASSIGNABLE FROM hr_org_unit h ORDER BY h.HR_ORG_UNIT_ID"
    setup = """
        CREATE TABLE hr_org_unit (HR_ORG_UNIT_ID INT, HR_DEPARTMENT_NAME VARCHAR(24),
                                  DLC_KEY INT, DLC_NAME VARCHAR(24));
        CREATE TABLE fac_organization (HR_ORG_UNIT_ID INT, HR_DEPARTMENT_NAME VARCHAR(24),
                                       ASSIGNABLE VARCHAR(2));
        INSERT INTO hr_org_unit VALUES (1,'A',10,'org'),(1,'A',10,'org'),(2,'B',20,'unit');
        INSERT INTO fac_organization VALUES (1,'A','Y'),(1,'A','Y');
    """

    def setUp(self):
        self.rules = [
            dict(
                sources=["fac_organization"],
                target="hr_org_unit",
                keys=[["HR_ORG_UNIT_ID", "HR_ORG_UNIT_ID"]],
                corroborate=["HR_DEPARTMENT_NAME", "HR_DEPARTMENT_NAME"],
                fields=["DLC_KEY", "DLC_NAME"],
                role="unit",
            ),
            dict(
                sources=["hr_org_unit"],
                target="fac_organization",
                keys=[["HR_ORG_UNIT_ID", "HR_ORG_UNIT_ID"]],
                corroborate=["HR_DEPARTMENT_NAME", "HR_DEPARTMENT_NAME"],
                fields=["ASSIGNABLE"],
                distinct=True,
                role="organization",
            ),
        ]
        self.cfg = load_dialect_config("mysql", profile="beaver")
        cols = {
            "hr_org_unit": {"HR_ORG_UNIT_ID", "HR_DEPARTMENT_NAME", "DLC_KEY", "DLC_NAME"},
            "fac_organization": {"HR_ORG_UNIT_ID", "HR_DEPARTMENT_NAME", "ASSIGNABLE"},
        }
        types = {
            (t, c): ("int" if c in ("HR_ORG_UNIT_ID", "DLC_KEY") else "varchar(24)")
            for t in cols
            for c in cols[t]
        }
        self.sc = FormalSchema(set(cols), cols, {}, [], types)
        self.db = sqlite3.connect(":memory:")
        self.addCleanup(self.db.close)
        self.db.executescript(self.setup)

    def plan(self, sql=None, cursor=None):
        sql = sql or self.sql
        self.sc.source_extensions = profile_extensions(
            self.sc, cursor or self.db.cursor(), self.rules
        )
        v = HierarchicalValidator(self.sc, "mysql", dialect_config=self.cfg)
        return proposal(sql, v.validate_sql(sql).errors, self.sc, self.cfg)

    def test_projected_lookup_preserves_left_multiplicity(self):
        plan = self.plan()
        self.assertFalse(plan.automatic)
        self.assertIn("SELECT DISTINCT", plan.sql)
        self.assertEqual(self.db.execute(plan.sql).fetchall(), [(1, "Y"), (1, "Y"), (2, None)])
        self.assertEqual(self.sc.foreign_keys, [])
        self.assertEqual(self.sc.grouping_keys, {})
        self.assertFalse(self.sc.lookup_edges)

    def test_disagreement_blocks_reverse_lookup(self):
        for name, value in [("A", None), ("A", "N"), ("wrong", "Y"), (None, "Y")]:
            with self.subTest(name=name, value=value):
                self.db.execute("INSERT INTO fac_organization VALUES(1,?,?)", (name, value))
                self.assertIsNone(self.plan())
                self.db.rollback()

    def test_unknown_names_do_not_provide_positive_corroboration(self):
        self.db.execute("UPDATE hr_org_unit SET HR_DEPARTMENT_NAME=NULL")
        self.db.execute("UPDATE fac_organization SET HR_DEPARTMENT_NAME=NULL")
        self.assertIsNone(self.plan())

    def test_a_duplicate_dimension_is_not_silently_collapsed(self):
        q = "SELECT f.DLC_KEY FROM fac_organization AS f"
        self.assertIsNone(self.plan(q))
        self.db.execute("DELETE FROM hr_org_unit WHERE rowid=1")
        p = self.plan(q)
        self.assertFalse(p.automatic)
        self.assertEqual(self.db.execute(p.sql).fetchall(), [(10,), (10,)])
        self.db.execute("UPDATE hr_org_unit SET HR_DEPARTMENT_NAME='other'")
        self.assertIsNone(self.plan(q))

    def test_one_positive_filter_per_input_row(self):
        q = "SELECT h.HR_ORG_UNIT_ID FROM hr_org_unit h WHERE h.ASSIGNABLE='Y'"
        p = self.plan(q)
        oracle = (
            "SELECT h.HR_ORG_UNIT_ID FROM hr_org_unit h WHERE EXISTS "
            "(SELECT 1 FROM fac_organization f WHERE h.HR_ORG_UNIT_ID=f.HR_ORG_UNIT_ID "
            "AND f.ASSIGNABLE='Y')"
        )
        self.assertCountEqual(self.db.execute(p.sql).fetchall(), self.db.execute(oracle).fetchall())
