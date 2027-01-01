import unittest

from postsqlfix import FormalSchema, validate


class PostgresDiagnostics(unittest.TestCase):
    schema = FormalSchema(
        {"t", "u"},
        {"t": {"id", "name", "day"}, "u": {"id", "cost"}},
        {"t": {"id"}, "u": {"id", "cost"}},
        [],
        {("t", "name"): "text", ("t", "day"): "date", ("u", "cost"): "integer"},
    )

    def codes(self, sql):
        return {e.error_type for e in validate(sql, self.schema, dialect="postgresql").errors}

    def test_identifiers(self):
        self.assertFalse(self.codes("SELECT A.NAME FROM T AS a"))
        self.assertIn("TABLE_NOT_FOUND", self.codes('SELECT * FROM "T"'))
        self.assertIn("COLUMN_NOT_FOUND", self.codes('SELECT "NAME" FROM t'))
        self.assertIn("SYNTAX_ERROR", self.codes("SELECT `name` FROM t"))
        self.assertFalse(self.codes("SELECT name FROM t WHERE name = '`name`'"))

    def test_group_dependencies(self):
        self.assertFalse(self.codes("SELECT name || name AS label, count(*) FROM t GROUP BY name"))
        self.assertFalse(
            self.codes("SELECT t.name, SUM(u.cost) FROM t JOIN u ON t.id=u.id GROUP BY t.id")
        )
        self.assertFalse(
            self.codes("SELECT t.id FROM t GROUP BY t.id, t.name ORDER BY t.day, t.id")
        )
        for sql in (
            "SELECT t.name, count(*) FROM t",
            "SELECT u.cost, count(*) FROM u GROUP BY u.id",
            "SELECT a.name FROM t a JOIN t b ON a.id=b.id GROUP BY b.id",
        ):
            self.assertIn("GROUP_BY_INCONSISTENCY", self.codes(sql))
        self.assertIn(
            "GROUP_BY_INCONSISTENCY", self.codes("SELECT name FROM t GROUP BY name ORDER BY day")
        )

    def test_group_obligations_stay_in_their_own_block(self):
        sql = (
            "WITH a AS (SELECT day, count(*) FROM t), "
            "b AS (SELECT day, count(*) FROM t) SELECT * FROM a CROSS JOIN b"
        )
        errors = validate(sql, self.schema, dialect="postgres").errors
        paths = {
            e.context["scope_path"] for e in errors if e.error_type == "GROUP_BY_INCONSISTENCY"
        }
        self.assertEqual(len(paths), 2)

    def test_function_and_type_rules(self):
        for expr in ("YEAR(day)", "STRFTIME('%Y', day)", "DIVIDE(1, 2)", "IFNULL(name, '')"):
            self.assertIn("FUNCTION_INCOMPATIBLE", self.codes(f"SELECT {expr} FROM t"))
        for expr in ("now()", "EXTRACT(YEAR FROM day)", "custom.year(day)", "'YEAR(day)'"):
            self.assertNotIn("FUNCTION_INCOMPATIBLE", self.codes(f"SELECT {expr} FROM t"))
        self.assertIn("TYPE_MISMATCH", self.codes("SELECT AVG(name) FROM t"))
        self.assertIn("TYPE_MISMATCH", self.codes("SELECT id FROM t WHERE day LIKE '2025%'"))
        self.assertNotIn("TYPE_MISMATCH", self.codes("SELECT AVG(name::numeric) FROM t"))

    def test_zero_risk_and_literal_zero(self):
        sql = "SELECT 1 / id FROM t"
        risk = "DIVISION_BY_ZERO_RISK"
        standard = validate(sql, self.schema, dialect="postgres")
        strict = validate(sql, self.schema, dialect="postgres", mode="strict")
        self.assertTrue(standard.is_valid())
        self.assertIn(risk, {w.error_type for w in standard.warnings})
        self.assertIn(risk, {e.error_type for e in strict.errors})
        for zero in ("0", "(0.0)", "0::numeric"):
            self.assertIn(risk, self.codes(f"SELECT 1 / {zero} FROM t"))
        self.assertNotIn("DIVISION_BY_ZERO_RISK", self.codes("SELECT 1 / NULLIF(id, 0) FROM t"))

    def test_interval_ratio(self):
        self.assertIn("TYPE_MISMATCH", self.codes("SELECT a::interval / a::interval FROM t"))
        self.assertNotIn("TYPE_MISMATCH", self.codes("SELECT a::interval / 2 FROM t"))
