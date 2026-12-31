import unittest
from types import SimpleNamespace

from postsqlfix.diagnostics.dialect.loader import load_dialect_config
from postsqlfix.diagnostics.dialect.postgresql import PostgreSQLChecker
from postsqlfix.repair.postgres_hints import fix_postgres_hint


class PostgresHintTest(unittest.TestCase):
    def test_postgres_alias_uses_same_learned_rules(self):
        short = load_dialect_config("postgres")
        long = load_dialect_config("postgresql")
        self.assertEqual(short.reserved_keywords, long.reserved_keywords)
        self.assertEqual(short.incompatible_functions, long.incompatible_functions)

    def test_scaled_round_casts_the_whole_numeric_operand(self):
        message = "Error executing SQL: function round(double precision, integer) does not exist"
        source = "SELECT ROUND(1.25::double precision + 2, 1)"
        checker = PostgreSQLChecker()
        self.assertTrue(checker.check(source))
        fixed, count = fix_postgres_hint(source, message, [], SimpleNamespace(columns={}))
        self.assertEqual(count, 1)
        self.assertIn("+ 2 AS DECIMAL", fixed)
        self.assertFalse(checker.check(fixed))
        for valid in ("SELECT ROUND(1.25::double precision)", "SELECT ROUND(COUNT(1.1::real), 2)"):
            with self.subTest(valid=valid):
                self.assertFalse(checker.check(valid))

    def test_ambiguous_scaled_round_is_left_to_the_proposer(self):
        source = "SELECT ROUND(1.25::real, 2), ROUND(3.14::real, 1)"
        self.assertEqual(
            fix_postgres_hint(
                source,
                "function round(real, integer) does not exist",
                [],
                SimpleNamespace(columns={}),
            ),
            (source, 0),
        )

    def test_alias_hint_preserves_string_literals_and_defers_self_join(self):
        message = (
            'invalid reference to FROM-clause entry for table "account"\n'
            'HINT: Perhaps you meant to reference the table alias "a".'
        )
        schema = SimpleNamespace(columns={"account": {"id"}})
        source = "SELECT account.id, 'account.id' FROM account AS a"
        repaired, count = fix_postgres_hint(source, message, [], schema)
        self.assertEqual(count, 1)
        self.assertIn('"a".id', repaired)
        self.assertIn("'account.id'", repaired)
        self_join = "SELECT account.id FROM account AS a JOIN account AS b ON a.id = b.id"
        self.assertEqual(fix_postgres_hint(self_join, message, [], schema), (self_join, 0))


if __name__ == "__main__":
    unittest.main()
