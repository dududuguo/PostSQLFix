"""A recovered JOIN equality must be the one the draft contains."""

from contextlib import redirect_stdout
from io import StringIO
from unittest import TestCase

from postsqlfix.core.cqs import FormalSchema
from postsqlfix.repair.splice import propose
from postsqlfix.validation.validator import HierarchicalValidator


class DraftLink(TestCase):
    def test_opposite_endpoint(self):
        columns = {"t": {"id", "a", "b"}, "u": {"id", "c", "k"}}
        schema = FormalSchema(set(columns), columns, {}, [], {})
        with redirect_stdout(StringIO()):
            errors = HierarchicalValidator(schema, "mysql").validate_sql
        frame = "SELECT x.a FROM t x {} u y ON {} WHERE x.id > {}"
        for join in ("JOIN", "LEFT JOIN"):
            for source, draft, kept in (
                ("x.bad = y.id", "x.b = y.id", True),
                ("y.id = x.bad", "y.id = x.b", True),
                ("x.bad = y.id", "x.b = y.k", False),
                ("y.id = x.bad", "y.k = x.b", False),
                ("x.bad = y.id", "x.b = y.none", False),
                ("x.bad = y.id", "x.b = 1", False),
                ("x.bad = y.id", "x.b <> y.id", False),
                ("y.id = x.bad", "y.id > x.b", False),
                ("x.bad = y.id", "x.b <=> y.id", False),
            ):
                sql = frame.format(join, source, 0)
                plan = propose(sql, errors(sql).errors, schema, [frame.format(join, draft, 7)])
                self.assertEqual(
                    plan and plan.sql.replace("`", ""),
                    frame.format(join, draft, 0) if kept else None,
                    (join, source, draft),
                )
