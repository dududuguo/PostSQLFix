"""Catalog alternatives must survive SQL rendering, ranking and re-analysis."""

import unittest

from postsqlfix.analysis.fk_path_finder import ForeignKeyPathFinder
from postsqlfix.core.cqs import FormalSchema
from postsqlfix.core.sql_parser import SQLParser
from postsqlfix.repair.fk_choices import fk_choices
from postsqlfix.repair.frame import check_frame
from postsqlfix.repair.mysql_hints import scoped_fk_errors
from postsqlfix.repair.repair_orchestrator import RepairOrchestrator
from postsqlfix.validation.layers.gamma import SchemaValidator
from postsqlfix.validation.validator import HierarchicalValidator


def graph(left=3, right=3, reverse=False):
    cols = {"t": {"id", "src", "dst"}, "u": {"id", "src", "dst"}, "v": {"id", "label"}}
    edges = [((a, col), (b, "id")) for a, b in [("t", "u"), ("u", "v")] for col in ("src", "dst")]
    certified = [
        edge for edge, bit in zip(edges, [left & 1, left & 2, right & 1, right & 2]) if bit
    ]
    schema = FormalSchema(
        set(cols), cols, {k: {"id"} for k in cols}, edges[::-1] if reverse else edges, {}
    )
    schema.single_column_fks = frozenset(certified)
    return schema


class Paths(unittest.TestCase):
    def test_multihop(self):
        sql = "SELECT x.label FROM t x"
        menus = []
        for reverse in (False, True):
            schema = graph(reverse=reverse)
            v = HierarchicalValidator(schema, "mysql")
            errors = v.validate_sql(sql).errors
            opts = fk_choices(sql, errors, schema)
            self.assertEqual(len(opts), 4)
            menus.append([p.sql for p in opts])
            for p in opts:
                loop = RepairOrchestrator(None, "mysql", llm_client=object())
                ok, _ = loop._verify_repair_candidate(
                    sql, p.sql, errors, SQLParser("mysql"), v, True
                )
                self.assertTrue(ok, p.sql)
        self.assertEqual(*menus)

    def test_repeated_role(self):
        s = graph()
        v = HierarchicalValidator(s, "mysql")
        for role, other in [("x", "z"), ("z", "x")]:
            q = f"SELECT {role}.label FROM t x JOIN t z ON x.src=z.id"
            es = v.validate_sql(q).errors
            menu = fk_choices(q, es, s)
            self.assertEqual(len(menu), 4)
            for opt in menu:
                self.assertIn(f"`{role}`.", opt.sql)
                bad = opt.sql.replace(f"`{role}`.", f"`{other}`.")
                self.assertTrue(
                    check_frame(q, bad, "mysql", es, allow_restructure=True, certified_lift=False)
                )
            self.assertTrue(
                all(f"`{role}`." in f for f in scoped_fk_errors(q, es, s)[0].candidates)
            )
        q = "SELECT label FROM t x JOIN t z ON x.src=z.id"
        self.assertFalse(fk_choices(q, v.validate_sql(q).errors, s))

    def test_support_filter_and_reverse(self):
        s = graph(left=1, right=2)
        finder = ForeignKeyPathFinder(s)
        for path in [["t", "u", "v"], ["v", "u", "t"]]:
            (sql,) = finder.mysql_join_fragments(path, {path[0]})
            self.assertIn("`t`.`src`", sql)
            self.assertIn("`u`.`dst`", sql)
        self.assertEqual(
            list(finder.mysql_join_fragments(["t", "u", "v"], {"t", "u"})),
            list(finder.mysql_join_fragments(["u", "v"], {"u"})),
        )
        self.assertFalse(list(finder.mysql_join_fragments(["t", "v"], {"t"})))
        g = SchemaValidator("mysql", s)
        self.assertTrue(g._find_join_path({"t"}, "v"))
        self.assertFalse(g._fk_context(["JOIN u ON t.dst=u.id"], "u", "id")["fk_paths"])
