"""Near misses of the terminal MySQL planners.

Each table starts from an input whose plan is certified and changes one premise.
The planner has to abstain. The planners are called directly so that an unrelated
diagnostic cannot hide a missing check, as a stale or shared plan could.
"""

import io
import unittest
from contextlib import redirect_stdout
from dataclasses import replace

from postsqlfix.core.cqs import FormalSchema
from postsqlfix.core.sql_parser import SQLParser, parse_mysql_query
from postsqlfix.diagnostics.dialect.loader import load_dialect_config
from postsqlfix.diagnostics.error_model import ValidationError
from postsqlfix.repair.mysql_close import (
    _group,
    _group_filter,
    _window_expression,
    engine_confirms,
    exact_plan,
    final_plans,
    scalar_followup,
)
from postsqlfix.repair.mysql_export import export_repairs, expose_source
from postsqlfix.repair.mysql_grouped_window import grouped_window, peer_count, window_range
from postsqlfix.repair.mysql_partition import partition_count
from postsqlfix.repair.mysql_scalar_key import complete_key
from postsqlfix.repair.mysql_window import stage_window
from postsqlfix.repair.repair_orchestrator import RepairOrchestrator
from postsqlfix.validation.validator import HierarchicalValidator


def issue(kind, component="SELECT", path=(), **context):
    return ValidationError(
        layer="beta",
        error_type=kind,
        component=component,
        message=kind,
        context={"diagnostic_only": True, "scope_path": path, **context},
    )


class Planner(unittest.TestCase):
    def setUp(self):
        cols = {"t": {"a", "b", "c", "u_key"}, "u": {"amount", "u_key"}}
        self.schema = FormalSchema(
            set(cols),
            cols,
            {},
            [],
            {(t, c): "int" for t in cols for c in cols[t]},
            grouping_keys={k: () for k in cols},
        )
        with redirect_stdout(io.StringIO()):
            self.cfg = load_dialect_config("mysql", profile="beaver")

    def errors(self, sql):
        with redirect_stdout(io.StringIO()):
            v = HierarchicalValidator(self.schema, "mysql", dialect_config=self.cfg)
            loop = RepairOrchestrator(None, "mysql", dialect_config=self.cfg, llm_client=object())
            return loop._validate_sql(sql, SQLParser("mysql"), v)["errors"]

    def limits(self, plan, base, good=(), bad=()):
        """good and bad are (old text, new text) edits of base."""
        self.assertTrue(plan(base), base)
        for expected, edits in ((True, good), (False, bad)):
            for old, new in edits:
                self.assertIn(old, base)
                sql = base.replace(old, new)
                with self.subTest(sql=sql):
                    try:
                        found = plan(sql)
                    except ValueError:  # final_plans reads this as a veto too.
                        found = None
                    self.assertEqual(bool(found), expected)


class DistinctPartition(Planner):
    BASE = "SELECT t.a, COUNT(DISTINCT t.b) OVER (PARTITION BY t.a) AS n FROM t WHERE t.c > 0"

    def plan(self, sql):
        return partition_count(
            parse_mysql_query(sql), [issue("MYSQL_WINDOW_DISTINCT")], self.schema
        )

    def test_limits(self):
        window = "COUNT(DISTINCT t.b) OVER (PARTITION BY t.a)"
        self.limits(
            self.plan,
            self.BASE,
            good=[
                ("FROM t", "FROM t JOIN u ON t.u_key = u.u_key"),
                ("FROM t", "FROM t LEFT JOIN u ON t.u_key <=> u.u_key"),
                ("WHERE t.c > 0", ""),
            ],
            bad=[
                # The grouped copy would read other rows.
                ("FROM t", "FROM db.t"),
                ("FROM t", "FROM t NATURAL JOIN u"),
                ("FROM t", "FROM t JOIN u USING (u_key)"),
                ("FROM t", "FROM t JOIN u"),
                ("FROM t", "FROM (SELECT * FROM t) t"),
                ("t.c > 0", "t.c > RAND()"),
                ("t.c > 0", "t.c > @v"),
                ("t.c > 0", "t.c > ?"),
                ("t.c > 0", "t.c > (SELECT MAX(u.amount) FROM u)"),
                ("t.c > 0", "f(t.c)"),
                # The columns have to be local, qualified and known.
                ("t.c > 0", "c > 0"),
                ("t.c > 0", "t.zz > 0"),
                ("t.c > 0", "db.t.c > 0"),
                ("FROM t", "FROM t JOIN u _psfd ON t.u_key = _psfd.u_key"),
                ("SELECT t.a", "SELECT t.*"),
                ("SELECT t.a", "SELECT DISTINCT t.a"),
                ("SELECT t.a", "WITH q AS (SELECT 1) SELECT t.a"),
                # Only one whole-partition count of one column by one column.
                (window, window + " + 1"),
                (window, f"{window} AS m, {window}"),
                ("COUNT(DISTINCT t.b)", "SUM(DISTINCT t.b)"),
                ("COUNT(DISTINCT t.b)", "COUNT(t.b)"),
                ("COUNT(DISTINCT t.b)", "COUNT(DISTINCT t.b + 1)"),
                ("COUNT(DISTINCT t.b)", "COUNT(DISTINCT t.b, t.c)"),
                ("PARTITION BY t.a", ""),
                ("PARTITION BY t.a", "PARTITION BY t.a + 1"),
                ("PARTITION BY t.a", "PARTITION BY t.a, t.b"),
                ("PARTITION BY t.a", "PARTITION BY t.a ORDER BY t.c"),
                (window, window + ", MAX(t.c)"),
                ("WHERE t.c > 0", "GROUP BY t.a"),
            ],
        )

    def test_sites_types_and_union(self):
        tree = parse_mysql_query(self.BASE)
        one = issue("MYSQL_WINDOW_DISTINCT")
        self.assertIsNone(partition_count(tree, [one, one], self.schema))
        self.assertIsNone(
            partition_count(tree, [issue("X", path=(("elsewhere", 0),))], self.schema)
        )
        for kind, expected in (
            ("varchar(20)", True),
            ("decimal(8,2)", True),
            ("double", False),
            ("longtext", False),
            ("", False),
        ):
            self.schema.types["t", "a"] = kind
            self.assertEqual(bool(self.plan(self.BASE)), expected, kind)
        self.schema.types["t", "a"] = "int"
        union = self.BASE + " UNION ALL SELECT t.a, t.b FROM t"
        found = [e for e in self.errors(union) if e.error_type == "MYSQL_WINDOW_DISTINCT"]
        out = partition_count(parse_mysql_query(union), found, self.schema).sql(dialect="mysql")
        self.assertTrue(out.endswith("UNION ALL SELECT t.a, t.b FROM t"))
        nested = f"SELECT x.a FROM ({self.BASE}) x"
        found = [e for e in self.errors(nested) if e.error_type == "MYSQL_WINDOW_DISTINCT"]
        self.assertTrue(found)
        self.assertIsNone(partition_count(parse_mysql_query(nested), found, self.schema))

    def test_folded_table_names(self):
        sql = self.BASE.replace("t.", "T.").replace("FROM t", "FROM T")
        self.assertIsNone(self.plan(sql))
        self.schema = replace(self.schema, lower_case_table_names=1)
        self.assertTrue(self.plan(sql.replace("BY T.a", "BY t.a")))


class WindowStage(Planner):
    BASE = (
        "SELECT t.a, ROW_NUMBER() OVER (ORDER BY t.b) AS rn FROM t "
        "WHERE t.c > 0 AND ROW_NUMBER() OVER (ORDER BY t.b) <= 3 ORDER BY rn LIMIT 3"
    )
    NESTED = "SELECT t.a, AVG(SUM(t.b) OVER (PARTITION BY t.a)) OVER () AS x FROM t"
    HAVING = (
        "SELECT t.a, SUM(t.b) OVER (PARTITION BY t.c) AS s FROM t "
        "HAVING s > (SELECT AVG(u.amount) FROM u WHERE u.u_key < 3)"
    )

    def location(self, sql):
        return stage_window(parse_mysql_query(sql), [issue("MYSQL_WINDOW_LOCATION")], self.schema)

    def nested(self, sql):
        return stage_window(parse_mysql_query(sql), [issue("MYSQL_WINDOW_NESTED")], self.schema)

    @staticmethod
    def target(name):
        e = issue("MYSQL_WINDOW_ALIAS")
        e.target = name
        return e

    def test_where_limits(self):
        window = "ROW_NUMBER() OVER (ORDER BY t.b) <= 3"
        self.limits(
            self.location,
            self.BASE,
            good=[
                ("ORDER BY rn", "ORDER BY t.c DESC"),
                ("LIMIT 3", "LIMIT 3 OFFSET 2"),
                ("t.c > 0 AND ", ""),
                ("ORDER BY rn LIMIT 3", ""),
                (
                    "SELECT t.a",
                    "SELECT a",
                ),  # Still read from the original FROM, in the inner block.
            ],
            bad=[
                ("FROM t", "FROM db.t"),
                ("FROM t", "FROM (SELECT * FROM t) t"),
                ("SELECT t.a", "SELECT DISTINCT t.a"),
                ("SELECT t.a", "SELECT t.a + 1"),
                ("SELECT t.a", "SELECT RAND() AS r, t.a"),
                ("SELECT t.a", "SELECT f(t.b) AS r, t.a"),
                ("SELECT t.a", "SELECT *, t.a"),
                ("SELECT t.a", "SELECT COUNT(DISTINCT t.c) OVER () AS d, t.a"),
                (window, f"({window} OR t.a = 1)"),
                (window, window.replace("<= 3", "+ 1 <= 3")),
                (window, window.replace("<= 3", "BETWEEN 1 AND 3")),
                (window, "SUM(ROW_NUMBER() OVER (ORDER BY t.b)) OVER () <= 3"),
                (window, "t.b > 1"),
                ("t.c > 0", "t.c > (SELECT u.amount FROM u)"),
                ("ORDER BY rn", "ORDER BY rn + 1"),
                ("ORDER BY rn", "ORDER BY zz"),
                ("ORDER BY rn", "GROUP BY t.a ORDER BY rn"),
                ("ORDER BY rn", "GROUP BY 1 ORDER BY rn"),
                ("ORDER BY rn", "GROUP BY t.a WITH ROLLUP ORDER BY rn"),
            ],
        )

    def test_nested_limits(self):
        self.limits(
            self.nested,
            self.NESTED,
            good=[("FROM t", "FROM t ORDER BY t.a")],
            bad=[
                (" AS x", ""),
                ("FROM t", "FROM t GROUP BY t.a"),
                ("FROM t", "FROM t HAVING t.a > 1"),
                ("SUM(t.b) OVER", "SUM(AVG(t.b) OVER ()) OVER"),
                ("FROM t", "FROM t ORDER BY x"),
                ("AVG(SUM(t.b) OVER (PARTITION BY t.a)) OVER ()", "SUM(t.b) OVER ()"),
                ("AVG(SUM(t.b)", "AVG(b + SUM(t.b)"),
            ],
        )

    def test_having_scalar_is_closed(self):
        def plan(sql):
            return stage_window(parse_mysql_query(sql), [self.target("s")], self.schema)

        self.limits(
            plan,
            self.HAVING,
            good=[
                (" WHERE u.u_key < 3", ""),
                ("FROM u WHERE u.u_key", "FROM u WHERE u_key"),
                ("AVG(u.amount)", "COUNT(u.amount)"),
            ],
            bad=[
                ("AVG(u.amount)", "u.amount"),
                ("AVG(u.amount)", "AVG(u.amount), 1"),
                ("AVG(u.amount)", "AVG(u.amount + 1)"),
                ("AVG(u.amount)", "AVG(t.b)"),
                ("FROM u", "FROM db.u"),
                ("FROM u", "FROM (SELECT * FROM u) u"),
                ("u.u_key < 3", "u.u_key < t.a"),
                ("u.u_key < 3", "u.u_key + 1 < 3"),
                ("u.u_key < 3", "u.u_key IS NULL"),
                ("u.u_key < 3", "u.zz < 3"),
                ("u.u_key < 3", "u.u_key < 3 GROUP BY u.u_key"),
                ("s > (", "s IN ("),
                ("HAVING s >", "HAVING t.b >"),
                ("SELECT t.a", "WITH u AS (SELECT 1 AS amount, 2 AS u_key) SELECT t.a"),
            ],
        )
        bare = self.HAVING.replace("HAVING s >", "HAVING a > 0 AND s >")
        self.assertIsNone(plan(bare))
        self.assertIsNone(
            stage_window(parse_mysql_query(self.HAVING), [self.target("a")], self.schema)
        )
        self.assertIsNone(stage_window(parse_mysql_query(self.HAVING), [self.target("s")], None))

    def test_diagnostics_select_one_block(self):
        tree = parse_mysql_query(self.BASE)
        ok = issue("MYSQL_WINDOW_LOCATION")
        writable = issue("MYSQL_WINDOW_LOCATION", diagnostic_only=False)
        for errors in (
            [],
            [writable],
            [ok, issue("MYSQL_WINDOW_LOCATION", path=(("x", 0),))],
            [issue("MYSQL_WINDOW_LOCATION", path=None)],
            [issue("MYSQL_WINDOW_LOCATION", path=(("x", 0),))],
            [ok, issue("MYSQL_WINDOW_NESTED")],
            [issue("MYSQL_GROUP_INPUT")],
        ):
            self.assertIsNone(stage_window(tree, errors, self.schema))


class GroupedWindow(Planner):
    BASE = "SELECT t.a, STDDEV(SUM(t.b)) AS s FROM t GROUP BY t.a"
    RANGE = "SELECT t.a, RANGE(t.b) OVER (PARTITION BY t.a) AS r FROM t"
    PEER = (
        "SELECT t.a, t.b, SUM(t.b) OVER (PARTITION BY t.a) - COUNT(t.a) * "
        "AVG(t.b) OVER (PARTITION BY t.a) AS v FROM t"
    )

    def test_grouped_limits(self):
        self.limits(
            lambda q: grouped_window(parse_mysql_query(q)),
            self.BASE,
            good=[
                ("STDDEV(SUM(t.b))", "EXP(AVG(LN(SUM(t.b))))"),
                ("STDDEV(", "MAX("),
                ("GROUP BY t.a", "GROUP BY t.a, t.c"),
            ],
            bad=[
                ("GROUP BY t.a", ""),
                ("GROUP BY t.a", "GROUP BY 1"),
                ("GROUP BY t.a", "GROUP BY t.a WITH ROLLUP"),
                ("SELECT t.a, ", "SELECT "),
                (" AS s", " + 1 AS s"),
                (" AS s", ""),
                ("SUM(t.b)", "SUM(t.b) - t.b"),
                ("SUM(t.b)", "SUM(AVG(t.b))"),
                ("SUM(t.b)", "SUM(f(t.b))"),
                ("SUM(t.b)", "t.b"),
                ("SUM(t.b)", "SUM((SELECT MAX(u.amount) FROM u))"),
                ("SELECT t.a", "SELECT t.a, ROW_NUMBER() OVER () AS n"),
            ],
        )
        both = f"{self.BASE} UNION ALL {self.BASE}"
        self.assertIsNone(grouped_window(parse_mysql_query(both)))
        self.assertTrue(grouped_window(parse_mysql_query(self.BASE + " UNION ALL SELECT 1, 2")))

    def test_range_limits(self):
        self.limits(
            lambda q: window_range(parse_mysql_query(q), self.cfg),
            self.RANGE,
            good=[
                ("PARTITION BY t.a", ""),
                ("PARTITION BY t.a", "PARTITION BY t.a, t.c"),
            ],
            bad=[
                (" AS r", ""),
                (" AS r", " + 1 AS r"),
                ("RANGE(t.b)", "OTHER(t.b)"),
                ("RANGE(t.b)", "RANGE(b)"),
                ("RANGE(t.b)", "RANGE(t.*)"),
                ("RANGE(t.b)", "RANGE(t.b, t.c)"),
                ("RANGE(t.b)", "RANGE(t.b + 1)"),
                ("PARTITION BY t.a", "PARTITION BY a"),
                ("PARTITION BY t.a", "ORDER BY t.a"),
                ("RANGE(t.b)", "MAX(t.b)"),
                ("FROM t", ", RANGE(t.c) OVER () AS r2 FROM t"),
            ],
        )
        self.assertIsNone(
            window_range(parse_mysql_query(f"{self.RANGE} UNION {self.RANGE}"), self.cfg)
        )

    def test_peer_limits(self):
        found = [issue("MYSQL_GROUP_INPUT")]
        second = "AVG(t.b) OVER (PARTITION BY t.a)"
        self.limits(
            lambda q: peer_count(q, found, self.cfg),
            self.PEER,
            bad=[
                ("SELECT t.a", "SELECT DISTINCT t.a"),
                ("SELECT t.a", "SELECT /* c */ t.a"),
                ("SELECT t.a", "WITH q AS (SELECT 1) SELECT t.a"),
                ("t.b,", "?,"),
                ("COUNT(t.a)", "SUM(t.a)"),
                ("COUNT(t.a)", "COUNT(a)"),
                ("COUNT(t.a)", "COUNT(t.a + 1)"),
                ("COUNT(t.a)", "COUNT(t.a, t.b)"),
                ("COUNT(t.a)", "COUNT(t.a) OVER ()"),
                ("COUNT(t.a)", "COUNT(t.b)"),
                (second, "2"),
                (" AS v", ""),
                (second, second.replace("AVG(", "f(")),
                (second, second.replace("t.b", "t.b + 0")),
                (second, second.replace("BY t.a", "BY t.a, t.c")),
                (second, second.replace("BY t.a", "BY t.a ORDER BY t.b")),
                ("PARTITION BY t.a", "PARTITION BY a"),
                ("PARTITION BY t.a", ""),
                ("SUM(t.b) OVER (PARTITION BY t.a) - ", "(SELECT 1) - "),
                (
                    "SUM(t.b) OVER (PARTITION BY t.a) - ",
                    "f(t.b) + SUM(t.b) OVER (PARTITION BY t.a) - ",
                ),
                ("SELECT", "SELEC"),
            ],
        )
        self.assertIsNone(
            peer_count(self.PEER, [issue("MYSQL_GROUP_INPUT", path=(("x", 0),))], self.cfg)
        )
        self.assertIsNone(peer_count(self.PEER, [], self.cfg))
        with redirect_stdout(io.StringIO()):
            self.assertIsNone(peer_count(self.PEER, found, load_dialect_config("mysql")))
        self.assertIsNone(peer_count(f"{self.PEER} UNION ALL {self.PEER}", found, self.cfg))


class ScalarKey(Planner):
    BASE = (
        "WITH s AS (SELECT a, AVG(c) AS mu FROM t GROUP BY a, b) "
        "SELECT f.a FROM t f WHERE f.c > (SELECT mu FROM s WHERE a = f.a)"
    )

    def test_limits(self):
        read = "(SELECT mu FROM s WHERE a = f.a)"
        self.limits(
            lambda q: complete_key(parse_mysql_query(q), self.schema),
            self.BASE,
            good=[
                ("a = f.a", "f.a = a"),
                ("SELECT mu", "SELECT s.mu"),
                ("a = f.a", "(s.a = f.a)"),
                ("AVG(c)", "MAX(t.c)"),
            ],
            bad=[
                # The scalar read.
                (f"f.c > {read}", "f.c > 0"),
                (f"f.c > {read}", f"f.c IN {read}"),
                (" WHERE a = f.a", ""),
                ("SELECT mu FROM s", "SELECT mu, a FROM s"),
                ("SELECT mu FROM s", "SELECT mu FROM s JOIN u ON u.u_key = a"),
                ("SELECT mu FROM s WHERE a = f.a", "SELECT mu FROM s WHERE a = f.a LIMIT 1"),
                ("SELECT mu", "SELECT a"),
                ("SELECT mu", "SELECT mu + 1"),
                ("SELECT mu", "SELECT f.mu"),
                ("a = f.a", "a > f.a"),
                ("a = f.a", "a = f.b"),
                ("a = f.a", "a = 3"),
                ("a = f.a", "a = s.a"),
                ("a = f.a", "a = db.f.a"),
                ("a = f.a", "b = f.b"),
                (f"WHERE f.c > {read}", f"GROUP BY f.a HAVING f.a > {read}"),
                (f"f.c > {read}", f"f.c > {read} AND f.b > {read}"),
                # The grouped producer.
                ("GROUP BY a, b", "GROUP BY a"),
                ("GROUP BY a, b", ""),
                ("GROUP BY a, b", "GROUP BY a, a"),
                ("GROUP BY a, b", "GROUP BY b, c"),
                ("GROUP BY a, b", "GROUP BY a, b + 1"),
                ("GROUP BY a, b", "GROUP BY a, b WITH ROLLUP"),
                ("GROUP BY a, b", "GROUP BY a, b HAVING mu > 1"),
                ("AVG(c) AS mu", "c AS mu"),
                ("AVG(c) AS mu", "AVG(c)"),
                ("AVG(c) AS mu", "AVG(c + 1) AS mu"),
                ("SELECT a, AVG(c) AS mu", "SELECT a, AVG(c) AS mu, 1 AS z"),
                ("SELECT a, AVG(c) AS mu", "SELECT a, AVG(c) AS a"),
                ("FROM t GROUP", "FROM db.t GROUP"),
                ("FROM t GROUP", "FROM (SELECT * FROM t) t GROUP"),
                ("FROM t GROUP", "FROM t JOIN u ON t.u_key = u.u_key GROUP"),
                ("WITH s", "WITH RECURSIVE s"),
                ("AVG(c)", "COUNT(*)"),
                # The outer row has to come from the same table.
                ("FROM t f", "FROM u f"),
                ("FROM t f", "FROM db.t f"),
                ("SELECT f.a", "SELECT f.*"),
                ("FROM t f", "FROM t f JOIN s x ON x.a = f.a"),
                ("SELECT f.a", "SELECT f.a AS _psf_group_key"),
            ],
        )
        for kind in ("double", "text", ""):
            self.schema.types["t", "b"] = kind
            self.assertIsNone(complete_key(parse_mysql_query(self.BASE), self.schema), kind)


class Exports(Planner):
    HIDDEN = "WITH p AS (SELECT t.a FROM t) SELECT p.a FROM p JOIN u ON p.u_key = u.u_key"
    RENAMED = "WITH p AS (SELECT t.long_amount FROM t) SELECT p.long_amount FROM p"

    def test_hidden_source_limits(self):
        found = self.errors(self.HIDDEN)

        def plan(sql):
            return expose_source(parse_mysql_query(sql), sql, found, self.schema)

        self.limits(
            plan,
            self.HIDDEN,
            good=[
                (
                    "SELECT t.a FROM t)",
                    "SELECT t.a AS a FROM t WHERE t.b > 0 ORDER BY t.b LIMIT 5)",
                ),
            ],
            bad=[
                ("FROM t)", "FROM db.t)"),
                ("FROM t)", "FROM zz t)"),
                ("FROM t)", "FROM (SELECT * FROM t) t)"),
                ("SELECT t.a FROM t)", "SELECT t.a, t.a FROM t)"),
                ("SELECT t.a FROM t)", "SELECT t.a + 1 FROM t)"),
                ("SELECT t.a FROM t)", "SELECT t.a, t.b AS u_key FROM t)"),
                ("SELECT t.a FROM t)", "SELECT t.a FROM t WHERE u_key > 0)"),
                ("SELECT t.a FROM t)", "SELECT t.a FROM t WHERE t.b = (SELECT 1))"),
                ("SELECT t.a FROM t)", "SELECT t.a FROM t UNION SELECT 1)"),
                ("p.u_key = u.u_key", "p.a = u.u_key"),
                ("JOIN u ON p.u_key = u.u_key", "JOIN u USING (u_key)"),
            ],
        )
        tree = parse_mysql_query(self.HIDDEN)
        self.assertIsNone(expose_source(tree, self.HIDDEN, [], self.schema))
        for change in (
            {"diagnostic_only": True},
            {"scope_index": None},
            {"scope_index": 99},
            {"reference": None},
            {"scope_path": (("x", 0),)},
            {"lookup_plans": ("x",)},
        ):
            e = self.errors(self.HIDDEN)[0]
            e.context.update(change)
            self.assertIsNone(expose_source(tree, self.HIDDEN, [e], self.schema), change)
        other = self.errors(self.HIDDEN)[0]
        other.error_type = "COLUMN_AMBIGUOUS"
        self.assertIsNone(expose_source(tree, self.HIDDEN, [other], self.schema))

    def test_renamed_export_limits(self):
        self.schema.columns["t"].add("amount")
        found = self.errors(self.RENAMED)

        def plan(sql):
            return export_repairs(sql, parse_mysql_query(sql), found, self.schema)

        self.limits(
            plan,
            self.RENAMED,
            good=[
                ("FROM t)", "FROM t WHERE t.a > 0)"),
                ("SELECT p.long_amount", "SELECT long_amount"),
            ],
            bad=[
                ("FROM t)", "FROM db.t)"),
                ("FROM t)", "FROM u)"),
                ("SELECT t.long_amount", "SELECT t.*, t.long_amount"),
                ("SELECT t.long_amount", "SELECT t.long_amount, t.b AS LONG_AMOUNT"),
                (
                    "SELECT t.long_amount FROM t)",
                    "SELECT t.long_amount FROM t WHERE t.long_amount > 0)",
                ),
                (
                    "SELECT p.long_amount FROM p",
                    "SELECT p.long_amount FROM p JOIN u ON p.long_amount = u.amount",
                ),
                ("SELECT p.long_amount FROM p", "SELECT long_amount FROM p JOIN u ON u.u_key = 1"),
                ("SELECT t.long_amount", "SELECT t.a"),
            ],
        )
        tree = parse_mysql_query(self.RENAMED)
        self.assertFalse(export_repairs(self.RENAMED, tree, [], self.schema))
        for change in (
            {"diagnostic_only": True},
            {"scope_index": "0"},
            {"scope_index": 99},
            {"reference": None},
            {"binding_key": ("other",)},
            {"scope_path": (("x", 0),)},
            {"keep_role": True},
            {"fk_paths": ("x",)},
        ):
            e = self.errors(self.RENAMED)[0]
            e.context.update(change)
            self.assertFalse(export_repairs(self.RENAMED, tree, [e], self.schema), change)


class ClauseEdits(Planner):
    FILTER = "SELECT t.b FROM t WHERE t.a > 2 AND SUM(t.c) > 4 GROUP BY t.b"
    GROUP = "SELECT t.a, SUM(t.c) AS x FROM t"

    def test_aggregate_filter_limits(self):
        found = [issue("MYSQL_AGGREGATE_LOCATION", "WHERE")]
        self.limits(
            lambda q: _group_filter(parse_mysql_query(q), found),
            self.FILTER,
            good=[
                ("SUM(t.c) > 4", "4 < SUM(t.c)"),
                ("SUM(t.c) > 4", "(COUNT(t.c) <> 4)"),
                ("GROUP BY t.b", "GROUP BY t.b HAVING t.b > 1"),
            ],
            bad=[
                ("t.a > 2 AND ", ""),
                ("GROUP BY t.b", ""),
                ("GROUP BY t.b", "GROUP BY 1"),
                ("GROUP BY t.b", "GROUP BY t.b WITH ROLLUP"),
                ("SUM(t.c) > 4", "SUM(c) > 4"),
                ("SUM(t.c) > 4", "SUM(t.c) BETWEEN 1 AND 4"),
                ("SUM(t.c) > 4", "SUM(t.c) > SUM(t.a)"),
                ("SUM(t.c) > 4", "SUM(t.c) + 1 > 4"),
                ("SUM(t.c) > 4", "SUM(t.c) OVER () > 4"),
                ("SUM(t.c) > 4", "STDDEV(t.c) > 4"),
                ("SUM(t.c) > 4", "SUM(t.c) > 4 AND MAX(t.a) > 1"),
                ("SUM(t.c) > 4", "SUM((SELECT 1)) > 4"),
            ],
        )
        tree = parse_mysql_query(self.FILTER)
        self.assertIsNone(_group_filter(tree, [issue("X", "HAVING")]))
        self.assertIsNone(_group_filter(tree, [issue("X", "WHERE", path=(("x", 0),))]))

    def test_group_key_limits(self):
        found = [issue("MYSQL_GROUP_INPUT", group_site=("t", "a"))]
        self.limits(
            lambda q: _group(q, parse_mysql_query(q), found),
            self.GROUP,
            good=[
                ("FROM t", "FROM t GROUP BY t.b"),
            ],
            bad=[
                ("SELECT t.a", "SELECT DISTINCT t.a"),
                ("SELECT t.a", "SELECT *, t.a"),
                ("SELECT t.a", "SELECT t.b"),
                ("SELECT t.a", "SELECT a"),
                ("SUM(t.c)", "t.c"),
                ("SUM(t.c)", "SUM(t.c) OVER ()"),
                ("FROM t", "FROM t GROUP BY 1"),
                ("FROM t", "FROM t GROUP BY t.b WITH ROLLUP"),
            ],
        )
        tree = parse_mysql_query(self.GROUP)
        for bad in (
            issue("X"),
            issue("X", group_site=("", "a")),
            issue("X", group_site=("t", "zz")),
            issue("X", path=(("x", 0),), group_site=("t", "a")),
        ):
            self.assertIsNone(_group(self.GROUP, tree, [bad]))
        union = f"{self.GROUP} UNION ALL {self.GROUP}"
        self.assertIsNone(_group(union, parse_mysql_query(union), found))
        self.assertEqual(_group(self.GROUP, tree, found * 2), _group(self.GROUP, tree, found))

    def test_window_expression_limits(self):
        over = [issue("MYSQL_SCALAR_OVER")]
        self.limits(
            lambda q: _window_expression(parse_mysql_query(q), over),
            "SELECT EXP(AVG(t.a)) OVER () AS x FROM t",
            bad=[
                ("EXP(AVG(t.a)) OVER ()", "EXP(SUM(t.a)) OVER ()"),
                ("EXP(AVG(t.a)) OVER ()", "AVG(t.a) OVER ()"),
                ("EXP(AVG(t.a)) OVER ()", "t.a"),
                (" AS x", ""),
                (" AS x", " AS x, EXP(AVG(t.b)) OVER () AS y"),
            ],
        )
        nested = [issue("MYSQL_NESTED_AGGREGATE")]
        self.limits(
            lambda q: _window_expression(parse_mysql_query(q), nested),
            "SELECT t.a, STDDEV(SUM(t.c)) AS x FROM t GROUP BY t.a",
            bad=[
                ("GROUP BY t.a", ""),
                ("STDDEV(SUM(t.c))", "STDDEV(t.c)"),
                ("SUM(t.c)", "SUM(DISTINCT t.c)"),
                ("STDDEV(", "SUM("),
                ("SUM(t.c)", "SUM((SELECT 1))"),
            ],
        )
        tree = parse_mysql_query("SELECT EXP(AVG(t.a)) OVER () AS x FROM t")
        self.assertIsNone(_window_expression(tree, over * 2))
        self.assertIsNone(_window_expression(tree, [issue("MYSQL_SCALAR_OVER", path=(("x", 0),))]))

    def test_plan_entry(self):
        found = self.errors(self.GROUP)
        (plan,) = final_plans(self.GROUP, found, self.schema, self.cfg)
        self.assertTrue(exact_plan(self.GROUP, plan.sql, found, self.schema, plan.rule, self.cfg))
        self.assertFalse(
            exact_plan(self.GROUP, plan.sql, found, self.schema, "window_stage", self.cfg)
        )
        self.assertFalse(
            exact_plan(self.GROUP, plan.sql + " LIMIT 1", found, self.schema, plan.rule, self.cfg)
        )
        self.assertFalse(
            exact_plan(self.GROUP, plan.sql, found, self.schema, "complete_scalar_key", self.cfg)
        )
        self.assertIsNone(scalar_followup(plan, self.schema, self.cfg))
        self.assertFalse(final_plans(self.GROUP, [], self.schema, self.cfg))
        self.assertFalse(final_plans(self.GROUP, found, None, self.cfg))
        for sql in (
            self.GROUP + " /* c */",
            self.GROUP + " FOR UPDATE",
            self.GROUP + " WHERE t.b = ?",
            "SELEC",
        ):
            self.assertFalse(final_plans(sql, found, self.schema, self.cfg), sql)

    def test_engine_receipt_matches_the_diagnosis(self):
        group = [issue("MYSQL_GROUP_INPUT")]
        for text, expected in (
            ("1140 (42000): x", True),
            ("Error executing SQL: 1055 (42000): x", True),
            ("1054 (42S22): x", False),
            ("11400: x", False),
            ("timeout 1140", False),
            ("", False),
            (None, False),
            (1140, False),
        ):
            self.assertEqual(engine_confirms(text, group), expected, text)
        self.assertFalse(engine_confirms("1140 (42000): x", []))
        self.assertFalse(engine_confirms("1140 (42000): x", [issue("UNLISTED")]))


if __name__ == "__main__":
    unittest.main()
