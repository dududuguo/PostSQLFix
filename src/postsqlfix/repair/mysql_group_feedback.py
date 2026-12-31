"""One diagnosed GROUP BY insertion per unsuccessful execution, no partial publish."""

import re
from dataclasses import dataclass

from sqlglot import Dialect, exp
from sqlglot.errors import SqlglotError

from postsqlfix.core.sql_parser import parse_mysql_query
from postsqlfix.repair.frame import _binding_match
from postsqlfix.validation.bindings import binding_key, block_path, scope_sources

# Never splice engine text into a SQL statement. It can only select a
# previously bound read already present in the indicated projection.
_CODE = re.compile(
    r"^(?:Error executing SQL:\s*)?(1055|1140)\s+\(42000\):\s*"
    r"(?:In aggregated query without GROUP BY, )?expression #([1-9]\d*) of SELECT list "
    r"(?:is not in GROUP BY clause and )?contains nonaggregated column "
    r"'(?:[\w$]+\.)?([\w$]+)\.([\w$]+)'[^'\n]*sql_mode=only_full_group_by\s*$",
    re.I,
)


@dataclass(frozen=True)
class UnionProbe:
    """Static sites in one direct UNION ALL arm. Not a grant to edit them."""

    path: tuple
    code: str
    sites: frozenset


def union_probe(previous, proposed):
    bindings = [e for e in previous if e.error_type == "COLUMN_NOT_FOUND"]
    if len(bindings) != 1 or not proposed:
        return None
    path = bindings[0].context.get("scope_path")
    if path not in ((("this", None),), (("expression", None),)):
        return None
    if any(e.context.get("scope_path") != path for e in (*previous, *proposed)):
        return None
    if len(previous) == len(proposed) == 1 and proposed[0].error_type == "GROUP_BY_INCONSISTENCY":
        ctx = proposed[0].context
        if ctx.get("table") and ctx.get("column"):
            return UnionProbe(path, "1055", frozenset([(ctx["table"], ctx["column"])]))
        return None

    def sites(errors):
        found = set()
        for e in errors:
            if (
                e.error_type != "MYSQL_GROUP_INPUT"
                or not e.context.get("diagnostic_only")
                or not e.context.get("group_site")
            ):
                return None
            found.add(e.context["group_site"])
        return frozenset(found)

    old = sites(e for e in previous if e is not bindings[0])
    new = sites(proposed)
    if old is not None and new and old <= new:
        return UnionProbe(path, "1140", new)


@dataclass(frozen=True)
class GroupRetry:
    # Only the original, independently authorized repair and its actual
    # execution diagnostics. No caller-provided column edits.
    proposal: str
    diagnostics: tuple[str, ...]
    probe: UnionProbe | None = None


def direct_union(sql, probe):
    """Restrict new probes to two direct SELECT arms and existing projections."""
    try:
        tree = parse_mysql_query(sql)
    except (SqlglotError, ValueError, RecursionError):
        return None
    if (
        not isinstance(tree, exp.Union)
        or tree.args.get("distinct") is not False
        or not all(isinstance(arm, exp.Select) for arm in (tree.left, tree.right))
        or probe.path not in ((("this", None),), (("expression", None),))
    ):
        return None
    arm = tree.left if probe.path == (("this", None),) else tree.right
    if bool(arm.args.get("group")) != (probe.code == "1055"):
        return None
    projected = {
        (col.table, col.name)
        for item in arm.expressions
        if isinstance(col := item.unalias(), exp.Column) and not col.is_star
    }
    return tree if probe.sites and probe.sites <= projected else None


def confirmed_source(witness, errors, schema, config):
    """Recompute the static arm evidence independently at the closing frame."""
    if witness.probe is None:
        return all(
            e.error_type
            in {
                "COLUMN_NOT_FOUND",
                "COLUMN_NOT_FOUND_NEEDS_JOIN",
                "TABLE_NOT_IN_FROM",
                "COLUMN_AMBIGUOUS",
            }
            for e in errors
        )
    from postsqlfix.validation.mysql_blocks import block_issues
    from postsqlfix.validation.mysql_grouping import group_issues

    tree = direct_union(witness.proposal, witness.probe)
    if tree is None:
        return False
    scopes, bad = scope_sources(tree, schema.lower_case_table_names)
    if bad:
        return False
    issues = list(block_issues(tree, config.structural_rules, schema, witness.proposal))
    for scope, sources in scopes.items():
        issues.extend(group_issues(scope, sources, schema))
    return union_probe(errors, issues) == witness.probe


def _resolve(tree, schema, diagnostic):
    code, index, role, name = diagnostic.groups()
    norm = str.lower if schema.lower_case_table_names else str
    scopes, bad = scope_sources(tree, schema.lower_case_table_names)
    if bad:
        return None
    owner = {id(b.expression): b for b in scopes}
    arms = (tree.left, tree.right) if isinstance(tree, exp.Union) else (tree,)
    found = []
    for arm in arms:
        if not isinstance(arm, exp.Select) or id(arm) not in owner:
            return None
        q = owner[id(arm)]
        if (
            len(arm.expressions) < int(index)
            or any(i.is_star for i in arm.expressions)
            or arm.args.get("distinct")
            or bool(arm.args.get("group")) != (code == "1055")
        ):
            continue
        item = arm.expressions[int(index) - 1].unalias()
        if not isinstance(item, (exp.Column, exp.Exists)):
            continue
        for c in item.find_all(exp.Column):
            if (
                not c.table
                or norm(c.table) != norm(role)
                or c.name.casefold() != name.casefold()
                or c.db
                or c.catalog
                or c.is_star
            ):
                continue
            reader = owner.get(id(c.find_ancestor(exp.Select)))
            if reader and binding_key(reader, c, scopes, schema)[1] == block_path(q):
                found.append((arm, c))
    return found[0] if len(found) == 1 else None


def _insert(sql, tree, arm, col):
    group = arm.args.get("group")
    if group:
        if (
            not group.expressions
            or any(v for k, v in group.args.items() if k != "expressions")
            or any(
                not isinstance(c, exp.Column) or c.is_star or _binding_match(c, col, {})
                for c in group.expressions
            )
        ):
            return None
        pos = group.expressions[-1].this.meta["end"] + 1
        prefix = ", "
    else:
        if (
            not isinstance(tree, exp.Union)
            or tree.args.get("distinct") is not False
            or any(arm.args.get(k) for k in ("having", "order", "limit", "windows"))
            or not any(
                a.find_ancestor(exp.Select, exp.Window) is arm for a in arm.find_all(exp.AggFunc)
            )
        ):
            return None
        # Preserve original dialect spellings such as VAR_POP.
        pos, depth, separators = len(sql), 0, []
        for token in Dialect.get_or_raise("mysql").tokenize(sql):
            t = token.token_type.name
            depth += (t == "L_PAREN") - (t == "R_PAREN")
            if depth == 0 and t in ("UNION", "ORDER_BY", "LIMIT", "SEMICOLON"):
                separators.append((t, token.start))
        if (
            not separators
            or separators[0][0] != "UNION"
            or any(k == "UNION" for k, _ in separators[1:])
        ):
            return None
        if arm is tree.left:
            pos = separators[0][1]
        elif len(separators) > 1:
            pos = separators[1][1]
        group = exp.Group(expressions=[])
        arm.set("group", group)
        prefix = " GROUP BY "
    group.append("expressions", col.copy())
    result = sql[:pos] + prefix + col.sql(dialect="mysql") + " " + sql[pos:]
    return result if _binding_match(tree, parse_mysql_query(result), {}) else None


def _new_group_inputs(sql, left, schema, probe=None):
    """A new group can expose another direct read in this arm. Reanalyze it."""
    from postsqlfix.validation.mysql_grouping import group_issues

    tree = parse_mysql_query(sql).copy()
    target = tree.left if left else tree.right
    scopes, bad = scope_sources(tree, schema.lower_case_table_names)
    if bad:
        return None
    block = next(b for b in scopes if b.expression is target)
    fields = []
    for issue in group_issues(block, scopes[block], schema):
        if issue.error_type != "GROUP_BY_INCONSISTENCY":
            return None
        ctx = issue.context
        if probe and (ctx.get("table"), ctx.get("column")) not in probe.sites:
            return None
        hits = [
            c
            for item in target.expressions
            if isinstance(c := item.unalias(), exp.Column)
            and c.table
            and c.table == ctx.get("table")
            and c.name == ctx.get("column")
        ]
        if not hits:
            return None
        fields.append(hits[0])
    for col in fields:
        sql = _insert(sql, tree, target, col)
        if not sql:
            return None
        tree = parse_mysql_query(sql).copy()
        target = tree.left if left else tree.right
    return sql


def group_site(errors):
    if len(errors) != 1 or errors[0].error_type != "GROUP_BY_INCONSISTENCY":
        return None
    site = errors[0].context
    if site.get("scope_path") == () and site.get("table") and site.get("column"):
        return site["table"], site["column"]


def matches_site(site, error, schema):
    match = _CODE.fullmatch(error) if isinstance(error, str) else None
    if isinstance(site, UnionProbe):
        norm = str.lower if schema.lower_case_table_names else str
        return bool(
            match
            and match[1] == site.code
            and any(
                norm(match[3]) == norm(t) and match[4].casefold() == c.casefold()
                for t, c in site.sites
            )
        )
    if not site or not match or match[1] != "1055":
        return False
    norm = str.lower if schema.lower_case_table_names else str
    return norm(match[3]) == norm(site[0]) and match[4].casefold() == site[1].casefold()


def continue_group(proposal, config):
    """Use a fresh 1055 only to select an already diagnosed outer group site.

    Unlike a rejected binding, this SQL is the committed tip. The ordinary
    frame checks the new edit directly, with no GroupRetry closing grant.
    """
    error = proposal.execution_error
    if not matches_site(group_site(proposal.validation_errors), error, proposal.schema):
        return 0
    sql = rebuild(GroupRetry(proposal.current_sql, (error,)), proposal.schema, config)
    if not sql:
        return 0
    proposal.current_sql = sql
    return 1


def rebuild(witness, schema, config):
    rules = getattr(config, "structural_rules", {})
    if (
        not rules.get("only_full_group_by")
        or not rules.get("follow_group_diagnostics")
        or schema is None
        or not witness.diagnostics
    ):
        return None
    sql = witness.proposal
    probe = witness.probe
    if probe and (
        len(witness.diagnostics) != 1 or not matches_site(probe, witness.diagnostics[0], schema)
    ):
        return None
    try:
        for error in witness.diagnostics:
            diagnostic = _CODE.fullmatch(error) if isinstance(error, str) else None
            if diagnostic is None:
                return None
            tree = parse_mysql_query(sql).copy()
            if (
                not isinstance(tree, (exp.Select, exp.Union))
                or any(n.comments for n in tree.walk())
                or any(w.args.get("recursive") for w in tree.find_all(exp.With))
                or tree.find(exp.Placeholder, exp.Parameter)
            ):
                return None
            hit = _resolve(tree, schema, diagnostic)
            if hit is None:
                return None
            if probe:
                if not isinstance(tree, exp.Union) or tree.args.get("distinct") is not False:
                    return None
                arm = tree.left if probe.path == (("this", None),) else tree.right
                if hit[0] is not arm or not isinstance(
                    arm.expressions[int(diagnostic[2]) - 1].unalias(), exp.Column
                ):
                    return None
            sql = _insert(sql, tree, *hit)
            if sql and diagnostic[1] == "1140":
                sql = _new_group_inputs(sql, hit[0] is tree.left, schema, probe)
            if not sql:
                return None
        return sql
    except (
        SqlglotError,
        KeyError,
        ValueError,
        TypeError,
        IndexError,
        RecursionError,
        StopIteration,
    ):
        return None
