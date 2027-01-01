"""Source-derived PostgreSQL edits. No proposal text supplies permissions."""

import re
from dataclasses import dataclass

from sqlglot import exp, tokenize
from sqlglot.errors import SqlglotError
from sqlglot.tokens import TokenType

from postsqlfix.diagnostics.dialect.loader import native_rules
from postsqlfix.repair.repair_executor import PostgreSQLFailure
from postsqlfix.repair.structural_frame import _sites, cells, first_denied
from postsqlfix.validation.bindings import expression_path


@dataclass(frozen=True)
class ScopedPlan:
    """Inputs to re-derive a terminal offer. Neither input is an edit grant."""

    question: str
    hint: str | None = None
    failure: PostgreSQLFailure | None = None

    def rebuild(self, sql, errors, schema, config):
        if self.failure is not None:
            from postsqlfix.repair.postgres_runtime import runtime_plan

            return runtime_plan(self.failure, schema, config)
        return compose(sql, errors, schema, config, hint=self.hint, question=self.question)


def _quotes(sql, delimiter):
    if not delimiter or delimiter not in sql or any(x in sql for x in ("$", "\\", "--", "/*")):
        return None
    marks = [
        t.start
        for t in tokenize(sql, read="postgres")
        if t.token_type == TokenType.UNKNOWN and t.text == delimiter
    ]
    if not marks or len(marks) % 2:
        return None
    out = list(sql)
    for left, right in zip(marks[::2], marks[1::2]):
        if not re.fullmatch(r"[\w][\w ().%/-]*", sql[left + 1 : right]):
            return None
        out[left] = out[right] = '"'
    return "".join(out)


def _endpoints(tree, schema, errors):
    """Only replace missing columns on existing, distinct base roles."""
    if not isinstance(tree, exp.Select) or tree.find(exp.With, exp.Subquery):
        return False
    source = tree.args.get("from") or tree.args.get("from_")
    if not source or schema.single_column_fks is None:
        return False
    sites = {
        (tuple(path), tuple(ref))
        for e in errors
        if e.error_type in {"COLUMN_NOT_FOUND", "COLUMN_NOT_FOUND_NEEDS_JOIN"}
        and not e.context.get("scope_path")
        for path, ref in e.context.get("edit_sites", ())
    }
    roles = {}
    replacements = {}
    pending = {
        tuple(path)
        for e in errors
        for path, _ in e.context.get("edit_sites", ())
        if ("on", None) in path
    }
    for item in [source, *tree.args.get("joins", ())]:
        table = item.this
        if (
            not isinstance(table, exp.Table)
            or not isinstance(table.this, exp.Identifier)
            or table.db
            or table.alias_column_names
            or table.alias_or_name in roles
        ):
            return False
        roles[table.alias_or_name] = table.name
        on = item.args.get("on")
        if not isinstance(on, exp.EQ):
            continue
        cols = (on.left, on.right)
        if not all(
            isinstance(c, exp.Column) and len(c.parts) == 2 and c.table in roles for c in cols
        ):
            continue
        if cols[0].table == cols[1].table or table.alias_or_name not in {c.table for c in cols}:
            continue
        bases = tuple(roles[c.table] for c in cols)
        if bases[0] == bases[1]:
            continue
        missing = [not schema.has_column(t, c.name) for t, c in zip(bases, cols)]
        if not any(missing) or any(
            m and (expression_path(c), (c.table, c.name)) not in sites
            for c, m in zip(cols, missing)
        ):
            continue
        options = {
            (left[1], right[1])
            for edge in schema.single_column_fks
            if schema.supports_fk(edge)
            for left, right in (edge, edge[::-1])
            if (left[0], right[0]) == bases
            and all(m or c.name == k for c, m, k in zip(cols, missing, (left[1], right[1])))
        }
        if len(options) != 1:
            continue
        for col, broken, name in zip(cols, missing, options.pop()):
            if broken:
                pending.discard(expression_path(col))
                if replacements.setdefault((col.table, col.name), name) != name:
                    return False
    # Preserve the original joint proposal when only part of the JOIN chain is known.
    if pending or not replacements:
        return False
    for col in tree.find_all(exp.Column):
        ref = (col.table, col.name)
        if ref in replacements:
            if (expression_path(col), ref) not in sites:
                return False
            col.set("this", exp.to_identifier(replacements[ref], quoted=True))
    return True


def render(tree):
    """Require a round trip of the entire edited AST, including protected expressions."""
    from postsqlfix.repair.frame import _query

    # SQLGlot emits ASCII bare function names in uppercase. Quoted functions
    # are Identifier nodes and keep their original spelling.
    for call in tree.find_all(exp.Anonymous):
        if isinstance(call.this, str) and call.this.isascii():
            call.set("this", call.this.upper())
    fixed = tree.sql(dialect="postgres")
    if first_denied(cells(tree), cells(_query(fixed, "postgres")), lambda *_: False) is None:
        return fixed
    return None


def reconstruct(sql, errors, schema):
    from postsqlfix.repair.frame import _query

    if not schema or not errors or any(e.context.get("diagnostic_only") for e in errors):
        return None
    rules = native_rules(schema, "postgres")
    try:
        if any(e.error_type == "PARSE_ERROR" for e in errors):
            fixed = _quotes(sql, rules.get("foreign_identifier_quote"))
            if fixed:
                _query(fixed, "postgres")
            return fixed
        cast = any(e.context.get("dialect_rule") == "FUNCTION_FLOAT_CAST" for e in errors)
        if not cast and not any(
            e.error_type in {"COLUMN_NOT_FOUND", "COLUMN_NOT_FOUND_NEEDS_JOIN"} for e in errors
        ):
            return None
        tree = _query(sql, "postgres").copy()
        if cast:
            rounds = [n for n in tree.find_all(exp.Round) if n.args.get("decimals") is not None]
            if len(rounds) != 1:
                return None
            node = rounds[0]
            node.set("this", exp.Cast(this=node.this.copy(), to=exp.DataType.build("NUMERIC")))
        elif not _endpoints(tree, schema, errors):
            return None
        return render(tree)
    except (ValueError, SqlglotError):
        return None
    return None


def compose(sql, errors, schema, config, *, hint=None, question=None):
    """Synthesize one complete plan on a private copy of the committed SQL.

    The hint is a selector for bound input slots only. Never copy a draft
    expression, literal, alias, declaration or predicate into the result.
    """
    from postsqlfix.repair.frame import _query
    from postsqlfix.repair.key_constraints import choose_keys
    from postsqlfix.repair.postgres_fields import derive, join_identifier, vocabulary
    from postsqlfix.repair.postgres_operators import apply_operators
    from postsqlfix.repair.role_paths import Links
    from postsqlfix.repair.scoped_bindings import repair_block

    if (
        not schema
        or not config
        or not errors
        or any(e.context.get("diagnostic_only") for e in errors)
    ):
        return None
    rules = config.native_rules.get("repair")
    if not rules:
        return None
    # A rejected single-block rename is not a reason to retry a different
    # subset of the same edits. Only project choices for a joint plan.
    if hint and not any(
        e.error_type
        in {"COLUMN_AMBIGUOUS", "COLUMN_NOT_FOUND_NEEDS_JOIN", "DIALECT_ISSUE", "TYPE_MISMATCH"}
        for e in errors
    ):
        return None
    try:
        if any(e.error_type == "PARSE_ERROR" for e in errors):
            from postsqlfix.repair.postgres_literals import close_numeric, complete_literal
            from postsqlfix.validation.validator import HierarchicalValidator

            unquoted = _quotes(sql, config.native_rules.get("foreign_identifier_quote"))
            if not unquoted:
                return complete_literal(sql, question, schema, rules) or close_numeric(
                    sql, schema, config
                )
            sql = unquoted
            # A lexical repair can expose new binding obligations. They
            # belong to the reconstructed input, not the proposed SQL.
            errors = (
                HierarchicalValidator(schema, "postgres", dialect_config=config)
                .validate_sql(sql)
                .errors
            )
        tree = _query(sql, "postgres").copy()
        if tree.find(exp.With):
            return None
        if {e.error_type for e in errors} == {"NESTED_AGGREGATE_FUNCTION"}:
            from postsqlfix.repair.postgres_lift import grouped_lift

            lifted = grouped_lift(tree, schema, rules.get("grouped_lift"))
            return render(lifted) if lifted is not None else None
        peer = _query(hint, "postgres") if hint else None
        changes = False
        blocks = {}
        # Keep source nodes alive while projecting grants by object identity.
        grants = list(_sites(tree, errors, str))
        for _, _, kind, col in grants:
            block = col.find_ancestor(exp.Select)
            blocks.setdefault(id(block), (block, {}))[1][id(col)] = kind
        if blocks:
            if not rules.get("single_key_paths"):
                return None
            links = Links(schema)
            pins = choose_keys(tree, grants, links)
            if pins is None:
                return None
            names = vocabulary(question, rules)
            for block, sites in blocks.values():
                join_identifier(sql, block, sites, schema)
                derive(block, sites, schema, config, question)
                if not repair_block(
                    block, sites, schema, links, peer, rules, pins.get(id(block), {}), names
                ):
                    return None
            changes = True
        if apply_operators(tree, errors, schema, config):
            changes = True
        if not changes:
            return None
        fixed = render(tree)
        if fixed != sql:
            return fixed
    except (ValueError, SqlglotError, RecursionError):
        return None
    return None
