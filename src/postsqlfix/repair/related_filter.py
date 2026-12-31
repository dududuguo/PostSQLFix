"""A positive, missing predicate may ask whether a related row exists."""

import re
from dataclasses import dataclass

from sqlglot import Dialect, exp, parse_one
from sqlglot.errors import SqlglotError

from postsqlfix.analysis.mysql_lookup import LookupEdge, quote
from postsqlfix.core.sql_parser import parse_mysql_query
from postsqlfix.diagnostics.error_model import NON_ACTIONABLE_TYPES
from postsqlfix.repair.frame import _binding_match
from postsqlfix.validation.bindings import binding_key, block_path, join_chain, scope_sources


@dataclass(frozen=True)
class RelatedFilter:
    sql: str
    missing: tuple
    description: str
    rule = "related_filter"
    export = ""


def prompt(plans, sql, question):
    options = "\n".join(f"{chr(65 + i)}. {p.description}" for i, p in enumerate(plans))
    return (
        f"Question: {question}\nFailed SQL:\n{sql}\n"
        "Choose an EXISTS filter only if one matching related record is sufficient. "
        "Each original row or JOIN pair is tested once. No related rows are returned. "
        "If the question needs a count of related records, a different relationship, "
        "or all records to match, reply NONE. Reply with one letter or NONE.\n" + options
    )


def offers(sql, errors, schema):
    rules = getattr(schema, "related_filters", ())
    active = [e for e in errors if e.error_type not in NON_ACTIONABLE_TYPES]
    if not rules or len(active) != 1 or schema.foreign_keys:
        return ()
    (issue,) = active
    ctx = issue.context
    if (
        issue.error_type != "COLUMN_NOT_FOUND"
        or "recursive_slot" in ctx
        or any(
            ctx.get(k)
            for k in (
                "diagnostic_only",
                "heuristic_join",
                "keep_role",
                "lookup_plans",
                "fk_paths",
                "qualifier_owners",
            )
        )
    ):
        return ()
    try:
        alias, field = ctx["reference"].split(".")
        if not any(r[3].lower() == field.lower() for r in rules) or "_pf_related" in sql.lower():
            return ()
        tree = parse_mysql_query(sql)
        if (
            tree.find(exp.Into, exp.Lock, exp.Parameter, exp.Placeholder)
            or any(n.comments for n in tree.walk())
            or any(n.args.get("recursive") for n in tree.find_all(exp.With))
        ):
            return ()
        fold = schema.lower_case_table_names
        norm = str.lower if fold else str
        blocks, bad = scope_sources(tree, fold)
        i = ctx.get("scope_index")
        if bad or type(i) is not int or not 0 <= i < len(blocks):
            return ()
        scope = list(blocks)[i]
        entries = blocks[scope]
        role = norm(alias)
        src = entries[role]
        if (
            not isinstance(src, exp.Table)
            or src.db
            or src.catalog
            or block_path(scope) != ctx["scope_path"]
        ):
            return ()
        table = schema.table_key(src.name)
        if field.lower() in {n.lower() for n in schema.columns[table]}:
            return ()
        (col,) = [
            c
            for c in scope.expression.find_all(exp.Column)
            if norm(c.table) == role and c.name.lower() == field.lower()
        ]
        if (
            col.db
            or col.catalog
            or col.find_ancestor(exp.Select) is not scope.expression
            or binding_key(scope, col, blocks, schema) != ctx.get("binding_key")
        ):
            return ()
        pred = col.parent
        if not isinstance(pred, (exp.EQ, exp.GT, exp.GTE, exp.LT, exp.LTE)):
            return ()
        node = pred
        while isinstance(node.parent, (exp.And, exp.Paren)):
            node = node.parent
        clause = node.parent
        if isinstance(clause, exp.Join):
            if (
                clause.args.get("on") is not node
                or not isinstance(pred, exp.EQ)
                or clause.method
                or clause.side
            ):
                return ()
            peer = pred.left if col is pred.right else pred.right
            visible = join_chain(scope.expression, fold, clause)
            if (
                not isinstance(peer, exp.Column)
                or len(peer.parts) != 2
                or peer.name.lower() != field.lower()
                or norm(peer.table) == role
                or not {role, norm(peer.table)} <= visible
                or not isinstance(entries[norm(peer.table)], exp.Table)
                or norm(clause.this.alias_or_name) not in {role, norm(peer.table)}
            ):
                return ()
        elif (
            not isinstance(clause, exp.Where)
            or col is not pred.left
            or not isinstance(pred.right, exp.Literal)
        ):
            return ()
        tokens = Dialect.get_or_raise("mysql").tokenize(sql)
        start = pred.left.args["table"].meta["start"]
        if isinstance(pred.right, exp.Column):
            end = pred.right.this.meta["end"] + 1
        else:
            j = next(j for j, t in enumerate(tokens) if t.start == col.this.meta["start"])
            end = tokens[j + 2].end + 1
        lo, hi = col.args["table"].meta["start"], col.this.meta["end"] + 1
        if not start <= lo < hi <= end:
            return ()
        results = []
        for source, related, key, name in rules:
            if source != table or name.lower() != field.lower() or related not in schema.columns:
                continue
            if (
                source == related
                or related.lower() in {s.lower() for s in scope.cte_sources}
                or any(
                    isinstance(t, exp.Table) and schema.table_key(t.name) == related
                    for t in entries.values()
                )
                or name not in schema.columns[related]
                or key not in schema.columns[related]
                or key not in schema.columns[table]
            ):
                continue
            typ = (schema.get_column_type(related, name) or "").lower()
            if isinstance(clause, exp.Where):
                if not (
                    (typ.startswith(("varchar", "char")) and pred.right.is_string)
                    or (
                        typ.startswith(("int", "bigint", "decimal", "float", "double"))
                        and not pred.right.is_string
                        and re.fullmatch("[0-9]+", pred.right.this)
                    )
                ):
                    continue
            elif (
                typ
                != (
                    schema.get_column_type(
                        schema.table_key(entries[norm(peer.table)].name), peer.name
                    )
                    or ""
                ).lower()
                or not typ
            ):
                continue
            edge = next(
                (
                    e
                    for e in schema.lookup_edges
                    if type(e) is LookupEdge
                    and (e.source, e.target, e.key, e.target_key) == (related, source, key, key)
                    and 0 < e.matched <= e.rows
                ),
                None,
            )
            if not edge:
                continue
            atom = sql[start:lo] + "_pf_related." + quote(name) + sql[hi:end]
            link = f"_pf_related.{quote(key)} = {quote(alias)}.{quote(key)}"
            exists = (
                f"EXISTS (SELECT 1 FROM {quote(related)} AS _pf_related WHERE {link} AND {atom})"
            )
            candidate = sql[:start] + exists + sql[end:]
            # Rebuild the atom independently. A truncated literal or a misplaced
            # bound variable must not enlarge the edit.
            check = pred.copy()
            ref = check.left if col is pred.left else check.right
            ref.set("table", exp.to_identifier("_pf_related"))
            ref.set("this", exp.to_identifier(name, quoted=True))
            expected = tree.copy()
            (site,) = [c for c in expected.find_all(exp.Column) if c.this.meta.get("end") == hi - 1]
            sub = parse_one(exists, read="mysql")
            if not _binding_match(check, sub.this.args["where"].this.right, {}):
                continue
            site.parent.replace(sub)
            if _binding_match(expected, parse_mysql_query(candidate), {}):
                results.append(
                    RelatedFilter(
                        candidate,
                        (ctx["reference"].casefold(),),
                        f"Keep the {source} row or pair if a {related} row matches on {key} and "
                        f"satisfies {atom}. {edge.matched}/{edge.rows} related rows match before the filter.",
                    )
                )
        return tuple(results)
    except (
        SqlglotError,
        KeyError,
        IndexError,
        StopIteration,
        ValueError,
        RecursionError,
        TypeError,
    ):
        return ()
