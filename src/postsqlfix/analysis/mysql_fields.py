"""Field-specific lookup receipts on the immutable BEAVER snapshot."""

from copy import copy
from dataclasses import dataclass

from sqlglot import exp, parse_one
from sqlglot.errors import SqlglotError

from postsqlfix.analysis.mysql_lookup import (
    CompositeEdge,
    LookupEdge,
    LookupPlan,
    _references,
    plans_for,
    quote,
    render_plan,
)
from postsqlfix.core.mysql_reference import reference_parts
from postsqlfix.core.sql_parser import parse_mysql_query
from postsqlfix.validation.bindings import binding_key, block_path, scope_sources


@dataclass(frozen=True)
class Receipt:
    edge: LookupEdge
    field: str
    role: str
    populated: int
    canonical: bool


def valid(rows, joined, hits, populated, conflicts):
    return (
        all(type(x) is int for x in (rows, joined, hits, populated, conflicts))
        and 0 < populated <= hits <= rows == joined
        and conflicts == 0
    )


def profile_fields(schema, cursor, rules):
    if schema.foreign_keys:
        return ()
    result = []
    for rule in rules:
        target, field = rule["target"], rule["field"]
        keys = tuple(tuple(k) for k in rule["keys"])
        check = rule.get("corroborate")
        canonical = rule.get("canonical", False)
        if (
            len(keys) not in (1, 2)
            or type(canonical) is not bool
            or any(len(k) != 2 for k in keys)
            or field in {b for _, b in keys}
            or any(len(set(side)) != len(keys) for side in zip(*keys))
        ):
            raise ValueError("Invalid field lookup rule")
        for source in rule["sources"]:
            left = schema.columns.get(source, ())
            right = schema.columns.get(target, ())
            if source == target or field in left or field not in right:
                continue
            if not all(
                a in left
                and b in right
                and schema.get_column_type(source, a)
                and schema.get_column_type(source, a) == schema.get_column_type(target, b)
                for a, b in keys + ((tuple(check),) if check else ())
            ):
                continue
            on = " AND ".join(f"l.{quote(a)} = r.{quote(b)}" for a, b in keys)
            match = "r." + quote(keys[0][1])
            bad = "0"
            if check:
                a, b = check
                bad = (
                    f"COUNT(CASE WHEN {match} IS NOT NULL AND "
                    f"(l.{quote(a)} = r.{quote(b)}) IS NOT TRUE THEN 1 END)"
                )
            cursor.execute(
                f"SELECT (SELECT COUNT(*) FROM {quote(source)}), COUNT(*), "
                f"COUNT({match}), COUNT(r.{quote(field)}), {bad} "
                f"FROM {quote(source)} l LEFT JOIN {quote(target)} r ON {on}"
            )
            rows, joined, hits, populated, conflicts = cursor.fetchone()
            if not valid(rows, joined, hits, populated, conflicts):
                continue
            args = (source, keys[0][0], target, keys[0][1], hits, rows)
            edge = (
                LookupEdge(*args) if len(keys) == 1 else CompositeEdge(*args, additional=keys[1:])
            )
            result.append(Receipt(edge, field, rule["role"], populated, canonical))
    return tuple(dict.fromkeys(result))


@dataclass(frozen=True)
class FieldPlan:
    source: str
    sql: str
    block: int
    reference: str
    receipt: Receipt
    on: bool

    @property
    def column(self):
        return self.receipt.edge.target + "." + self.receipt.field

    @property
    def replacement(self):
        return self.column

    action = "field_lookup"


def direct(options):
    if len(options) != 1:
        return None
    p = options[0]
    r = p.receipt
    if r.canonical and not p.on and r.populated == r.edge.rows:
        return p


def prompt(sql, question, plans):
    lines = []
    for i, p in enumerate(plans):
        r = p.receipt
        e = r.edge
        pairs = ((e.key, e.target_key),) + getattr(e, "additional", ())
        keys = " AND ".join(f"{e.source}.{a} = {e.target}.{b}" for a, b in pairs)
        how = (
            "scalar lookup in ON, keeping the other operand and comparison unchanged"
            if p.on
            else "LEFT JOIN"
        )
        lines.append(
            f"{chr(65 + i)}. Block {p.block + 1}: {p.reference} -> {p.column} "
            f"({r.role}). {how} via {keys}. {r.populated}/{e.rows} source rows "
            "have a value. Unmatched rows yield NULL."
        )
    return (
        f"Question: {question}\nFailing MySQL:\n{sql}\n"
        "Choose one field source consistent with the entity, time and population requested. "
        "A filter may drop unmatched rows. Do not infer a general ID from a subset. "
        "A year comparison still matches all terms of that year. "
        "Reply with one letter or NONE if the role or coverage is unsupported.\n" + "\n".join(lines)
    )


def _on_lookup(sql, tree, block, col, receipt, sources, schema):
    # Appending a JOIN cannot make its alias visible inside an earlier ON.
    # Keep the existing comparison and replace only the invalid operand.
    from postsqlfix.repair.frame import _binding_match

    e = receipt.edge
    eq = col.parent
    if (
        not receipt.canonical
        or receipt.populated != e.rows
        or isinstance(e, CompositeEdge)
        or not isinstance(eq, exp.EQ)
        or not col.table
    ):
        return None
    peer = eq.right if eq.left is col else eq.left
    if (
        not isinstance(peer, exp.Column)
        or not peer.table
        or peer.table.lower() == col.table.lower()
        or peer.name.lower() != col.name.lower()
        or peer.db
        or peer.catalog
    ):
        return None
    norm = str.lower if schema.lower_case_table_names else str
    other = sources.get(norm(peer.table))
    if not isinstance(other, exp.Table) or receipt.field not in schema.columns.get(
        schema.table_key(other.name), ()
    ):
        return None
    if any(name.lower() == e.target.lower() for name in block.cte_sources):
        return None
    qualifier = "_psf_field"
    if qualifier.lower() == col.table.lower():
        return None
    text = (
        f"(SELECT {qualifier}.{quote(receipt.field)} FROM {quote(e.target)} AS {qualifier} "
        f"WHERE {qualifier}.{quote(e.target_key)} = {quote(col.table)}.{quote(e.key)})"
    )
    start, end = col.args["table"].meta["start"], col.this.meta["end"] + 1
    if sql[start:end].count(".") != 1 or any(mark in sql[start:end] for mark in ("/*", "--", "#")):
        return None
    result = sql[:start] + text + sql[end:]
    expected = tree.copy()
    sites = [c for c in expected.find_all(exp.Column) if c.this.meta.get("end") == end - 1]
    if len(sites) != 1:
        return None
    sites[0].replace(parse_one(text, read="mysql"))
    return result if _binding_match(expected, parse_mysql_query(result), {}) else None


def field_options(sql, errors, schema, *, allow_single=False):
    from postsqlfix.repair.frame import _binding_match

    receipts = getattr(schema, "field_lookups", ())
    if (
        not receipts
        or schema.foreign_keys
        or not errors
        or any(
            e.error_type != "COLUMN_NOT_FOUND"
            or "recursive_slot" in e.context
            or any(
                e.context.get(k)
                for k in (
                    "diagnostic_only",
                    "heuristic_join",
                    "keep_role",
                    "fk_paths",
                    "qualifier_owners",
                )
            )
            for e in errors
        )
    ):
        return []
    existing = [p for e in errors for p in e.context.get("lookup_plans", ())]
    if existing and not (
        allow_single and len(existing) == 1 and isinstance(existing[0], LookupPlan)
    ):
        return []
    if not any(
        e.target and e.target.casefold().endswith(r.field.casefold())
        for e in errors
        for r in receipts
    ):
        return []
    try:
        tree = parse_mysql_query(sql)
        blocks, bad = scope_sources(tree, schema.lower_case_table_names)
        if bad:
            return []
        scopes = list(blocks)
        norm = str.lower if schema.lower_case_table_names else str
        result, seen = [], set()
        for error in errors:
            ctx = error.context
            i, ref = ctx.get("scope_index"), ctx.get("reference")
            if not ref or type(i) is not int or not 0 <= i < len(scopes) or (i, ref) in seen:
                continue
            seen.add((i, ref))
            block = scopes[i]
            sources = blocks[block]
            parts = reference_parts(ref)
            if (
                len(parts) not in (1, 2)
                or not sources
                or block_path(block) != ctx.get("scope_path")
                or not isinstance(block.expression, exp.Select)
                or any(not isinstance(t, exp.Table) or t.db or t.catalog for t in sources.values())
                or any(
                    j.method or j.args.get("using")
                    for j in block.expression.args.get("joins") or ()
                )
            ):
                continue
            if len(parts) == 1 and len(sources) != 1:
                continue
            alias = norm(parts[0]) if len(parts) == 2 else next(iter(sources))
            if alias not in sources:
                continue
            table = schema.table_key(sources[alias].name)
            refs = _references(block, ref)
            if not refs or any(
                c.db
                or c.catalog
                or c.is_star
                or binding_key(block, c, blocks, schema) != ctx.get("binding_key")
                for c in refs
            ):
                continue
            on = any(isinstance(c.find_ancestor(exp.Join, exp.Select), exp.Join) for c in refs)
            for receipt in receipts:
                edge = receipt.edge
                if (
                    edge.source != table
                    or receipt.field.casefold() != parts[-1].casefold()
                    or receipt.field in schema.columns.get(table, ())
                    or receipt.field not in schema.columns.get(edge.target, ())
                    or not 0 < receipt.populated <= edge.matched <= edge.rows
                ):
                    continue
                if on:
                    if len(refs) != 1 or len(seen) > 1 or len(errors) != 1:
                        continue
                    candidate = _on_lookup(sql, tree, block, refs[0], receipt, sources, schema)
                else:
                    view = copy(schema)
                    view.lookup_edges = (edge,)
                    # A descendant's own alias cannot capture this outer read.
                    plans = [
                        p
                        for p in plans_for(block, i, sources, view, error, closing=True)
                        if isinstance(p, LookupPlan) and p.alias == alias and p.preserves_names()
                    ]
                    if len(plans) != 1:
                        continue
                    candidate = render_plan(sql, plans[0])
                    if not _binding_match(
                        plans[0].materialize(tree), parse_mysql_query(candidate), {}
                    ):
                        continue
                if candidate and (not existing or render_plan(sql, existing[0]) == candidate):
                    result.append(FieldPlan(sql, candidate, i, ref, receipt, on))
        return result
    except (SqlglotError, KeyError, IndexError, ValueError, RecursionError, StopIteration):
        return []
