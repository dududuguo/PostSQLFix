"""Supply missing fields inside the failing physical role, without changing consumers."""

import re
from collections import defaultdict
from dataclasses import dataclass, replace

from sqlglot import exp
from sqlglot.errors import SqlglotError

from postsqlfix.analysis.mysql_extensions import ForeignDimension, Suffix
from postsqlfix.analysis.mysql_lookup import LookupPlan, quote
from postsqlfix.core.mysql_reference import column_key
from postsqlfix.core.sql_parser import parse_mysql_query
from postsqlfix.diagnostics.error_model import NON_ACTIONABLE_TYPES
from postsqlfix.repair.frame import _binding_match
from postsqlfix.repair.scoped_group import GroupChoice
from postsqlfix.validation.bindings import (
    binding_key,
    block_path,
    invalid_join_reference,
    join_chain,
    protected_output,
    scope_sources,
    visible_entries,
)


@dataclass(frozen=True)
class Extension:
    sql: str
    # owner scope, alias, evidence
    slots: tuple
    missing: tuple
    in_on: bool
    alternate: bool = False
    mixed: bool = False
    group: GroupChoice | None = None

    @property
    def automatic(self):
        return (
            bool(self.slots)
            and not self.in_on
            and not self.alternate
            and not self.mixed
            and self.group is None
            and all(r.complete() for _, _, r in self.slots)
        )

    def grouping_note(self):
        if not self.group:
            return ""
        q = self.group
        block = "/".join(k if i is None else f"{k}[{i}]" for k, i in q.path) or "outer SELECT"
        keys = ", ".join(f"{a}.{c}" for a, c, _ in q.keys)
        return (
            f" In {block}, also {'extend GROUP BY with' if q.existing else 'group by'} {keys}. "
            "This can split groups. Accept only if the request needs one summary per resulting "
            "group. Reject a different grouping, a grand total or individual detail rows."
        )

    def confirms(self, error):
        match = re.match(
            r"^(?:Error executing SQL: )?1054(?: \(42S22\))?:? Unknown column '([^']+)'",
            error or "",
            re.I,
        )
        return bool(match and match[1].casefold() in self.missing)

    def prompt(self, sql, question):
        lines = []
        for i, alias, r in self.slots:
            d = r.dimension
            lines.append(
                f"Block {i + 1}, {d.source} AS {alias}: supply {alias}.{r.field} "
                f"from {d.describe(alias, r.field)}. "
                f"{r.populated}/{r.rows} source rows have a value."
            )
        return (
            f"Question: {question}\nFailed MySQL:\n{sql}\n"
            "A. Add only the missing fields to their existing sources:\n"
            + "\n".join(lines)
            + "\nEach lookup preserves source row counts. Unmatched values are NULL. "
            "A comparison can exclude those rows and aggregates may omit them. "
            + (
                self.grouping_note()
                if self.group
                else "The original joins, filters and grouping remain."
            )
            + " Reply A if all edits fit the requested roles and population. "
            "Reply NONE if the role is wrong or coverage is insufficient."
        )

    def binary_prompt(self, question):
        # One vote covers every field and any proposed change to the grain.
        lines = []
        for _, alias, r in self.slots:
            d = r.dimension
            lines.append(
                f"{alias}.{r.field} on {d.source} -> {d.describe(alias, r.field)}. "
                f"{r.populated}/{r.rows} rows have values."
            )
        decision = (
            "1: correct field, entity and period.\n"
            "0: wrong field, entity or period, or missing data is unacceptable.\n"
        )
        if self.group:
            decision = (
                "1: all field mappings fit and the request needs this exact grouping.\n"
                "0: wrong role or period, insufficient coverage, any extra or missing key, "
                "detail rows, one grand total or uncertainty.\n"
            )
        return (
            "MySQL error 1054: unknown column. Is this the correct source for the requested field?\n"
            + "\n".join(lines)
            + "\nThe source row count stays the same. Missing values are NULL. Filters and aggregates may omit them.\n"
            + (self.grouping_note().strip() + "\n" if self.group else "")
            + f"Request: {question}\n"
            + decision
            + "Return only 1 or 0.\nAnswer:"
        )

    def last_option(self, count):
        details = "; ".join(
            f"block {i + 1} {alias}.{r.field} from {r.dimension.describe(alias, r.field)} "
            f"({r.populated}/{r.rows} populated)"
            for i, alias, r in self.slots
        )
        return (
            f"\n{chr(65 + count)}. Supply all listed fields inside their original sources: "
            f"{details}. No extra source rows. Missing values remain NULL."
            + self.grouping_note()
            + " Use NONE if no listed option fits the requested role and coverage."
        )


def _anchored(join, fold):
    norm = str.lower if fold else str
    role = norm(join.this.alias_or_name)
    prior = join_chain(join.parent, fold, join) - {role}
    pending = [join.args["on"]]
    while pending:
        test = pending.pop().unnest()
        if isinstance(test, exp.And):
            pending.extend((test.left, test.right))
        elif isinstance(test, exp.EQ) and all(
            isinstance(c, exp.Column) and len(c.parts) == 2 for c in (test.left, test.right)
        ):
            a, b = norm(test.left.table), norm(test.right.table)
            if (a == role and b in prior) or (b == role and a in prior):
                return True
    return False


def _alternate(error, receipt, alias):
    # A new relationship must supply the exact same field from the same
    # physical roles. A different alias or spelling is not a new route.
    ctx, d = error.context, receipt.dimension
    if isinstance(d, ForeignDimension):
        # A diagnostic may rank another destination first. Only an exact
        # one-hop grant for this field is usable, never a prefix of a path.
        route = (d.link(),)
        return (
            bool(ctx.get("fk_paths"))
            and not ctx.get("lookup_plans")
            and ctx["fk_target"][1].casefold() == receipt.field.casefold()
            and (route in ctx["fk_paths"] or route in ctx.get("fk_direct", ()))
        )
    prior = ctx.get("lookup_plans", ())
    return (
        not isinstance(d, Suffix)
        and bool(prior)
        and all(
            isinstance(p, LookupPlan)
            and p.block == ctx["scope_index"]
            and p.reference == ctx["reference"]
            and not p.extra
            and p.alias == alias
            and p.edge.source == d.source
            and p.edge.target == d.target
            and p.column.casefold() == receipt.field.casefold()
            and set(((p.edge.key, p.edge.target_key),) + getattr(p.edge, "additional", ()))
            != set(d.keys)
            for p in prior
        )
    )


def _slots(tree, active, schema, available):
    fold = schema.lower_case_table_names
    norm = str.lower if fold else str
    blocks, bad = scope_sources(tree, fold)
    if bad:
        return
    scopes = list(blocks)
    index = {block_path(s): i for i, s in enumerate(scopes)}
    if len(index) != len(scopes):
        return
    targets = defaultdict(dict)
    approved = set()
    in_on = False
    shadow = {c.alias.casefold() for c in tree.find_all(exp.CTE)}
    for e in active:
        ctx = e.context
        i, ref, key = ctx["scope_index"], ctx["reference"], ctx["binding_key"]
        if (
            type(i) is not int
            or not 0 <= i < len(scopes)
            or len(key) != 4
            or key[0] != ctx["scope_path"]
            or block_path(scopes[i]) != key[0]
            or key[1] not in index
            or key[2][0] != "table"
        ):
            return
        table = key[2][1]
        (dim,) = available[table, key[3]]
        if (
            not isinstance(dim.dimension, Suffix) and dim.dimension.target.casefold() in shadow
        ) or key[3] in {c.casefold() for c in schema.columns[table]}:
            return
        reader = scopes[i]
        owner = scopes[index[key[1]]]
        refs = [
            c
            for c in reader.find_all(exp.Column)
            if c.find_ancestor(exp.Select) is reader.expression and column_key(c) == ref
        ]
        if not refs:
            return
        for c in refs:
            if (
                c.db
                or c.catalog
                or c.is_star
                or protected_output(reader, c)
                or invalid_join_reference(c, reader, fold)
                or binding_key(reader, c, blocks, schema) != key
            ):
                return
            sources = blocks[owner]
            alias = norm(c.table) if c.table else next(iter(sources))
            if not c.table and (len(sources) != 1 or reader is not owner):
                return
            if isinstance(dim.dimension, ForeignDimension) and (
                reader is not owner
                or not c.table
                or e.error_type != "COLUMN_NOT_FOUND_NEEDS_JOIN"
                or any(
                    isinstance(t, exp.Table) and schema.table_key(t.name) == dim.dimension.target
                    for t in sources.values()
                )
            ):
                return
            if e.error_type == "COLUMN_NOT_FOUND_NEEDS_JOIN" and not _alternate(e, dim, alias):
                return
            source = sources[alias]
            if (
                not isinstance(source, exp.Table)
                or schema.table_key(source.name) != table
                or not isinstance(source.this, exp.Identifier)
                or any(k not in ("this", "alias") and v for k, v in source.args.items())
                or not isinstance(owner.expression, exp.Select)
                or any(p.is_star for p in owner.expression.selects)
                or any(
                    j.method or j.args.get("using")
                    for j in owner.expression.args.get("joins") or ()
                )
            ):
                return
            targets[index[key[1]], alias][key[3]] = dim
            approved.add(id(c))
            join = c.find_ancestor(exp.Join, exp.Select)
            if isinstance(join, exp.Join):
                if not _anchored(join, fold):
                    return
                in_on = True
    # A bare read in a descendant can silently become correlated. Inspect all
    # visible owners, not just the name of its nearest FROM table.
    for reader in scopes:
        for c in reader.find_all(exp.Column):
            if id(c) in approved or c.find_ancestor(exp.Select) is not reader.expression:
                continue
            for b, entries in visible_entries(reader, c, blocks, fold):
                j = index[block_path(b)]
                if any(
                    (not c.table or norm(c.table) == alias)
                    and c.name.casefold() in targets.get((j, alias), {})
                    for alias in entries
                ):
                    return
                if c.table and norm(c.table) in entries:
                    break
    return targets, scopes, blocks, in_on


def _wrapper(table, fields):
    dimensions = {}
    outputs = ["_pf_base.*"]
    for r in fields:
        d = r.dimension
        if isinstance(d, Suffix):
            outputs.append(
                f"SUBSTRING_INDEX(_pf_base.{quote(d.identifier)},'.',-1) AS {quote(r.field)}"
            )
            continue
        alias = dimensions.setdefault(d, f"_pf_dim{len(dimensions)}")
        outputs.append(f"{alias}.{quote(r.field)} AS {quote(r.field)}")
    joins = " ".join(d.join(alias) for d, alias in dimensions.items())
    return f"(SELECT {', '.join(outputs)} FROM {quote(table)} AS _pf_base {joins})"


def _with_group(sql, active, schema, config):
    """Re-analyse the field projection. An old report cannot select the new grouping keys."""
    from collections import Counter

    from postsqlfix.repair.scoped_group import choices, projected_group
    from postsqlfix.validation.mysql_blocks import block_issues

    rules = config.structural_rules
    if not all(
        rules.get(k) for k in ("only_full_group_by", "close_group_inputs", "close_scoped_group")
    ):
        return
    grouping = [e for e in active if e.error_type == "MYSQL_GROUP_INPUT"]
    bindings = [e for e in active if e.error_type != "MYSQL_GROUP_INPUT"]
    if not bindings or any(not e.context.get("diagnostic_only") for e in grouping):
        return

    def reports(text):
        return [
            e
            for e in block_issues(parse_mysql_query(text), rules, schema, text)
            if not e.context.get("unused_cte")
        ]

    def signature(items):
        return Counter(
            (
                e.error_type,
                e.component,
                e.target,
                e.context["scope_path"],
                e.context.get("group_site"),
            )
            for e in items
        )

    try:
        (owner,) = {e.context["scope_path"] for e in grouping}
        if signature(grouping) != signature(reports(sql)):
            return
        plan = proposal(sql, bindings, schema, config)
        if not plan:
            return
        fresh = reports(plan.sql)
        if not fresh:
            recovered = projected_group(sql, plan, owner, schema, config)
            if recovered:
                return replace(plan, sql=recovered.sql, mixed=True, group=recovered)
            return replace(plan, mixed=True)
        if any(
            e.error_type != "MYSQL_GROUP_INPUT" or e.context["scope_path"] != owner for e in fresh
        ):
            return
        (chosen,) = choices(plan.sql, fresh, schema, config)
        if chosen.path == owner:
            return replace(plan, sql=chosen.sql, mixed=True, group=chosen)
    except (
        SqlglotError,
        KeyError,
        TypeError,
        AttributeError,
        IndexError,
        ValueError,
        RecursionError,
    ):
        return


def proposal(sql, errors, schema, config):
    receipts = getattr(schema, "source_extensions", ())
    if not receipts or not getattr(config, "structural_rules", {}).get("source_extensions"):
        return
    active = [e for e in errors if e.error_type not in NON_ACTIONABLE_TYPES]
    if any(e.error_type == "MYSQL_GROUP_INPUT" for e in active):
        return _with_group(sql, active, schema, config)
    if not active or any(
        e.error_type not in ("COLUMN_NOT_FOUND", "COLUMN_NOT_FOUND_NEEDS_JOIN")
        or "recursive_slot" in e.context
        or e.context.get("diagnostic_only")
        for e in active
    ):
        return
    available = defaultdict(list)
    for r in receipts:
        fk = isinstance(r.dimension, ForeignDimension)
        if fk != bool(schema.foreign_keys) or (fk and not r.dimension.supported(schema)):
            continue
        if r.valid():
            available[r.dimension.source, r.field.casefold()].append(r)
    try:
        if any(
            len(available[e.context["binding_key"][2][1], e.context["binding_key"][3]]) != 1
            for e in active
        ):
            return
        tree = parse_mysql_query(sql)
        if (
            tree.find(exp.Lock, exp.TableSample, exp.Parameter, exp.Placeholder)
            or "@" in sql
            or any(c.args.get("recursive") for c in tree.find_all(exp.With))
            or any(n.comments for n in tree.walk())
        ):
            return
        found = _slots(tree, active, schema, available)
        if not found:
            return
        targets, scopes, blocks, in_on = found
        slots, edits = [], []
        for (i, alias), by_name in sorted(targets.items()):
            t = blocks[scopes[i]][alias]
            fields = [by_name[k] for k in sorted(by_name)]
            slots.extend((i, t.alias_or_name, r) for r in fields)
            wrapper = _wrapper(schema.table_key(t.name), fields)
            start, end = t.this.meta["start"], t.this.meta["end"] + 1
            # Preserve the original alias token and every consumer, including
            # direct column projections exported by CTEs and UNION arms.
            label = t.args.get("alias")
            replacement = parse_mysql_query("SELECT 1 FROM " + wrapper + " AS _pf_view")
            sub = replacement.find(exp.Subquery)
            if label:
                sub.set("alias", label.copy())
            else:
                wrapper += " AS " + quote(t.name)
                sub.set("alias", exp.TableAlias(this=t.this.copy()))
            edits.append((start, end, wrapper))
            t.replace(sub)
        candidate = sql
        bound = len(sql)
        for lo, hi, text in sorted(edits, reverse=True):
            if not 0 <= lo < hi <= bound:
                return
            candidate = candidate[:lo] + text + candidate[hi:]
            bound = lo
        if slots and _binding_match(tree, parse_mysql_query(candidate), {}):
            missing = tuple(sorted({e.context["reference"].casefold() for e in active}))
            alternate = any(e.error_type == "COLUMN_NOT_FOUND_NEEDS_JOIN" for e in active)
            return Extension(candidate, tuple(slots), missing, in_on, alternate)
    except (
        SqlglotError,
        KeyError,
        TypeError,
        AttributeError,
        IndexError,
        ValueError,
        StopIteration,
        RecursionError,
    ):
        return
