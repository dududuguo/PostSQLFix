"""Evidence-backed, single-hop lookups for MySQL catalogs without declared FKs."""

from collections import defaultdict
from dataclasses import dataclass, replace

from sqlglot import Dialect, exp
from sqlglot.optimizer.scope import traverse_scope

from postsqlfix.core.mysql_reference import column_key, reference_parts
from postsqlfix.core.sql_parser import parse_mysql_query


def quote(name):
    return "`" + name.replace("`", "``") + "`"


@dataclass(frozen=True)
class LookupEdge:
    source: str
    key: str
    target: str
    target_key: str
    matched: int
    rows: int
    # Count only after checking that each reachable target matches at most once.
    nonnull_rows: int | None = None


@dataclass(frozen=True)
class CompositeEdge(LookupEdge):
    additional: tuple[tuple[str, str], ...] = ()


def profile_lookups(
    schema, cursor, *, key_suffixes, allow_table_prefix=False, allow_unreachable_duplicates=False
):
    """Run once per fixed snapshot, with a read-only connection. No data values retained."""
    if schema.foreign_keys:
        return ()
    if (
        not key_suffixes
        or not all(isinstance(s, str) and s.startswith("_") and len(s) > 1 for s in key_suffixes)
        or type(allow_table_prefix) is not bool
        or (type(allow_unreachable_duplicates) is not bool)
    ):
        raise ValueError("Invalid lookup settings")
    groups = defaultdict(list)
    for table in sorted(schema.tables):
        for column in sorted(schema.columns[table]):
            if not any(
                column.casefold().endswith(s) and len(column) > len(s) for s in key_suffixes
            ):
                continue
            kind = schema.get_column_type(table, column)
            if kind:
                groups[column.casefold(), kind.lower()].append((table, column))
    edges = []
    sizes = {}
    for (name, kind), group in groups.items():
        for target, right in group:
            # Some catalog keys include a table namespace that the referring
            # column omits. Only drop a prefix on the target's own named key.
            sources = list(group)
            if allow_table_prefix and name.rsplit("_", 1)[0] == target.casefold():
                parts = name.split("_")
                for i in range(1, len(parts) - 1):
                    sources.extend(groups.get(("_".join(parts[i:]), kind), ()))
            if len(sources) < 2:
                continue
            pk = schema.primary_keys.get(target)
            if pk and set(pk) != {right}:
                continue
            rk = quote(right)
            cursor.execute(
                f"SELECT COUNT(*), COUNT({rk}), COUNT(DISTINCT {rk}) FROM {quote(target)}"
            )
            total, nonnull, distinct = cursor.fetchone()
            sizes[target] = total
            if not nonnull or (nonnull != distinct and not allow_unreachable_duplicates):
                continue
            for source, left in sources:
                if source == target:
                    continue
                if source not in sizes:
                    cursor.execute(f"SELECT COUNT(*) FROM {quote(source)}")
                    sizes[source] = cursor.fetchone()[0]
                # Compare the actual joined cardinality to the input bag. For
                # nonunique targets group first to bound intermediate fan-out.
                if nonnull == distinct:
                    cursor.execute(
                        f"SELECT COUNT(*), COUNT(r.{rk}), COUNT(l.{quote(left)}) FROM {quote(source)} l "
                        f"LEFT JOIN {quote(target)} r ON l.{quote(left)} = r.{rk}"
                    )
                    rows, matched, nonnull_rows = cursor.fetchone()
                else:
                    cursor.execute(
                        f"SELECT COUNT(*), COUNT(r.k), MAX(r.n), COUNT(l.{quote(left)}) FROM {quote(source)} l "
                        f"LEFT JOIN (SELECT {rk} AS k, COUNT(*) AS n FROM {quote(target)} "
                        f"WHERE {rk} IS NOT NULL GROUP BY {rk}) r ON l.{quote(left)} = r.k"
                    )
                    rows, matched, maximum, nonnull_rows = cursor.fetchone()
                    if maximum != 1:
                        continue
                if matched and rows == sizes[source]:
                    edges.append(
                        LookupEdge(source, left, target, right, matched, rows, nonnull_rows)
                    )
    return tuple(edges)


@dataclass(frozen=True)
class LookupPlan:
    block: int
    reference: str
    alias: str
    column: str
    edge: LookupEdge
    qualify: tuple = ()
    extra: tuple = ()

    def preserves_names(self):
        # Lookup adds a source. It cannot silently rename the requested
        # attribute, including at a secondary site in a grouped plan.
        return all(
            reference_parts(ref)[-1].casefold() == col.casefold()
            for ref, col in ((self.reference, self.column), *self.extra)
        )

    @property
    def join_sql(self):
        e = self.edge
        pairs = ((e.key, e.target_key),) + (e.additional if isinstance(e, CompositeEdge) else ())
        predicate = " AND ".join(
            f"{quote(self.alias)}.{quote(left)} = {quote(e.target)}.{quote(right)}"
            for left, right in pairs
        )
        return f"LEFT JOIN {quote(e.target)} ON {predicate}"

    def describe(self):
        e = self.edge
        keep = ", ".join(f"{a}.{c}" for c, a in self.qualify)
        return (
            f"Block {self.block + 1}: {self.join_sql}. Replace {self.reference} with "
            f"{quote(e.target)}.{quote(self.column)}. At most one match per source row, "
            f"{e.matched}/{e.rows} source rows matched in this snapshot."
            + (f" Keep existing bindings by qualifying {keep}." if keep else "")
            + _also(self.extra, e.target)
        )

    def materialize(self, tree):
        """Build a complete allowed AST on a copy, without modifying a cached tree."""
        result = tree.copy()
        scope = list(traverse_scope(result))[self.block]
        qualify = dict(self.qualify)
        replacements = dict(self.extra, **{self.reference: self.column})
        changed = set()
        for col in scope.find_all(exp.Column):
            if col.find_ancestor(exp.Select) is not scope.expression:
                continue
            ref = column_key(col)
            if ref in replacements:
                col.set("table", exp.to_identifier(self.edge.target, quoted=True))
                col.set("this", exp.to_identifier(replacements[ref], quoted=True))
                changed.add(ref)
            elif not col.table and col.name in qualify:
                col.set("table", exp.to_identifier(qualify[col.name], quoted=True))
        if changed != replacements.keys():
            raise ValueError("Lookup target not found in its query block")
        scope.expression.join(self.join_sql, dialect="mysql", copy=False)
        return result


@dataclass(frozen=True)
class RebindPlan:
    block: int
    reference: str
    alias: str
    table: str
    column: str
    extra: tuple = ()

    def describe(self):
        return (
            f"Block {self.block + 1}: use existing source {self.table} as {self.alias}. "
            f"Replace {self.reference} with {quote(self.alias)}.{quote(self.column)}. No new JOIN."
            + _also(self.extra, self.alias)
        )

    def materialize(self, tree):
        result = tree.copy()
        scope = list(traverse_scope(result))[self.block]
        for ref, name in ((self.reference, self.column), *self.extra):
            for col in _references(scope, ref):
                col.set("table", exp.to_identifier(self.alias, quoted=True))
                col.set("this", exp.to_identifier(name, quoted=True))
        return result


def _also(extra, alias):
    return "".join(f" Also replace {ref} with {quote(alias)}.{quote(name)}." for ref, name in extra)


@dataclass(frozen=True)
class JoinKeyPlan:
    """A missing key anchored by the valid opposite side of every affected JOIN."""

    block: int
    reference: str
    column: str
    anchor: str
    edge: LookupEdge
    repeated: bool = False

    def describe(self):
        location = "in this block" if self.repeated else "in ON"
        return (
            f"Block {self.block + 1}: {location} replace only the column of {self.reference} "
            f"with {quote(self.column)}. Keep both aliases and the opposite key {self.anchor}. "
            f"Snapshot overlap: {self.edge.matched}/{self.edge.rows} source rows."
        )

    def materialize(self, tree):
        result = tree.copy()
        for col in _references(list(traverse_scope(result))[self.block], self.reference):
            col.set("this", exp.to_identifier(self.column, quoted=True))
        return result


def _references(scope, ref):
    return [
        c
        for c in scope.find_all(exp.Column)
        if c.find_ancestor(exp.Select) is scope.expression and column_key(c) == ref
    ]


def _join_key_plans(scope, index, ref, col, local, schema):
    from postsqlfix.validation.bindings import join_chain

    eq = col.parent
    if not isinstance(eq, exp.EQ):
        return ()
    other = eq.right if eq.left is col else eq.left
    if not isinstance(other, exp.Column) or len(other.parts) != 2 or len(col.parts) != 2:
        return ()
    node = eq
    while isinstance(node.parent, (exp.And, exp.Paren)):
        node = node.parent
    join = node.parent
    if (
        not isinstance(join, exp.Join)
        or join.args.get("on") is not node
        or join.parent is not scope.expression
        or not isinstance(join.this, exp.Table)
    ):
        return ()

    # Both operands must be local base tables visible at this JOIN, one newly joined.
    def key(alias):
        return alias.lower() if schema.lower_case_table_names else alias

    left, right = key(col.table), key(other.table)
    if left not in local or right not in local or local[left] == local[right]:
        return ()
    joined = key(join.this.alias_or_name)
    if joined not in (left, right):
        return ()
    peer = right if joined == left else left
    visible = join_chain(scope.expression, schema.lower_case_table_names, join)
    if peer not in visible or any(
        c.casefold() == col.name.casefold() for c in schema.columns.get(local[left], ())
    ):
        return ()
    options = {}
    for e in schema.lookup_edges:
        if not 0 < e.matched <= e.rows:
            continue
        if (local[left], local[right]) == (e.source, e.target):
            replacement, anchor = e.key, e.target_key
        elif (local[left], local[right]) == (e.target, e.source):
            replacement, anchor = e.target_key, e.key
        else:
            continue
        if anchor.casefold() == other.name.casefold():
            options.setdefault(
                replacement, JoinKeyPlan(index, ref, replacement, other.sql(dialect="mysql"), e)
            )
    return tuple(options.values())


def role_ok(qualifier, alias, roles):
    return alias in roles and (not qualifier or alias == qualifier or len(roles) == 1)


SITE_WIDTH = 5


def plans_for(scope, index, sources, schema, error, *, closing=False, limit=SITE_WIDTH):
    """Do not insert a table into a sibling block or change a SELECT * export."""
    from postsqlfix.validation.bindings import join_chain, protected_output

    missing_role = closing and error.error_type == "TABLE_NOT_IN_FROM"
    if not missing_role and error.error_type not in {
        "COLUMN_NOT_FOUND",
        "COLUMN_NOT_FOUND_NEEDS_JOIN",
    }:
        return ()
    query = scope.expression
    if not isinstance(query, exp.Select):
        return ()
    ref = error.context["reference"]
    parts = reference_parts(ref)
    if len(parts) > 2:
        return ()
    name = parts[-1].casefold()
    local = {a: schema.table_key(t.name) for a, t in sources.items() if isinstance(t, exp.Table)}
    # An existing JOIN predicate needs an independent relationship check.
    # Rebinding to its other operand can create ON x.id = x.id.
    refs = _references(scope, ref)
    if not refs:
        return ()
    qualifier = refs[0].table
    if schema.lower_case_table_names:
        qualifier = qualifier.lower()
    if missing_role:
        # A genuinely absent qualifier is not a correlated read. Only
        # a profiled lookup of the exact column may supply it at close.
        identity = error.context.get("binding_key", ())
        if (
            not qualifier
            or qualifier in sources
            or schema.table_key(qualifier) in schema.columns
            or len(identity) != 4
            or identity[1] != "unresolved"
            or error.context.get("qualifier_owners")
            or len(local) != len(sources)
        ):
            return ()
    elif qualifier and qualifier not in local:
        return ()  # A correlated reference belongs to the outer role.
    labels = {expr.alias.casefold() for expr in query.expressions if expr.alias}
    if not qualifier and name in labels and any(protected_output(scope, c) for c in refs):
        return ()  # The spelling also names a valid output in this block.
    anchors = [c for c in refs if isinstance(c.find_ancestor(exp.Join, exp.Select), exp.Join)]
    if anchors:
        if missing_role:
            return ()  # Appending a JOIN cannot repair an earlier ON.
        candidates = [_join_key_plans(scope, index, ref, col, local, schema) for col in anchors]
        if len(refs) == 1:
            return candidates[0]
        # A repeated key may also be projected or grouped. Require the same
        # table-qualified suffix at every ON site, never propagate a guess.
        if any(len(options) != 1 for options in candidates):
            return ()
        first = candidates[0][0]
        if not first.column.casefold().endswith("_" + name) or any(
            options[0].column != first.column for options in candidates
        ):
            return ()
        return (replace(first, repeated=True),)
    if any(c.is_star for c in query.expressions):
        return ()
    exact = [
        RebindPlan(index, ref, a, t, c)
        for a, t in sorted(local.items())
        for c in sorted(schema.columns.get(t, ()))
        if c.casefold() == name
    ]
    if exact:
        return () if missing_role else tuple(exact[:limit])
    reserved = {a.casefold() for a in (*sources, *scope.cte_sources)}
    if closing:
        # A nested SELECT may independently introduce the target table.
        # Never capture an unbound or correlated qualifier in a descendant.
        for child in scope.traverse():
            names = {
                a.lower() if schema.lower_case_table_names else a for a in child.selected_sources
            }
            for c in child.find_all(exp.Column):
                if not c.table or c.find_ancestor(exp.Select) is not child.expression:
                    continue
                alias = c.table.lower() if schema.lower_case_table_names else c.table
                if child is scope or alias not in names:
                    reserved.add(c.table.casefold())
    else:
        reserved.update(c.table.casefold() for c in query.find_all(exp.Column) if c.table)
    known = {a: {c.casefold() for c in schema.columns.get(t, ())} for a, t in local.items()}
    candidates = []
    # The same unqualified spelling can name an outer column in a correlated
    # subquery. A lookup must not silently capture that use.
    nested_names = set()
    for child in scope.traverse():
        if child is scope or not child.can_be_correlated:
            continue
        for col in child.find_all(exp.Column):
            if col.table:
                continue
            nested_name = col.name.casefold()
            if any(
                isinstance(source, exp.Table)
                and any(
                    c.casefold() == nested_name
                    for c in schema.columns.get(schema.table_key(source.name), ())
                )
                for _, source in child.selected_sources.values()
            ):
                continue
            nested_names.add(nested_name)
    visible = join_chain(query, schema.lower_case_table_names)
    for edge in schema.lookup_edges:
        if not 0 < edge.matched <= edge.rows:
            continue
        if (
            edge.source not in local.values()
            or edge.target.casefold() in reserved
            or edge.target in local.values()
        ):
            continue
        if closing and (
            edge.key not in schema.columns.get(edge.source, ())
            or edge.target_key not in schema.columns.get(edge.target, ())
            or (
                edge.nonnull_rows is not None and not edge.matched <= edge.nonnull_rows <= edge.rows
            )
        ):
            continue
        columns = {c.casefold(): c for c in schema.columns[edge.target]}
        if name not in columns or not nested_names.isdisjoint(columns):
            continue
        # Introducing a lookup must not capture an existing unqualified reference.
        qualify = set()
        for col in scope.find_all(exp.Column):
            key = col.name.casefold()
            if col.table or key not in columns or column_key(col) == ref:
                continue
            owners = [a for a, names in known.items() if key in names]
            if (
                len(owners) != 1
                or len(local) != len(sources)
                or key in labels
                or col.find_ancestor(exp.Select) is not query
            ):
                break
            qualify.add((col.name, owners[0]))
        else:
            roles = [alias for alias, table in local.items() if table == edge.source]
            for alias in roles:
                # The qualifier of the missing column need not be the source
                # of a lookup key. Never guess between repeated source roles.
                if alias in visible and role_ok(qualifier, alias, roles):
                    candidates.append(
                        LookupPlan(index, ref, alias, columns[name], edge, tuple(sorted(qualify)))
                    )
    return tuple(
        sorted(
            candidates,
            key=lambda p: (-p.edge.matched / p.edge.rows, p.edge.target, p.edge.key, p.alias),
        )[:limit]
    )


MENU_WIDTH = 26


def visible_index(choices, letter):
    """Reserve.pick uses the current ballot, even when more plans are registered."""
    if type(letter) is int and 1 <= letter <= len(choices):
        return letter - 1
    return None


def spelling_choice(target, fields, reserved, writable):
    """Independent.choose. Uniqueness is on the full catalog, before ranking."""
    if not writable or target in reserved or len(fields) != 1:
        return None
    return fields[0] if fields[0].casefold() != target[-1] else None


def independent_spellings(errors, blocks, schema):
    """Keep a local spelling repair available beside unrelated lookup plans.

    A repeated field is one obligation. Every occurrence must be local to
    its original role. Never change an ON endpoint or a derived output.
    """
    from postsqlfix.validation.bindings import binding_key, block_path

    def writable(error):
        return error.error_type == "COLUMN_NOT_FOUND" and "recursive_slot" not in error.context and not any(
            error.context.get(k) for k in (
                "lookup_plans", "qualifier_owners", "diagnostic_only", "keep_role",
                "heuristic_join", "fk_paths", "fk_extra",
            )
        )

    if not any(e.context.get("lookup_plans") and not e.context.get("diagnostic_only") for e in errors):
        return
    reserved = {e.context.get("binding_key") for e in errors if not writable(e)}
    scopes = list(blocks)
    norm = str.lower if schema.lower_case_table_names else str
    for e in errors:
        ctx = e.context
        target = ctx.get("binding_key")
        index = ctx.get("scope_index")
        if not target or target in reserved or type(index) is not int or not 0 <= index < len(scopes):
            continue
        scope = scopes[index]
        ref = ctx.get("reference")
        if not ref or not isinstance(scope.expression, exp.Select):
            continue
        parts = reference_parts(ref)
        if len(parts) != 2 or target[:2] != (block_path(scope),) * 2:
            continue
        alias, old = parts
        source = blocks[scope].get(norm(alias))
        if not isinstance(source, exp.Table) or source.db or source.catalog or source.alias_column_names:
            continue
        table = schema.table_key(source.name)
        # Separator changes only. Do not turn a fuzzy or ranked suggestion
        # into a new spelling grant.
        key = old.lower().replace("_", "")
        if not old.isascii() or not key.isalnum():
            continue
        fields = [
            c for c in schema.columns.get(table, ())
            if c.isascii() and c.lower().replace("_", "") == key
        ]
        col = spelling_choice(target, fields, reserved, writable(e))
        if not col or (*target[:-1], col.casefold()) in reserved:
            continue
        refs = [
            c for c in scope.find_all(exp.Column)
            if c.find_ancestor(exp.Select) is scope.expression
            and norm(c.table) == norm(alias) and c.name.casefold() == old.casefold()
        ]
        if not refs or any(
            len(c.parts) != 2 or c.is_star or column_key(c) != ref
            or binding_key(scope, c, blocks, schema) != target
            or c.find_ancestor(exp.Join, exp.Select) is not scope.expression
            for c in refs
        ):
            continue
        if scope.parent and any(
            not item.alias and any(c is r for c in item.find_all(exp.Column) for r in refs)
            for item in scope.expression.expressions
        ):
            continue
        yield e, RebindPlan(index, ref, alias, table, col)


def at_reported_site(ctx, plan):
    """Decode a scope address before Python can alias -1 or False to a block."""
    i = ctx.get("scope_index")
    return (
        not ctx.get("diagnostic_only")
        and type(i) is int
        and i >= 0
        and type(plan) in (JoinKeyPlan, LookupPlan, RebindPlan)
        and type(plan.block) is int
        and plan.block == i
        # Only lookup_contracts may compose already checked sites.
        and not getattr(plan, "extra", ())
        and isinstance(plan.reference, str)
        and bool(plan.reference)
        and plan.reference == ctx.get("reference")
    )


def lookup_contracts(errors):
    """All complete plans from the committed diagnostics, before UI limits."""
    options = list(
        dict.fromkeys(
            plan for e in errors
            for plan in e.context.get("lookup_plans", ())
            if at_reported_site(e.context, plan)
        )
    )
    options = [p for p in options if not isinstance(p, LookupPlan) or p.preserves_names()]
    # Group only unambiguous qualified references to the same source. An ON
    # endpoint has a different contract and must always be checked separately.
    choices = defaultdict(list)
    for p in options:
        choices[p.block, p.reference].append(p)
    groups = defaultdict(list)
    for (block, ref), plans in choices.items():
        parts = reference_parts(ref)
        if len(plans) != 1 or len(parts) != 2 or isinstance(plans[0], JoinKeyPlan):
            continue
        p = plans[0]
        target = (p.edge, p.qualify) if isinstance(p, LookupPlan) else p.table
        groups[block, parts[0], p.alias, target].append(p)
    batches = [
        replace(first, extra=tuple((p.reference, p.column) for p in rest))
        for first, *rest in groups.values()
        if rest
    ]
    if not options:
        return []
    # Retain the old per-site priority, including the relative order of
    # unrelated sites. A display limit must not truncate the registry.
    tail = {p for group in choices.values() for p in group[SITE_WIDTH:]
            if not isinstance(p, JoinKeyPlan)}
    ranked = sorted(options, key=lambda plan: isinstance(plan, LookupPlan))
    plans = batches + [p for p in ranked if p not in tail]
    # A spelling and a lookup have separate frames. Do not batch them.
    plans.extend(dict.fromkeys(
        e.context["independent_spelling"] for e in errors
        if at_reported_site(e.context, e.context.get("independent_spelling"))
    ))
    plans.extend(p for p in ranked if p in tail)
    return plans


def lookup_plans(errors, *, limit=MENU_WIDTH, guard=None):
    """Return the first ballot, or the entire queue for a retrying caller."""
    queue = lookup_contracts(errors)
    if guard is not None:
        queue = [plan for plan in queue if guard(plan)]
    return queue if limit is None else queue[:limit]


def _key_contrast(plans):
    """Distinguish two physical key roles without changing either plan or its rank."""
    if len(plans) != 2 or not all(
        isinstance(p, LookupPlan) and type(p.edge) is LookupEdge for p in plans
    ):
        return ""
    a, b = plans
    if (
        replace(a, edge=b.edge) != b
        or a.edge.source != b.edge.source
        or a.edge.target != b.edge.target
    ):
        return ""
    if a.edge.key.lower() == b.edge.key.lower():
        return ""
    for i, p in enumerate(plans):
        e = p.edge
        if e.key.lower() == e.target_key.lower() == e.target.lower() + "_key":
            letter, other = ("A", "B") if i == 0 else ("B", "A")
            return (
                f"Both choices read the same field. {letter} uses the key named for "
                f"{quote(e.target)} ({quote(e.key)}). {other} links via "
                f"{quote(plans[1 - i].edge.key)}. Match the requested entity. "
                "Equal match counts do not imply the same row pairs. "
                "Choose NONE if neither relationship is supported."
            )
    return ""


def lookup_prompt(plans, sql, question, *, choice_only=True):
    options = "\n".join(f"{chr(65 + i)}. {p.describe()}" for i, p in enumerate(plans))
    missing = ", ".join(
        sorted(
            {p.reference for p in plans}
            | {ref for p in plans for ref, _ in getattr(p, "extra", ())}
        )
    )
    output = (
        "Answer with one letter from the listed options, or NONE when no candidate is relevant. "
        "Choose the source using the question. Answer:"
        if choice_only
        else "Return the complete SQL for one option or give up."
    )
    # Options already carry block, key and overlap evidence. Repeating the
    # engine's first failure can distract from valid options for other errors.
    instructions = []
    if choice_only and (contrast := _key_contrast(plans)):
        instructions.append(contrast)
    if any(isinstance(p, JoinKeyPlan) for p in plans):
        instructions.append(
            "ON: keep the opposite key fixed. Match the two table roles, not just key spelling."
        )
    if any(isinstance(p, RebindPlan) for p in plans):
        instructions.append(
            "Existing source: choose the alias that owns the requested value in this block."
        )
    if any(isinstance(p, LookupPlan) for p in plans):
        instructions.append(
            "A LEFT JOIN can supply a missing value. Unmatched rows get NULL and a filter "
            "on that value may remove them. Overlap alone does not establish intent."
        )
    if any(isinstance(getattr(p, "edge", None), CompositeEdge) for p in plans):
        instructions.append(
            "Both keys must match together. Check the matched row count before choosing. "
            "For totals and averages, unmatched inputs can be omitted. "
            "Choose NONE if the source, grain or coverage does not fit the question."
        )
    return (
        f"Task: Repair one MySQL unknown-column error (1054). The SQL failed.\nQuestion: {question}\n"
        f"Failing SQL:\n{sql}\nThe following column references are INVALID in their query blocks: "
        f"{missing}. Choose one listed edit. Prefer a grouped edit if all listed bindings fit. "
        "This step may leave other errors unresolved. "
        f"{' '.join(instructions)} "
        "Keep every other expression and clause unchanged.\n"
        f"{options}\n{output}"
    )


def _join_position(sql, source):
    """End of this FROM/JOIN list, excluding comments and nested query clauses."""
    end = source.this.meta["end"] + 1
    depth = 0
    tokens = Dialect.get_or_raise("mysql").tokenize(sql)
    for i, token in enumerate(tokens):
        if token.start < end:
            continue
        kind = token.token_type.name
        if (
            not depth
            and kind == "FOR"
            and i + 1 < len(tokens)
            and tokens[i + 1].token_type.name in {"JOIN", "ORDER_BY", "GROUP_BY"}
        ):
            continue  # USE/FORCE/IGNORE INDEX FOR <clause> (...)
        if (
            not depth
            and kind in {"GROUP_BY", "ORDER_BY"}
            and i
            and tokens[i - 1].token_type.name == "FOR"
        ):
            continue
        if not depth and kind in {
            "WHERE",
            "GROUP_BY",
            "HAVING",
            "WINDOW",
            "ORDER_BY",
            "LIMIT",
            "OFFSET",
            "UNION",
            "INTERSECT",
            "EXCEPT",
            "FOR",
            "LOCK",
            "R_PAREN",
            "SEMICOLON",
        }:
            break
        depth += (kind == "L_PAREN") - (kind == "R_PAREN")
        end = token.end + 1
    return end


def render_plan(sql, plan):
    """Edit only source spans. SQLGlot serialization can change unrelated function names."""
    scope = list(traverse_scope(parse_mysql_query(sql)))[plan.block]
    if isinstance(plan, JoinKeyPlan):
        for col in sorted(
            _references(scope, plan.reference), key=lambda c: c.this.meta["start"], reverse=True
        ):
            loc = col.this.meta
            sql = sql[: loc["start"]] + quote(plan.column) + sql[loc["end"] + 1 :]
        return sql
    edits = []
    if isinstance(plan, LookupPlan):
        source = next(
            t for t in scope.tables if t.alias_or_name.casefold() == plan.alias.casefold()
        )
        pos = _join_position(sql, source)
        edits.append((pos, pos, " " + plan.join_sql))
        alias = plan.edge.target
        keep = dict(plan.qualify)
    else:
        alias, keep = plan.alias, {}
    replacements = {plan.reference: plan.column, **dict(plan.extra)}
    for col in scope.find_all(exp.Column):
        if col.find_ancestor(exp.Select) is not scope.expression:
            continue
        ref = column_key(col)
        if ref in replacements:
            loc = col.this.meta["start"]
            if col.table:
                qualifier = col.args["table"].meta
                edits.append((qualifier["start"], qualifier["end"] + 1, quote(alias)))
            else:
                edits.append((loc, loc, quote(alias) + "."))
            edits.append((loc, col.this.meta["end"] + 1, quote(replacements[ref])))
        elif not col.table and col.name in keep:
            loc = col.this.meta["start"]
            edits.append((loc, loc, quote(keep[col.name]) + "."))
    for start, end, value in sorted(edits, reverse=True):
        sql = sql[:start] + value + sql[end:]
    return sql
