"""Check proposed SQL changes before execution. Cached trees are read-only."""

from collections import Counter
from functools import lru_cache

from sqlglot import Dialect, exp, parse
from sqlglot.errors import SqlglotError
from sqlglot.optimizer.scope import traverse_scope

from postsqlfix.analysis.mysql_lookup import lookup_contracts
from postsqlfix.core.mysql_reference import column_key
from postsqlfix.core.sql_parser import SQLParser, fold_postgres_names, parse_mysql_query
from postsqlfix.repair.dialects import adapter_for
from postsqlfix.repair.structural_frame import at_path as _at_path
from postsqlfix.repair.structural_frame import cells, compare_edits, first_denied
from postsqlfix.validation.mysql_rules import apply_mysql_edits


@lru_cache(maxsize=128)
def _query(sql, dialect):
    if dialect == "mysql":
        return parse_mysql_query(sql)
    statements = [
        item
        for item in parse(sql, read=dialect)
        if item is not None and not isinstance(item, exp.Semicolon)
    ]
    if len(statements) != 1 or not isinstance(statements[0], exp.Query):
        raise ValueError("Expected a single query")
    tree = statements[0]
    if tree.find(exp.Into, exp.DML, exp.DDL):
        raise ValueError("Expected a read-only query")
    if dialect == "postgres":
        from postsqlfix.repair.postgres_operators import preserves_call_names

        if not preserves_call_names(sql, tree):
            raise ValueError("The parsed query lost a quoted function name")
        return fold_postgres_names(tree)
    return tree


def _group_pairs(before, after, grants, targets):
    """Keep original keys in order. Insert only fresh, diagnosed columns."""
    if not isinstance(before, exp.Group) or not isinstance(after, exp.Group):
        return None
    if any(v for g in (before, after) for k, v in g.args.items() if k != "expressions"):
        # WITH ROLLUP and grouping sets change the meaning of inserted keys.
        return [(before, after)]
    kept, fresh = [], set()
    xs = before.expressions
    for key in after.expressions:
        if len(kept) < len(xs) and _binding_match(xs[len(kept)], key, targets):
            kept.append((xs[len(kept)], key))
            continue
        if not isinstance(key, exp.Column) or key.db or key.catalog or key.is_star:
            return None
        ident = (key.table, key.name.casefold())
        if ident not in grants or ident in fresh or key in xs:
            return None
        fresh.add(ident)
    return kept if len(kept) == len(xs) else None


class _BindingTargets(dict):
    """Retain every distinct grant. The four fields in the mapping are
    a conservative hint for existing proposal builders, never the verdict.
    """

    def __init__(self):
        super().__init__()
        self.grants = {}

    def add(self, site, grant):
        rules = self.grants.setdefault(site, [])
        if grant in rules:
            return
        rules.append(grant)
        if len(rules) == 1:
            self[site] = grant
        else:
            # A composite site cannot implicitly grant a role redirect.
            self[site] = (
                "intersection",
                min((g[1] for g in rules), key=repr),
                (),
                any(g[3] for g in rules),
            )


def _permitted(old, new, dest, grant):
    mode, _, owners, fold = grant
    norm = str.lower if fold else str
    if mode == "correlated":
        return not new.is_star and (
            norm(old.table) == norm(new.table)
            or (norm(new.table) in owners and old.name.casefold() == new.name.casefold())
        )
    if owners and dest != tuple(p.name for p in old.parts):
        if (
            norm(new.table) not in owners
            or old.name.casefold() != new.name.casefold()
            or new.is_star
        ):
            return False
    if mode == "qualify":
        return old.name == new.name and old.is_star == new.is_star
    return mode == "rebind" and not new.is_star


def _binding_match(before, after, targets, writable=None):
    """A diagnosed column may be rebound. All other expression nodes must match."""
    pending = [(before, after)]
    edits = {}
    while pending:
        old, new = pending.pop()
        if type(old) is not type(new):
            return False
        if isinstance(old, list):
            if len(old) != len(new):
                return False
            pending.extend(zip(old, new))
        elif isinstance(old, exp.Column) and id(old) in targets and not new.db and not new.catalog:
            grants = (
                targets.grants[id(old)]
                if isinstance(targets, _BindingTargets)
                else (targets[id(old)],)
            )
            dest = tuple(p.name for p in new.parts)
            for grant in grants:
                source = grant[1]
                if edits.setdefault(source, dest) != dest or not _permitted(old, new, dest, grant):
                    return False
        elif isinstance(old, exp.Identifier):
            if old.name != new.name:
                return False
        elif isinstance(old, exp.Expression):
            for k in old.args.keys() | new.args.keys():
                if writable and (id(old), k) in writable:
                    if k == "group":
                        pairs = _group_pairs(
                            old.args.get(k), new.args.get(k), writable[id(old), k], targets
                        )
                        if pairs is None:
                            return False
                        pending.extend(pairs)
                    elif not new.args.get(k) or new.args[k].find(exp.Query):
                        return False
                    continue
                pending.append((old.args.get(k), new.args.get(k)))
        elif old != new:
            return False
    return True


def _binding_targets(tree, errors):
    """Authorize original column nodes only in the block that reported them."""
    from postsqlfix.validation.bindings import protected_output

    scopes = list(traverse_scope(tree))
    targets = _BindingTargets()
    for error in errors:
        index = error.context.get("scope_index")
        if index is None or not error.target or not 0 <= index < len(scopes):
            continue
        scope = scopes[index]
        for col in [*scope.columns, *scope.stars]:
            if col.find_ancestor(exp.Select) is not scope.expression:
                continue
            ref = column_key(col)
            if ref == error.context.get("reference", error.target):
                if protected_output(scope, col):
                    continue
                mode = (
                    "qualify"
                    if error.error_type
                    in {"TABLE_NOT_IN_FROM", "COLUMN_AMBIGUOUS", "JOIN_SOURCE_NOT_VISIBLE"}
                    else "rebind"
                )
                key = error.context.get("binding_key", (index, ref))
                if error.context.get("keep_role") or (
                    mode == "rebind"
                    and col.table
                    and len(key) == 4
                    and isinstance(key[1], tuple)
                    and key[0] != key[1]
                ):
                    mode = "correlated"
                targets.add(
                    id(col),
                    (
                        mode,
                        key,
                        tuple(sorted(set(error.context.get("qualifier_owners") or ()))),
                        bool(error.context.get("fold_aliases", False)),
                    ),
                )
    return targets


def _alias_only(before, after, error):
    """Invert one renaming, only at uses that reach the declaration on both sides."""
    from postsqlfix.validation.bindings import visible_scopes

    candidate = after.copy()
    old, new = list(traverse_scope(before)), list(traverse_scope(candidate))
    index = error.context.get("scope_index")
    if index is None or len(old) != len(new) or not 0 <= index < len(old):
        return False
    left, right = old[index], new[index]
    if len(left.tables) != len(right.tables):
        return False
    norm = str.lower if error.context.get("fold_aliases") else str
    prior = norm(error.target)
    changed = [
        (s, t) for s, t in zip(left.tables, right.tables) if s.alias_or_name != t.alias_or_name
    ]
    if len(changed) != 1 or sum(norm(a) == prior for a, _ in left.references) != 2:
        return False
    src, dst = changed[0]
    if norm(src.alias_or_name) != prior or not dst.alias:
        return False
    fresh = norm(dst.alias)
    if fresh == prior or any(norm(a) == fresh for a, _ in left.references):
        return False

    def reaches(scope, name):
        for block in visible_scopes(scope):
            if block is left:
                return True
            if any(norm(a) == name for a, _ in block.references):
                break
        return False

    for a, b in zip(old, new):
        # selected_sources is undefined for the duplicate being repaired.
        lhs, rhs = list(a.find_all(exp.Column)), list(b.find_all(exp.Column))
        if len(lhs) != len(rhs):
            return False
        for x, y in zip(lhs, rhs):
            if norm(x.table) == fresh and reaches(a, fresh):
                return False
            if x.table == y.table:
                continue
            if (
                norm(x.table) != prior
                or norm(y.table) != fresh
                or not reaches(a, prior)
                or not reaches(a, fresh)
            ):
                return False
            y.set("table", x.args["table"].copy())
    # Restore only the alias identifier; a new column list is never permitted.
    old_alias = src.args.get("alias")
    if dst.alias_column_names != src.alias_column_names:
        return False
    dst.set("alias", old_alias.copy() if old_alias else None)
    return _binding_match(before, candidate, {})


def _slot_change(before, after, errors):
    """Reconstruct fixAt on a private AST. Ignore proposal text and source offsets."""
    from postsqlfix.validation.mysql_cte import linear_slots

    proposed = before.copy()
    folded = all(
        e.context.get("fold_aliases", False) for e in errors if "recursive_slot" in e.context
    )
    shape = linear_slots(proposed, folded)
    if not shape:
        return False
    identifier, exports, refs = shape
    other = linear_slots(after, folded)
    if not other or len(other[2]) != len(refs):
        return False
    changed = [i for i, (x, y) in enumerate(zip(refs, other[2])) if x.table != y.table]
    if len(changed) != 1:
        return False
    i = changed[0]
    if refs[i].name.casefold() not in exports or not any(
        e.context.get("recursive_slot") == i and e.context.get("qualifier_allowed") for e in errors
    ):
        return False
    norm = str.lower if folded else str
    if norm(other[2][i].table) != norm(identifier.name):
        return False
    refs[i].set("table", other[2][i].args["table"].copy())
    return _binding_match(proposed, after, {})


def _interface_change(before, after, errors):
    """A WITH name is local. Identify each producer by its entire AST path."""
    restored = after.copy()
    changed = False
    for err in errors:
        if err.error_type != "CTE_COLUMN_ALIAS_MISMATCH":
            continue
        path = err.context.get("scope_path", ())
        a, b = _at_path(before, path), _at_path(restored, path)
        if a is None or b is None:
            return False
        old, new = a.parent, b.parent
        if not isinstance(old, exp.CTE) or not isinstance(new, exp.CTE):
            return False
        left, right = old.alias_column_names, new.alias_column_names
        if left == right:
            continue
        from postsqlfix.repair.interface_order import dependency

        if dependency(a, path, errors):
            # Cutting the header can lower the count but block the only
            # width-preserving repair of the producer.
            return False
        if old.alias != err.context.get("cte") or old.alias != new.alias or not left or not right:
            return False
        count = err.context["output_width"]
        shared = min(len(left), len(right))
        if (
            len(left) == count
            or len(right) != count
            or left[:shared] != right[:shared]
            or len({x.casefold() for x in right}) != count
            or not all(right)
        ):
            return False
        new.set("alias", old.args["alias"].copy())
        changed = True
    return changed and _binding_match(before, restored, {})


def _set_padding(before, after, errors):
    """Certify one trailing NULL edit by restoring it and checking the entire query."""
    for error in errors:
        if error.error_type != "SET_ARITY_MISMATCH":
            continue
        path = error.context.get("scope_path", ())
        old = _at_path(before, path)
        if not isinstance(old, exp.SetOperation):
            continue
        widths = error.context["left_width"], error.context["right_width"]
        if widths[0] == widths[1]:
            continue
        owner = old.parent
        explicit = owner.alias_column_names if isinstance(owner, (exp.CTE, exp.Subquery)) else ()
        for side, source_width, goal in (("this", *widths), ("expression", *reversed(widths))):
            if explicit and len(explicit) != goal:
                continue
            restored = after.copy()
            op = _at_path(restored, path)
            if not isinstance(op, exp.SetOperation):
                continue
            a, b = old.args.get(side), op.args.get(side)
            if not isinstance(a, exp.Select) or not isinstance(b, exp.Select):
                continue
            xs, ys = a.expressions, b.expressions
            if len(ys) - len(xs) != goal - source_width:
                continue
            short, long = sorted((xs, ys), key=len)
            if not _binding_match(short, long[: len(short)], {}) or not all(
                isinstance(e, exp.Null) for e in long[len(short) :]
            ):
                continue
            b.set("expressions", [e.copy() for e in xs])
            if _binding_match(before, restored, {}):
                return True
    return False


def _recursive_shape(tree):
    """Keep recursive declarations and the UNION/UNION ALL boundary intact."""
    for clause in tree.find_all(exp.With):
        if clause.args.get("recursive"):
            for cte in clause.expressions:
                yield (
                    cte.alias,
                    tuple(cte.alias_column_names),
                    tuple(
                        (op.key, op.args.get("distinct"))
                        for op in cte.this.find_all(exp.SetOperation)
                    ),
                )


def _window_change(before, after):
    """Erase only new windows around directly nested aggregates, then check every slot."""
    kinds = (exp.Sum, exp.Avg, exp.Max, exp.Min, exp.Count)
    restored = after.copy()
    changed = False
    for outer in before.find_all(*kinds):
        if not isinstance(outer.this, kinds):
            continue
        owner = outer.find_ancestor(exp.Select, exp.Window, exp.AggFunc)
        if not isinstance(owner, exp.Select):
            continue
        group = owner.args.get("group")
        if group and (
            not group.expressions
            or any(v for k, v in group.args.items() if k != "expressions")
            or not all(isinstance(key, exp.Column) for key in group.expressions)
        ):
            continue
        path = []
        node = outer
        while node.parent is not None:
            if node.parent is owner and node.arg_key != "expressions":
                break
            path.append((node.arg_key, node.index))
            node = node.parent
        if node is not before:
            continue
        added = _at_path(restored, reversed(path))
        if not isinstance(added, exp.Window):
            continue
        partition = added.args.get("partition_by")
        if (
            added.args.get("over") != "OVER"
            or any(v for k, v in added.args.items() if k not in {"this", "over", "partition_by"})
            or (partition and (not group or not _binding_match(group.expressions, partition, {})))
            or not _binding_match(outer, added.this, {})
        ):
            return False
        added.replace(added.this.copy())
        changed = True
    return changed and _binding_match(before, restored, {})


def _mysql_changes(before, after, errors, *, terminal=False, schema=None, authorize=None):
    # Diagnostics must not widen the permissions of a simultaneous binding repair.
    types = {e.error_type for e in errors if not e.context.get("diagnostic_only")}
    if errors and not types:
        return ["diagnostics alone do not authorize a SQL rewrite"]
    plans = lookup_contracts(errors)
    if not plans and any(e.context.get("lookup_plans") for e in errors):
        return ["lookup cannot change the requested column name"]
    if plans:
        for plan in plans:
            try:
                image = plan.materialize(before)
            except (KeyError, IndexError, ValueError, StopIteration, RecursionError, SqlglotError):
                # A stale claim cannot authorize an edit or veto its siblings.
                continue
            if not _binding_match(image, after, {}):
                continue
            separate = [e for e in errors if e.context.get("independent_spelling") == plan]
            if separate:
                # Replay the independent grant against the committed roles,
                # then enforce the same frame as an ordinary local binding.
                from postsqlfix.analysis.mysql_lookup import independent_spellings
                from postsqlfix.repair.binding_contract import binding_violation
                from postsqlfix.validation.bindings import scope_sources

                if schema is None:
                    return ["missing catalog for independent binding"]
                blocks, bad = scope_sources(before, schema.lower_case_table_names)
                if bad or not any(p == plan for _, p in independent_spellings(errors, blocks, schema)):
                    return ["independent binding no longer matches the catalog"]
                if not _binding_match(before, after, _binding_targets(before, separate)):
                    return ["changed SQL outside the independent binding"]
                reason = binding_violation(before, after, separate, schema)
                return [reason] if reason else []
            return []
        return ["expected one proposed binding and exactly its listed JOIN edits"]
    if any(e.context.get("heuristic_join") for e in errors):
        return ["a shared key name alone does not authorize adding a JOIN"]
    if list(_recursive_shape(before)) != list(_recursive_shape(after)):
        return ["changed recursive CTE declarations or set semantics"]
    if "TABLE_NOT_FOUND" in types:
        from postsqlfix.repair.table_frame import rebind_tables

        expected = rebind_tables(before, after, errors)
        if expected is None or not _binding_match(expected, after, {}):
            return [
                "expected only a consistent replacement of missing table names and their qualifiers"
            ]
        return []
    if types == {"DUPLICATE_ALIAS"}:
        alias = next(e for e in errors if e.error_type == "DUPLICATE_ALIAS")
        return (
            [] if _alias_only(before, after, alias) else ["changed more than the duplicate alias"]
        )
    bindings = {
        "COLUMN_NOT_FOUND",
        "COLUMN_NOT_FOUND_NEEDS_JOIN",
        "COLUMN_AMBIGUOUS",
        "TABLE_NOT_IN_FROM",
        "JOIN_SOURCE_NOT_VISIBLE",
    }
    targets = (
        _binding_targets(
            before,
            [
                e
                for e in errors
                if e.error_type in bindings and not e.context.get("diagnostic_only")
            ],
        )
        if types & bindings
        else {}
    )
    supplemental = any(
        e.context.get("fk_extra") and not e.context.get("diagnostic_only") for e in errors
    )
    if supplemental and after.find(exp.Join) is not None:
        from postsqlfix.repair.fk_frame import fk_change
        from postsqlfix.validation.fk_recovery import expanded

        if fk_change(before, after, expanded(errors), _binding_match, terminal):
            return []
    if "COLUMN_NOT_FOUND_NEEDS_JOIN" in types:
        from postsqlfix.repair.fk_frame import fk_change

        if _binding_match(before, after, targets):
            from postsqlfix.repair.binding_contract import nested_join_violation

            reason = nested_join_violation(before, after, errors, schema)
            if reason:
                return [reason]
            return []
        if any(e.context.get("fk_paths") for e in errors) and fk_change(
            before, after, errors, _binding_match, terminal
        ):
            return []
        return [
            "expected one verified foreign-key path per edited block and only its diagnosed references"
        ]
    if types and types <= bindings:
        if not _binding_match(before, after, targets):
            return ["changed SQL outside the diagnosed column references"]
        if types <= {"COLUMN_NOT_FOUND", "TABLE_NOT_IN_FROM"}:
            from postsqlfix.repair.binding_contract import binding_violation

            reason = binding_violation(before, after, errors, schema, authorize)
            if reason:
                return [reason]
        else:
            from postsqlfix.repair.binding_contract import nested_join_violation

            reason = nested_join_violation(before, after, errors, schema)
            if reason:
                return [reason]
        return []

    clauses = {"GROUP_BY_INCONSISTENCY", "ORDER_BY_REFERENCE"}
    if types & clauses and types <= clauses | bindings:
        # Compare all other AST positions, including source roles and JOIN count.
        permitted = {}
        from postsqlfix.validation.bindings import block_path

        blocks = {block_path(s): s.expression for s in traverse_scope(before)}
        for error in errors:
            if error.context.get("diagnostic_only") or error.error_type not in clauses:
                continue
            path = tuple(error.context.get("scope_path", ()))
            node = blocks.get(path)
            if path and isinstance(path[0], str):
                node = before
                for name in path:
                    matches = [
                        c.this for c in node.ctes if c.alias_or_name.casefold() == name.casefold()
                    ]
                    if len(matches) != 1:
                        return ["ambiguous CTE scope"]
                    node = matches[0]
            if not isinstance(node, exp.Select):
                return ["unmatched clause scope"]
            if error.error_type == "GROUP_BY_INCONSISTENCY":
                key = (error.context.get("table", ""), error.context["column"].casefold())
                permitted.setdefault((id(node), "group"), set()).add(key)
            else:
                permitted[id(node), "order"] = None
        if not _binding_match(before, after, targets, permitted):
            return ["changed SQL outside the diagnosed clause"]
        # A concurrent clause grant must not weaken the binding contract.
        # Align retained GROUP BY slots by the same witness used above. The
        # original and candidate ASTs may be cached and must remain immutable.
        if targets and isinstance(before, exp.Select) and len(blocks) == 1:
            from postsqlfix.repair.binding_contract import binding_violation

            aligned = after.copy()
            if (id(before), "group") in permitted:
                old_group = before.args.get("group")
                new_group = after.args.get("group")
                pairs = _group_pairs(old_group, new_group, permitted[id(before), "group"], targets)
                if pairs is None:
                    return ["no matching GROUP BY edit"]
                if pairs and not isinstance(pairs[0][0], exp.Group):
                    aligned.args["group"].set("expressions", [y.copy() for _, y in pairs])
            if (id(before), "order") in permitted:
                order = before.args.get("order")
                aligned.set("order", order.copy() if order is not None else None)
            reason = binding_violation(before, aligned, errors, schema)
            if reason:
                return [reason]
        elif targets:
            from postsqlfix.repair.binding_contract import nested_join_violation

            reason = nested_join_violation(before, after, errors, schema)
            if reason:
                return [reason]
        return []

    if any(e.error_type == "MYSQL_WINDOW_DISTINCT" for e in errors):

        def distinct_inputs(tree):
            return Counter(
                (n.parent.key, n.sql(dialect="mysql"))
                for n in tree.find_all(exp.Distinct)
                if isinstance(n.parent, (exp.Count, exp.Sum, exp.Avg))
            )

        if distinct_inputs(before) - distinct_inputs(after):
            return ["removed or changed DISTINCT aggregate input"]

    old_blocks = list(before.find_all(exp.Select))
    new_blocks = list(after.find_all(exp.Select))
    if len(old_blocks) != len(new_blocks) or type(before) is not type(after):
        return ["unmatched query blocks"]
    violations = []
    for old, new in zip(old_blocks, new_blocks):
        if len(old.expressions) != len(new.expressions):
            violations.append("changed projection arity")
        for clause in ("where", "having", "distinct", "limit", "offset", "order", "group"):
            if clause == "group" and "GROUP_BY_INCONSISTENCY" in types:
                continue
            if clause == "order" and "ORDER_BY_REFERENCE" in types:
                continue
            if not _binding_match(old.args.get(clause), new.args.get(clause), targets):
                violations.append(f"changed protected {clause.upper()} clause")
        old_joins = old.args.get("joins") or []
        new_joins = new.args.get("joins") or []
        remaining = iter(new_joins)
        for join in old_joins:
            if not any(_binding_match(join, candidate, targets) for candidate in remaining):
                violations.append("changed or removed an existing JOIN")
                break
        if (
            types
            and types <= bindings | {"GROUP_BY_INCONSISTENCY", "ORDER_BY_REFERENCE"}
            and not _binding_match(old.expressions, new.expressions, targets)
        ):
            violations.append("changed protected projection")
    # Preserving the clause skeleton alone does not witness an operator.
    # A remaining, independent fault cannot enlarge another edit's scope.
    if not violations and types:
        if types & bindings and _binding_match(before, after, targets):
            return []
        if "NESTED_AGGREGATE_FUNCTION" in types and _window_change(before, after):
            return []
        return ["no checked operator for this MySQL edit"]
    return violations


def _syntax_edit(original, candidate, dialect):
    """Without an original AST, permit only a single punctuation correction."""
    tokenizer = Dialect.get_or_raise(dialect)

    def tokens(sql):
        result = [(t.token_type, sql[t.start : t.end + 1]) for t in tokenizer.tokenize(sql)]
        if result and result[-1][1] == ";":
            result.pop()
        return result

    try:
        left, right = tokens(original), tokens(candidate)
    except (SqlglotError, ValueError):
        return False
    if len(left) > len(right):
        left, right = right, left
    if len(right) != len(left) + 1:
        return False
    i = next((i for i, pair in enumerate(zip(left, right)) if pair[0] != pair[1]), len(left))
    return right[i][1] in ("(", ")", ",") and left[i:] == right[i + 1 :]


def _relations(source, new, schema, dialect, errors):
    from postsqlfix.repair.relation_frame import relation_changes

    def redirect(old, replacement):
        if dialect != "mysql":
            return False
        grant = _binding_targets(source, errors).get(id(old))
        return (
            grant is not None
            and grant[0] == "correlated"
            and _permitted(old, replacement, tuple(p.name for p in replacement.parts), grant)
        )

    return relation_changes(source, new, schema, dialect, redirect)


def lookup_guard(sql, errors, schema):
    """Screen a complete plan before it consumes a letter. Never commit here."""
    from postsqlfix.analysis.mysql_lookup import render_plan

    def eligible(plan):
        try:
            source = _query(sql, "mysql")
            draft = render_plan(sql, plan)
            if draft == sql:
                return False
            target = _query(draft, "mysql")
            return _binding_match(plan.materialize(source), target, {}) and not _relations(
                source, target, schema, "mysql", errors
            )
        except (KeyError, IndexError, ValueError, StopIteration, RecursionError, SqlglotError):
            return False

    return eligible


def check_frame(
    original,
    candidate,
    dialect,
    errors,
    *,
    allow_restructure,
    certified_lift,
    terminal=False,
    schema=None,
    authorize=None,
    closing=None,
    mysql_config=None,
    projection=None,
    reference_sql=None,
    adapter_config=None,
    original_question="",
):
    """Return rejection reasons directly, without interpreting diagnostic text."""
    try:
        source = _query(original, dialect)
    except (SqlglotError, ValueError):
        source = None
    relation_source = source
    if (
        source is None
        and dialect == "postgres"
        and any(e.error_type == "PARSE_ERROR" for e in errors)
    ):
        from postsqlfix.repair.postgres_plan import reconstruct

        # A composed quote + binding plan has a parseable intermediate.
        # Recover it from the input, never from the proposed bindings.
        recovered = reconstruct(original, errors, schema)
        if recovered:
            relation_source = _query(recovered, dialect)

    # Check every route, including reconstructed plans and terminal retries.
    # Passing this check grants no edits. The independent checks below must
    # still account for every changed node, including moved subtrees.
    try:
        new = _query(candidate, dialect)
        changes = _relations(relation_source, new, schema, dialect, errors)
    except (SqlglotError, ValueError):
        return ["candidate is not a single supported query"]
    if changes:
        return changes
    if projection is not None:
        from postsqlfix.repair.mysql_export import binding_view as unseal

        if (
            dialect != "mysql"
            or closing is not None
            or certified_lift
            or allow_restructure
            or not getattr(mysql_config, "structural_rules", {}).get("retry_selected_export")
        ):
            return ["projection retry outside the local binding frame"]
        candidate = unseal(original, candidate, projection, errors, schema)
        if candidate is None:
            return ["expected only the selected binding and its original output name"]
        # Continue with the ordinary binding checks on the unwrapped draft.
        try:
            new = _query(candidate, dialect)
        except (SqlglotError, ValueError):
            return ["candidate is not a single supported query"]
    if closing is not None:
        if dialect == "postgres":
            from postsqlfix.repair.postgres_plan import ScopedPlan

            plan, config = closing
            if (
                type(plan) is ScopedPlan
                and terminal
                and not certified_lift
                and reference_sql is None
                and candidate
                and (plan.failure is None or (authorize and authorize()))
                and candidate == plan.rebuild(original, errors, schema, config)
            ):
                return []
            return ["not the reconstructed scoped repair"]
        from postsqlfix.repair.mysql_close import exact_plan
        from postsqlfix.repair.mysql_group_feedback import GroupRetry, confirmed_source, rebuild

        rule, config = closing
        if isinstance(rule, GroupRetry):
            if (
                dialect != "mysql"
                or not terminal
                or certified_lift
                or not rule.diagnostics
                or rebuild(rule, schema, config) != candidate
                or not confirmed_source(rule, errors, schema, config)
            ):
                return ["not the reconstructed grouping repair"]
            # Check the original binding independently, without carrying over
            # any temporary or candidate-supplied permissions.
            return check_frame(
                original,
                rule.proposal,
                dialect,
                errors,
                allow_restructure=allow_restructure,
                certified_lift=False,
                terminal=True,
                schema=schema,
                mysql_config=config,
            )
        # For a flat nested projection the new plan must pass BOTH the
        # carried-binding witness and the independent exact closing plan.
        if (
            dialect == "mysql"
            and terminal
            and (not certified_lift or rule == "derived_metric")
            and exact_plan(original, candidate, errors, schema, rule, config)
        ):
            if rule in ("reserved_key", "frame_following"):
                # The original has no AST. exact_plan reconstructs only the
                # approved token spans, then parses the entire candidate.
                return []
            return []
        return ["not the exact terminal MySQL plan for this source"]
    if certified_lift:
        # matched_bindings has already checked both the inner frame and the outer use.
        return []
    if dialect == "postgres" and reference_sql is None:
        from postsqlfix.repair.postgres_plan import reconstruct

        if candidate == reconstruct(original, errors, schema):
            return []
    # Reconstruct from the committed source. Suggestions, model text,
    # and value probes are never accepted as authority.
    parser = SQLParser(dialect)
    previous = {t.casefold() for t in parser._extract_tables(source)} if source is not None else set()
    current = {t.casefold() for t in parser._extract_tables(new)}
    grant = None
    if adapter_config is not None:
        language = adapter_for(dialect, adapter_config)
        grant = language.reference(
            original, errors, schema, candidate, question=original_question, terminal=terminal,
            adding=source is not None and not current.issubset(previous),
        )
        if grant and grant.source == original and grant.sql == candidate and (terminal or grant.intermediate):
            reference_sql = grant.sql
            allow_restructure = grant.sources
        elif language.requires_reference(errors):
            return ["candidate differs from the reconstructed dialect repair"]
        else:
            grant = None
    old = source
    if terminal and old is not None and adapter_config is not None and reference_sql is None:
        # A registered lexical normalization has no access to the draft.
        # All remaining edits must still pass the ordinary frame.
        normalized = language.frame_source(original, schema)
        if normalized != original:
            old = _query(normalized, dialect)
    if old is None:
        if grant and grant.syntax:
            return []
        if _syntax_edit(original, candidate, dialect) and any(
            e.error_type in {"PARSE_ERROR", "SYNTAX_ERROR", "PARENTHESES_MISMATCH"}
            and not e.context.get("diagnostic_only")
            for e in errors
        ):
            return []
        return [
            "cannot verify edits to the unparsed input beyond one missing or extra comma or parenthesis"
        ]
    if old is not source:
        previous = {t.casefold() for t in parser._extract_tables(old)}
    missing = {
        e.target.casefold() for e in errors if e.error_type == "TABLE_NOT_FOUND" and e.target
    }
    removed, added = previous - current, current - previous
    reasons = []
    nested = allow_restructure and any(e.error_type == "NESTED_AGGREGATE_FUNCTION" for e in errors)
    if removed and not (
        allow_restructure and (removed <= missing or (added and dialect != "mysql"))
    ):
        reasons.append(f"removed table: {sorted(removed)}")
    if added and not allow_restructure:
        reasons.append(f"added table: {sorted(added)}")
    padding = dialect == "mysql" and any(e.error_type == "SET_ARITY_MISMATCH" for e in errors)
    if not allow_restructure and not padding and len(old.selects) != len(new.selects):
        reasons.append("changed SELECT arity")
    if not nested:
        if old.args.get("where") and not new.args.get("where"):
            reasons.append("removed WHERE clause")
        if old.args.get("group") and not new.args.get("group"):
            reasons.append("removed GROUP BY clause")
    if dialect == "mysql":
        prescribed = apply_mysql_edits(original, errors)
        if prescribed == candidate:
            # Rendered from this source's diagnostics, independent of other pending faults.
            return reasons
        if padding and _set_padding(old, new, errors):
            return reasons
        if any("recursive_slot" in e.context for e in errors):
            if not _slot_change(old, new, errors):
                reasons.append("expected exactly one recursive projection qualifier repair")
            return reasons
        if any(e.error_type == "CTE_COLUMN_ALIAS_MISMATCH" for e in errors):
            if not _interface_change(old, new, errors):
                from postsqlfix.repair.interface_order import width_plan

                plan = width_plan(original, errors)
                reasons.append(
                    plan.instruction()
                    if plan
                    else "expected only a correction of the CTE column list length"
                )
            return reasons
        if padding:
            return ["expected a single trailing NULL padding edit at the diagnosed set operation"]
        if prescribed and all(e.context.get("mysql_edit") for e in errors):
            return ["changed SQL beyond the prescribed MySQL edits"]

        def set_clauses(tree):
            return [
                (
                    op.key,
                    op.args.get("distinct"),
                    op.args.get("order"),
                    op.args.get("limit"),
                    op.args.get("offset"),
                )
                for op in tree.find_all(exp.SetOperation)
            ]

        if set_clauses(old) != set_clauses(new):
            reasons.append("changed protected set operation or global ORDER BY/LIMIT")
        if allow_restructure and getattr(schema, "field_lookups", ()):
            from postsqlfix.analysis.mysql_fields import field_options

            if any(p.sql == candidate for p in field_options(original, errors, schema)):
                return reasons
        if (
            allow_restructure
            and getattr(schema, "composite_lookups", ())
            and sum(1 for _ in new.find_all(exp.Join)) == 1 + sum(1 for _ in old.find_all(exp.Join))
        ):
            # Rebuild from the original sites and snapshot, not the draft or menu label.
            from postsqlfix.analysis.mysql_composite import paired_options
            from postsqlfix.analysis.mysql_lookup import render_plan

            if any(
                render_plan(original, p) == candidate
                for p in paired_options(original, errors, schema)
            ):
                return reasons
        rules = getattr(mysql_config, "structural_rules", {})
        if rules.get("peer_count_window"):
            from postsqlfix.repair.mysql_grouped_window import peer_count

            if peer_count(original, errors, mysql_config) == candidate:
                return reasons
        if rules.get("preserve_set_order") and isinstance(old, exp.Union):
            from postsqlfix.repair.mysql_set_order import binding_view

            new = binding_view(old, new, errors)
            if new is None:
                return ["changed output positions used by global ORDER BY"]
        reasons.extend(
            _mysql_changes(old, new, errors, terminal=terminal, schema=schema, authorize=authorize)
        )
    elif not reasons:
        if reference_sql is not None:
            try:
                expected = _query(reference_sql, dialect)
            except (SqlglotError, ValueError):
                return ["cannot parse the reconstructed repair"]
            if first_denied(cells(expected), cells(new), lambda *_: False) is not None:
                return ["changed SQL beyond the independently reconstructed repair"]
            old = expected
        if (
            any(e.error_type == "TABLE_NOT_FOUND" for e in errors)
            and schema is not None
            and not (grant and grant.missing_source)
        ):
            from dataclasses import replace

            from postsqlfix.repair.table_frame import rebind_tables

            grants = [
                replace(
                    e,
                    context={
                        **e.context,
                        "catalog_tables": tuple(schema.tables),
                        "fold_aliases": dialect == "sqlite",
                    },
                )
                for e in errors
                if e.error_type == "TABLE_NOT_FOUND"
            ]
            restored = rebind_tables(old, new, grants)
            if restored is None:
                return ["cannot verify table and qualifier replacements"]
            old = restored
        if errors and all(e.error_type == "DUPLICATE_ALIAS" for e in errors):
            return [] if _alias_only(old, new, errors[0]) else ["changed more than the alias"]
        denied = compare_edits(old, new, dialect, errors, schema, allow_restructure)
        if denied and dialect == "postgres" and reference_sql is None:
            from postsqlfix.repair.scoped_roles import aligned_view
            from postsqlfix.repair.structural_frame import BINDINGS

            if errors and all(e.error_type in BINDINGS for e in errors):
                view = aligned_view(old, new, schema)
                if view is not None:
                    denied = compare_edits(old, view, dialect, errors, schema, allow_restructure)
        reasons.extend(denied)
    return reasons
