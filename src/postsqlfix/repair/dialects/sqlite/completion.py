"""Related edits are rebuilt and verified as one SQLite proposal."""

from collections import defaultdict
from dataclasses import replace

from sqlglot import exp
from sqlglot.errors import SqlglotError

from postsqlfix.core.cqs import sqlite_name as fold
from postsqlfix.repair.scoped_roles import sources

from .edits import Script, fields, plain_column, quote, require, single, unique
from .keys import key_affinity
from .paths import _anchor, _graph


def _producer_alias(block, reads, producer, role):
    """Repeated SUM/MIN/MAX reads of a field exported under its aggregate label."""
    require(isinstance(producer, exp.Select) and not producer.find(exp.Window, exp.Subquery))
    require(producer.args.get("group") and not producer.args.get("joins"))
    outputs = [fold(x.alias_or_name) for x in producer.expressions]
    require(all(outputs) and len(outputs) == len(set(outputs)))
    resolved = []
    for c in reads:
        require(fold(c.name) not in outputs)
        agg = c.find_ancestor(exp.AggFunc, exp.Select)
        require(isinstance(agg, (exp.Sum, exp.Min, exp.Max)))
        require(agg.find_ancestor(exp.Select) is block)
        match = unique(
            x.alias
            for x in producer.expressions
            if isinstance(x, exp.Alias)
            and type(x.this) is type(agg)
            and plain_column(x.this.this)
            and fold(x.this.this.name) == fold(c.name)
        )
        resolved.append((c, quote(role, match)))
    return resolved


def _repeated_filter(script, blocks, schema):
    """A lost internal fragment must be spelled out by each CTE label."""
    from postsqlfix.validation.bindings import scope_sources
    from .fields import _role

    replacements = []
    for block, cols in blocks.items():
        require(isinstance(block.parent, exp.CTE) and block.parent.this is block)
        require(not block.args.get("joins") and not block.find(exp.Subquery))
        col = unique(cols)
        eq = col.parent
        require(isinstance(eq, exp.EQ) and eq.left is col and isinstance(eq.right, exp.Literal))
        require(eq.find_ancestor(exp.Where, exp.Select) is block.args.get("where"))
        owners, error = scope_sources(block, True)
        require(not error)
        owner = _role(owners, col, schema)
        require(owner and not any(fold(x.alias) == fold(col.name) for x in block.expressions))
        old, label = fold(col.name), fold(block.parent.alias)
        require(old.isascii() and old.isalnum())

        # Keep both ends. The declaration is independent evidence for
        # the missing fragment, including the surrounding letters.
        def witnessed(name, old=old, label=label):
            word = fold(name)
            return (
                word.isascii()
                and word.isalnum()
                and len(word) > len(old)
                and any(
                    word.startswith(old[:i])
                    and word.endswith(old[i:])
                    and word[i - 3 : len(word) - len(old) + i + 3] in label
                    for i in range(3, len(old) - 2)
                )
            )

        target = unique(x for x in schema.columns[owner.name] if witnessed(x))
        replacements.append((col, owner.name, target))
    require(len({(owner, fold(c.name), name) for c, owner, name in replacements}) == 1)
    for c, _, name in replacements:
        script.rename(c, name)


def cte_bindings(script, tree, reads, schema, rules):
    """Bind a consumer to an existing output or append one to-one lookups."""
    require(len(list(tree.find_all(exp.With))) == 1 and not tree.args["with"].args.get("recursive"))
    declared = {fold(c.alias): c for c in tree.ctes}
    require(len(declared) == len(tree.ctes) and all(not c.alias_column_names for c in tree.ctes))
    require(not set(declared).intersection(map(fold, schema.tables)))
    blocks = defaultdict(list)
    for c in reads:
        blocks[c.find_ancestor(exp.Select)].append(c)
    require(0 < len(blocks) <= 4)
    if (
        rules.get("sibling_bindings")
        and rules.get("shared_key_repair")
        and any(
            isinstance(c.parent, exp.EQ) and isinstance(c.parent.parent, exp.Join) for c in reads
        )
    ):
        from .coordinated import reuse_endpoint

        for block, cols in blocks.items():
            require(isinstance(block.parent, exp.CTE) and block.parent.this is block)
            reuse_endpoint(script, block, unique(cols), schema)
        return "cte_endpoint"
    if (
        len(blocks) > 1
        and rules.get("sibling_bindings")
        and rules.get("linked_spelling")
        and all(
            isinstance(c.parent, exp.EQ) and isinstance(c.parent.right, exp.Literal) for c in reads
        )
        and all(not c.table and not b.args.get("joins") for b, cols in blocks.items() for c in cols)
        and all(fold(c.name) not in fields(schema, t) for c in reads for t in schema.tables)
    ):
        _repeated_filter(script, blocks, schema)
        return "linked_spelling"
    for block, cols in blocks.items():
        require(block and not block.args.get("joins") and not block.find(exp.Window))
        src = block.args.get("from") or block.args.get("from_")
        require(src and isinstance(src.this, exp.Table))
        source = src.this
        require(not source.db and not source.catalog and not source.alias_column_names)
        role = source.alias_or_name
        require(all(not c.table or fold(c.table) == fold(role) for c in cols))
        name = fold(source.name)
        if name in declared:
            require(rules.get("aggregate_exports"))
            for old, new in _producer_alias(block, cols, declared[name].this, role):
                script.bind(old, new)
            continue
        # A body without CTE inputs is a single ordinary physical scope.
        require(block.find_ancestor(exp.CTE) and source.name in schema.columns)
        if rules.get("cte_membership") and len(cols) == 1 and isinstance(cols[0].parent, exp.In):
            from .exports import membership_filter

            membership_filter(script, tree, block, cols[0], source, schema)
            continue
        require(len(list(block.find_all(exp.Select))) == 1)
        roles = sources(block.copy(), schema)
        anchor = unique(roles)
        names = {fold(c.name) for c in cols}
        require(not names.intersection(fields(schema, anchor.table)))
        edge = unique(
            e
            for e in _graph(schema).get(anchor.table, ())
            if ((anchor.table, e.left), (e.target, e.right)) in schema.single_column_fks
            and names <= fields(schema, e.target).keys()
        )
        keys = schema.dialect_metadata.get("comparison_keys", {})
        require(anchor.table in keys and edge.right in keys.get(edge.target, ()))
        kind = key_affinity(schema, (anchor.table, edge.left))
        require(kind and kind == key_affinity(schema, (edge.target, edge.right)))
        require(
            all(
                c.find_ancestor(exp.AggFunc, exp.Where, exp.Order, exp.Having, exp.Group)
                for c in cols
            )
        )
        _anchor(script, block, roles, [edge.target], schema, {id(c) for c in cols})
        for c in cols:
            script.bind(c, quote(edge.target, fields(schema, edge.target)[fold(c.name)]))
        join = edge.join(anchor.name)
        join.set("side", "LEFT")
        script.insert(block, 0, [join])
    return "cte_lookup"


def _unit_source(tree, sql, schema, name):
    """A constant-only query can use one neutral row for an absent dummy table."""
    require(name and fold(name) not in {fold(t) for t in schema.tables})
    require(isinstance(tree, exp.Select) and not tree.ctes)
    require(not any(v for k, v in tree.args.items() if k not in {"expressions", "from", "from_"}))
    src = tree.args.get("from") or tree.args.get("from_")
    require(src and isinstance(src.this, exp.Table) and not src.this.alias)
    require(fold(src.this.name) == fold(name) and not src.this.db and not src.this.catalog)
    require(
        not any(x.find_ancestor(exp.Select) is tree for x in tree.find_all(exp.Column, exp.Star))
    )
    require(not any(fold(c.table) == fold(name) for c in tree.find_all(exp.Column)))
    script = Script(sql, tree)
    script.derived(src.this, exp.select(exp.Literal.number(1)))
    return script.finish()


def complete_lexical(local, errors, schema, config):
    """For one lost prefix, close a second catalog obligation before submitting."""
    from postsqlfix.repair.relation_frame import relation_changes
    from postsqlfix.validation.validator import HierarchicalValidator
    from .joint import joint_patch

    if not schema or not any(e.error_type == "PARSE_ERROR" for e in errors):
        return local
    try:
        sql = local.sql
        tree = single(sql)
        dummy = config.native_rules.get("singleton_source")
        if not tree.ctes and not (dummy and fold(dummy) in fold(sql)):
            return local
        check = HierarchicalValidator(schema, dialect="sqlite", dialect_config=config)
        pending = [
            e for e in check.validate_sql(sql).errors if e.error_type != "DIVISION_BY_ZERO_RISK"
        ]
        # A recovered header can reveal both a cast and missing names.
        # The normalized spelling has different offsets, so diagnose it again.
        if tree.ctes and config.structural_rules.get("sibling_bindings"):
            casts = [e for e in pending if e.context.get("sqlite_token") == "cast"]
            if casts and config.structural_rules.get("explicit_casts"):
                from .spans import spelling_patch

                normalized = spelling_patch(sql, casts, config, schema)
                require(normalized)
                sql = normalized.sql
                tree = single(sql)
                pending = [
                    e
                    for e in check.validate_sql(sql).errors
                    if e.error_type != "DIVISION_BY_ZERO_RISK"
                ]
        if not pending:
            return replace(local, sql=sql)
        if len(pending) == 1 and pending[0].error_type == "TABLE_NOT_FOUND":
            require(config.structural_rules.get("neutral_source"))
            require(dummy and fold(pending[0].target or "") == fold(dummy))
            fixed = _unit_source(tree, sql, schema, dummy)
        else:
            require(tree.ctes)
            plan = joint_patch(sql, pending, schema, config.structural_rules)
            require(plan and plan.action in {"cte_lookup", "cte_endpoint", "linked_spelling"})
            fixed = plan.sql
        require(not relation_changes(tree, single(fixed), schema, "sqlite", lambda *_: False))
        return replace(local, sql=fixed)
    except (SqlglotError, ValueError, KeyError, IndexError, RecursionError):
        return local


def foreign_qualifier(sql, schema):
    """Resolve a.b.key = b.key only through an explicit FK of a."""
    from postsqlfix.repair.structural_frame import at_path
    from postsqlfix.validation.bindings import expression_path

    try:
        tree = single(sql)
        require(len(list(tree.find_all(exp.Select))) == 1)
        roles = sources(tree, schema)
        col = unique(c for c in tree.find_all(exp.Column) if len(c.parts) == 3)
        dbs = schema.dialect_metadata.get("databases")
        require(dbs and fold(col.db) not in {"main", "temp", *map(fold, dbs)})
        eq = col.parent
        require(isinstance(eq, exp.EQ) and isinstance(eq.parent, exp.Join))
        other = eq.left if col is eq.right else eq.right
        require(
            plain_column(other)
            and fold(other.table) == fold(col.table)
            and fold(other.name) == fold(col.name)
        )
        a = unique(x for x in roles if fold(x.name) == fold(col.db))
        b = unique(x for x in roles if fold(x.name) == fold(col.table))
        require(a != b and max(a.position, b.position) == eq.parent.index + 1)
        edge = unique(
            e
            for e in _graph(schema).get(a.table, ())
            if e.target == b.table
            and fold(e.right) == fold(col.name)
            and ((a.table, e.left), (b.table, e.right)) in schema.single_column_fks
        )
        script = Script(sql, tree)
        start, _ = script.span(col.parts[0])
        _, stop = script.span(col.this)
        require(not any(m in sql[start:stop] for m in ("--", "/*")))
        ref = quote(a.name, edge.left)
        at_path(script.expected, expression_path(col)).replace(ref)
        script._put(start, stop, ref.sql("sqlite"))
        return script.finish()
    except (SqlglotError, ValueError, KeyError, IndexError, RecursionError):
        return None


def elapsed(sql, schema, units):
    """Lower (MAX(timestamp) - MIN(timestamp)).days to elapsed whole days."""
    from sqlglot import Dialect, parse_one
    from postsqlfix.diagnostics.dialect.sqlite import elapsed_intervals
    from postsqlfix.repair.structural_frame import at_path
    from postsqlfix.validation.bindings import expression_path

    try:
        tree = single(sql)
        roles = sources(tree, schema)
        require(roles and len(list(tree.find_all(exp.Select))) == 1)
        signatures = schema.dialect_metadata.get("signatures", {})
        for f in ("floor", "julianday", "max", "min"):
            require(signatures.get(f) and all(b for _, _, b in signatures[f]))
        dot = unique(elapsed_intervals(tree, units))
        diff = dot.this.this
        for item in (diff.left, diff.right):
            require(isinstance(item, (exp.Max, exp.Min)) and plain_column(item.this))
            require(not item.expressions)
            role = unique(r for r in roles if fold(r.name) == fold(item.this.table))
            field = fields(schema, role.table)[fold(item.this.name)]
            require(
                str(schema.types[role.table, field]).upper() in {"DATE", "DATETIME", "TIMESTAMP"}
            )
        script = Script(sql, tree)
        _, end = script.span(dot.expression)
        tokens = [t for t in Dialect.get_or_raise("sqlite").tokenize(sql) if t.end < end]
        depth = 0
        for token in reversed(tokens):
            if token.text == ")":
                depth += 1
            elif token.text == "(":
                depth -= 1
                if depth == 0:
                    break
        else:
            return None
        require(not any(m in sql[token.start : end] for m in ("--", "/*")))
        left, right = diff.left.sql("sqlite"), diff.right.sql("sqlite")
        text = f"FLOOR(JULIANDAY({left}) - JULIANDAY({right}))"
        at_path(script.expected, expression_path(dot)).replace(parse_one(text, read="sqlite"))
        script._put(token.start, end, text)
        return script.finish()
    except (SqlglotError, ValueError, KeyError, IndexError, RecursionError):
        return None
