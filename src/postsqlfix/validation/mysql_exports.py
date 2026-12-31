"""Resolve one MySQL export interface per scope, in dependency order.

Raw projection width is distinct from the interface supplied by a CTE
header. A set operation takes names from its left operand and compares
both raw widths. Cached interfaces never recursively expand SQL text.
"""

from collections import Counter
from dataclasses import dataclass

from sqlglot import exp
from sqlglot.dialects.mysql import MySQL

from postsqlfix.diagnostics.dialect.native_parser import MySQLParser
from postsqlfix.diagnostics.error_model import ValidationError
from postsqlfix.validation.bindings import block_path


class _ProjectionParser(MySQLParser):
    """Retain source text for unaliased expressions without reprinting the AST.

    In MySQL, two expressions with the same AST can have different output
    names, e.g. 1+1 and 1 + 1. The token bounds belong to this SELECT item.
    """

    def _projection(self):
        start = self._curr
        node = self._parse_expression()
        if (
            node is not None
            and start
            and self._prev
            and not node.is_star
            and not isinstance(node, (exp.Alias, exp.Column, exp.Literal))
        ):
            node.meta["mysql_label"] = self.sql[start.start : self._prev.end + 1]
        return node

    def _parse_projections(self):
        return self._parse_csv(self._projection)


def parse_interfaces(sql):
    dialect = MySQL()
    return _ProjectionParser(dialect=dialect).parse(dialect.tokenize(sql), sql)[0]


@dataclass(frozen=True)
class Slots:
    # None means that the schema could not establish a width. An anonymous
    # expression still consumes one slot even when we cannot infer its label.
    labels: tuple
    width: int | None

    @classmethod
    def known(cls, labels):
        names = tuple(labels)
        return cls(names, len(names))


UNKNOWN = Slots((), None)


def _concat(parts):
    # Avoid expanding a malformed chain of repeated stars exponentially.
    # Keep width exact and retain two occurrences as a duplicate witness.
    labels = []
    width = 0
    counts = Counter()
    for part in parts:
        if width is not None:
            width = width + part.width if part.width is not None else None
        for label in part.labels:
            key = label.casefold()
            if counts[key] < 2:
                labels.append(label)
                counts[key] += 1
    return Slots(tuple(labels), width)


def combine(left, right, using=(), *, natural=False, right_join=False):
    """Return unqualified star slots and any USING names without unique owners."""
    a = Counter(c.casefold() for c in left.labels)
    b = Counter(c.casefold() for c in right.labels)
    keys = (a.keys() & b.keys()) if natural else {x.casefold() for x in using}
    missing = sorted(k for k in keys if a[k] != 1 or b[k] != 1)
    if left.width is None or right.width is None:
        return Slots(_concat((left, right)).labels, None), ()
    if missing or (
        natural and (left.width != len(left.labels) or right.width != len(right.labels))
    ):
        return Slots(_concat((left, right)).labels, None), tuple(missing)
    if not keys:
        return _concat((left, right)), ()
    lead, follow = (right, left) if right_join else (left, right)
    common = [c for c in lead.labels if c.casefold() in keys]
    remaining = [c for side in (lead, follow) for c in side.labels if c.casefold() not in keys]
    joined = _concat((Slots.known(common), Slots.known(remaining)))
    return Slots(joined.labels, left.width + right.width - len(keys)), ()


def declared_fields(table):
    if not isinstance(table.this, exp.JSONTable):
        return None
    spec = table.this.args.get("schema")
    if spec is None:
        return None
    return tuple(
        c.name for c in spec.find_all(exp.JSONColumnDef) if isinstance(c.this, exp.Identifier)
    )


def _inputs(scope, sources, schema, outputs):
    inputs = {}
    for alias, src in sources[scope].items():
        if isinstance(src, exp.Table):
            declared = declared_fields(src)
            if declared is not None:
                inputs[alias] = Slots.known(declared)
                continue
            table = schema.table_key(src.name)
            cols = schema.columns.get(table)
            ordered = getattr(schema, "column_order", {}).get(table)
            if ordered and set(ordered) == cols:
                cols = ordered
            inputs[alias] = (
                Slots.known(sorted(cols) if isinstance(cols, (set, frozenset)) else cols)
                if cols
                else UNKNOWN
            )
        else:
            # A recursive name can point to the whole left UNION prefix,
            # including this branch. Its interface is already fixed by the
            # explicit header or by the leftmost anchor, without unrolling.
            while src not in outputs and not src.outer_columns and src.union_scopes:
                src = src.union_scopes[0]
            if src not in outputs and src.outer_columns:
                inputs[alias] = Slots.known(src.outer_columns)
            else:
                inputs[alias] = outputs.get(src, UNKNOWN)
    return inputs


def _diagnostic(scope, kind, target, msg, suggestion, **context):
    return ValidationError(
        layer="beta",
        error_type=kind,
        component="SELECT",
        target=target,
        message=msg,
        suggestion=suggestion,
        context=dict(scope_path=block_path(scope), **context),
    )


def _projection(scope, inputs, schema, issues, merged):
    query = scope.expression

    def lookup(name):
        return inputs.get(name.lower() if schema.lower_case_table_names else name, UNKNOWN)

    clause = query.args.get("from") or query.args.get("from_")
    star = lookup(clause.this.alias_or_name) if clause and clause.this else UNKNOWN
    joins = query.args.get("joins", ())
    if any(e.is_star for e in query.expressions) or any(
        j.args.get("using") or j.args.get("method") == "NATURAL" for j in joins
    ):
        for index, join in enumerate(joins):
            using = [x.name for x in join.args.get("using") or ()]
            natural = join.args.get("method") == "NATURAL"
            rhs = lookup(join.this.alias_or_name)
            star, missing = combine(
                star, rhs, using, natural=natural, right_join=join.side == "RIGHT"
            )
            for name in missing:
                issues.append(
                    _diagnostic(
                        scope,
                        "MYSQL_USING_KEY",
                        f"{index}.{name}",
                        f"USING column {name!r} must occur once on each side of this JOIN.",
                        "Check both inputs of this JOIN.",
                        diagnostic_only=True,
                    )
                )
        if len(joins) + 1 != len(inputs):
            star = UNKNOWN
        if star.width is not None:
            merged[scope] = Counter(c.casefold() for c in star.labels)
    parts = []
    for e in query.expressions:
        if e.is_star:
            parts.append(lookup(e.table) if isinstance(e, exp.Column) and e.table else star)
        elif isinstance(e, (exp.Alias, exp.Column, exp.Literal)) and e.alias_or_name:
            parts.append(Slots.known([e.alias_or_name]))
        elif e.meta.get("mysql_label"):
            parts.append(Slots.known([e.meta["mysql_label"]]))
        else:
            parts.append(Slots((), 1))
    return _concat(parts)


def inspect_exports(scopes, schema, *, duplicates=True, trim_headers=False):
    """Populate the name cache used by gamma and emit structural diagnostics."""
    raw = {}
    outputs = {}
    issues = []
    for scope in scopes:
        query = scope.expression
        if isinstance(query, exp.SetOperation) and len(scope.union_scopes) == 2:
            left, right = (raw.get(s, UNKNOWN) for s in scope.union_scopes)
            slots = left
            if left.width is not None and right.width is not None and left.width != right.width:
                issues.append(
                    _diagnostic(
                        scope,
                        "SET_ARITY_MISMATCH",
                        query.key,
                        f"{query.key.upper()} projects {left.width} columns on the left and {right.width} on the right.",
                        "Align branch widths without changing the existing expressions.",
                        left_width=left.width,
                        right_width=right.width,
                    )
                )
        elif isinstance(query, exp.Select):
            needs_inputs = any(e.is_star for e in query.expressions) or any(
                j.args.get("using") or j.method == "NATURAL" for j in query.args.get("joins", ())
            )
            inputs = _inputs(scope, scopes, schema, outputs) if needs_inputs else {}
            slots = _projection(scope, inputs, schema, issues, scopes.merged)
        elif isinstance(query, exp.Lateral) and scope.subquery_scopes:
            slots = outputs.get(scope.subquery_scopes[0], UNKNOWN)
        else:
            slots = UNKNOWN
        raw[scope] = slots
        # SQLGlot also propagates the header onto both UNION children.
        # Only the actual declaration carries a width obligation. Recursive
        # references to the anchor must nevertheless see the declared names.
        names = scope.outer_columns
        exposed = Slots.known(names) if names else slots
        outputs[scope] = exposed
        scopes.exports[scope] = list(dict.fromkeys(exposed.labels))
        lateral = isinstance(query, exp.Lateral) and isinstance(query.this, exp.Subquery)
        if not (scope.is_cte or scope.is_derived_table or lateral):
            continue
        node = query if lateral else query.parent
        if names and slots.width is not None and len(names) != slots.width:
            owner = node.alias if node else ""
            kind = "CTE_COLUMN_ALIAS_MISMATCH" if scope.is_cte else "DERIVED_COLUMN_ALIAS_MISMATCH"
            cut = None
            if (
                trim_headers
                and scope.is_cte
                and isinstance(node, exp.CTE)
                and 0 < slots.width < len(names)
            ):
                cols = node.args["alias"].columns
                end = cols[slots.width - 1].meta.get("end")
                last = cols[-1].meta.get("end")
                if end is not None and last is not None:
                    cut = (end + 1, last + 1)
            issues.append(
                _diagnostic(
                    scope,
                    kind,
                    owner,
                    f"{owner!r} declares {len(names)} names for {slots.width} output positions.",
                    "Correct only the suffix of the explicit column list. Preserve all other expressions.",
                    cte=owner,
                    output_width=slots.width,
                    header_cut=cut,
                    diagnostic_only=not scope.is_cte,
                )
            )
        if duplicates:
            counts = Counter(c.casefold() for c in exposed.labels)
            for key, count in counts.items():
                if count > 1:
                    issues.append(
                        _diagnostic(
                            scope,
                            "DUPLICATE_EXPORT",
                            key,
                            f"Derived source exports the name {key!r} more than once.",
                            "Choose distinct output names.",
                            diagnostic_only=True,
                        )
                    )
    return issues
