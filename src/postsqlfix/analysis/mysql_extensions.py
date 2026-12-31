"""Field evidence on a fixed snapshot. No change to the general JOIN graph."""

from dataclasses import dataclass

from postsqlfix.analysis.mysql_lookup import quote


@dataclass(frozen=True)
class Dimension:
    source: str
    target: str
    keys: tuple
    fields: tuple
    corroborate: tuple
    distinct: bool
    canonical: bool
    role: str

    def relation(self):
        if not self.distinct:
            return quote(self.target)
        # Use exactly the profiled projection also at repair time. DISTINCT
        # on this lookup cannot collapse duplicates of the original source.
        names = dict.fromkeys(
            [b for _, b in self.keys] + list(self.fields) + list(self.corroborate[1:])
        )
        cols = ", ".join(map(quote, names))
        return f"(SELECT DISTINCT {cols} FROM {quote(self.target)})"

    def join(self, alias):
        on = " AND ".join(f"_pf_base.{quote(a)} = {alias}.{quote(b)}" for a, b in self.keys)
        return f"LEFT JOIN {self.relation()} AS {alias} ON {on}"

    def describe(self, alias, field):
        keys = " AND ".join(f"{alias}.{a} = {self.target}.{b}" for a, b in self.keys)
        return f"{self.target}.{field} ({self.role}) using {keys}"


@dataclass(frozen=True)
class ForeignDimension(Dimension):
    """One oriented, grouped FK. The lookup side itself must be unique."""

    def link(self):
        ((a, b),) = self.keys
        return ((self.source, a), (self.target, b))

    def supported(self, schema):
        if (
            not schema.single_column_fks
            or self.source == self.target
            or len(self.keys) != 1
            or self.canonical
            or self.distinct
            or self.corroborate
        ):
            return False
        edge = self.link()
        (_, a), (_, b) = edge
        left = schema.get_column_type(self.source, a)
        return bool(
            left
            and left == schema.get_column_type(self.target, b)
            and set(schema.primary_keys.get(self.target, ())) == {b}
            and set(self.fields).issubset(schema.columns.get(self.target, ()))
            and (schema.supports_fk(edge) or schema.supports_fk(edge[::-1]))
        )


@dataclass(frozen=True)
class Suffix:
    source: str
    identifier: str
    field: str
    references: tuple
    canonical = False

    @property
    def fields(self):
        return (self.field,)

    def describe(self, alias, field):
        return (
            f"the text after the dot in {alias}.{self.identifier}, including leading zeros "
            f"(matches {field} in {', '.join(self.references)})"
        )


@dataclass(frozen=True)
class Receipt:
    dimension: Dimension | Suffix
    field: str
    rows: int
    joined: int
    hits: int
    populated: int
    conflicts: int

    def valid(self):
        return (
            all(
                type(n) is int
                for n in (self.rows, self.joined, self.hits, self.populated, self.conflicts)
            )
            and 0 < self.populated <= self.hits <= self.rows == self.joined
            and self.conflicts == 0
            and self.field in self.dimension.fields
        )

    def complete(self):
        return self.valid() and self.dimension.canonical and self.populated == self.rows


def _dimensions(schema, rules, kind=Dimension):
    for rule in rules:
        target = rule["target"]
        keys = tuple(map(tuple, rule["keys"]))
        fields = tuple(rule["fields"])
        check = tuple(rule.get("corroborate", ()))
        distinct = rule.get("distinct", False)
        canonical = rule.get("canonical", False)
        if (
            not keys
            or not fields
            or any(len(k) != 2 for k in keys)
            or any(len(set(side)) != len(keys) for side in zip(*keys))
            or len(check) not in (0, 2)
            or len(set(fields)) != len(fields)
            or type(distinct) is not bool
            or type(canonical) is not bool
            or set(rule)
            - {
                "sources",
                "target",
                "keys",
                "fields",
                "corroborate",
                "distinct",
                "canonical",
                "role",
            }
        ):
            raise ValueError("Invalid source extension")
        right = schema.columns.get(target, ())
        for source in rule["sources"]:
            left = schema.columns.get(source, ())
            if (
                source == target
                or not left
                or not right
                or not set(fields).issubset(right)
                or any(f.casefold() in {c.casefold() for c in left} for f in fields)
            ):
                continue
            if all(
                a in left
                and b in right
                and schema.get_column_type(source, a)
                and schema.get_column_type(source, a) == schema.get_column_type(target, b)
                for a, b in keys + ((check,) if check else ())
            ):
                yield kind(source, target, keys, fields, check, distinct, canonical, rule["role"])


def profile_extensions(schema, cursor, rules):
    if schema.foreign_keys:
        return ()
    return _measure(cursor, _dimensions(schema, rules))


def profile_foreign(schema, cursor, rules):
    if not schema.foreign_keys or not schema.single_column_fks:
        return ()
    return _measure(
        cursor, (d for d in _dimensions(schema, rules, ForeignDimension) if d.supported(schema))
    )


def _measure(cursor, dimensions):
    result = []
    for d in dimensions:
        key = f"_pf_d.{quote(d.keys[0][1])}"
        conflicts = "0"
        if d.corroborate:
            a, b = d.corroborate
            conflicts = (
                f"COUNT(CASE WHEN {key} IS NOT NULL AND "
                f"(_pf_base.{quote(a)} = _pf_d.{quote(b)}) IS NOT TRUE THEN 1 END)"
            )
        counts = ", ".join(f"COUNT(_pf_d.{quote(c)})" for c in d.fields)
        source = quote(d.source)
        cursor.execute(
            f"SELECT (SELECT COUNT(*) FROM {source}), COUNT(*), COUNT({key}), "
            f"{conflicts}, {counts} FROM {source} AS _pf_base {d.join('_pf_d')}"
        )
        rows, joined, hits, bad, *values = cursor.fetchone()
        for field, n in zip(d.fields, values, strict=True):
            receipt = Receipt(d, field, rows, joined, hits, n, bad)
            if receipt.valid():
                result.append(receipt)
    return tuple(dict.fromkeys(result))


def profile_suffixes(schema, cursor, rules):
    if schema.foreign_keys:
        return ()
    result = []
    for rule in rules:
        name, prefix, field = rule["identifier"], rule["prefix"], rule["field"]
        refs = tuple(rule["references"])
        if not refs or len({name, prefix, field}) != 3:
            raise ValueError("Incomplete identifier format")

        def verified(table, column, side):
            cols = schema.columns.get(table, ())
            if not all(
                c in cols
                and (schema.get_column_type(table, c) or "")
                .lower()
                .startswith(("varchar(", "char("))
                for c in (name, column)
            ):
                return 0
            x = quote(name)
            cursor.execute(
                f"SELECT COUNT(*), COUNT(CASE WHEN {x} REGEXP '^[^.]+[.][^.]+$' "
                f"AND CAST(SUBSTRING_INDEX({x},'.',{side}) AS BINARY) = "
                f"CAST({quote(column)} AS BINARY) THEN 1 END) FROM {quote(table)}"
            )
            total, matches = cursor.fetchone()
            return total if type(total) is int and type(matches) is int and total == matches else 0

        if not all(verified(t, field, -1) > 0 for t in refs):
            continue
        for source in rule["sources"]:
            if field in schema.columns.get(source, ()):
                continue
            n = verified(source, prefix, 1)
            if n > 0:
                result.append(Receipt(Suffix(source, name, field, refs), field, n, n, n, n, 0))
    return tuple(dict.fromkeys(result))
