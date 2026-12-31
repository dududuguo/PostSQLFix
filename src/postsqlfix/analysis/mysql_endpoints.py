"""MySQL existing JOIN endpoints. Evidence ranks suggestions, never grants writes."""

from dataclasses import dataclass

from sqlglot import exp
from sqlglot.errors import SqlglotError

from postsqlfix.analysis.mysql_lookup import quote
from postsqlfix.core.mysql_reference import column_key
from postsqlfix.core.sql_parser import parse_mysql_query
from postsqlfix.validation.bindings import join_chain, scope_sources


@dataclass(frozen=True)
class Evidence:
    rows: int
    hits: int
    peak: int
    conflicts: int


@dataclass(frozen=True)
class Endpoint:
    source: str
    missing: str
    label: str
    candidate: str
    profiles: tuple


@dataclass(frozen=True)
class FieldRule:
    source: str
    missing: str
    excluded: frozenset
    caution: frozenset
    candidate: str
    profiles: tuple
    witnesses: tuple


def field_rank(local_pair, excluded, mapped, profile):
    """SubjectEndpoints.rank. Partial agreement is only a ranking signal."""
    if not local_pair:
        return 2
    if excluded:
        return 4
    if (
        mapped
        and profile is not None
        and 2 * profile.conflicts < profile.hits <= profile.rows
        and profile.peak == 1
    ):
        return 1
    return 2


def _field_rules(schema, cursor, rule):
    code = rule["missing"]
    field = rule.get("candidate", "")
    witness = rule.get("witness")
    exclude = frozenset(c.casefold() for c in rule["exclude"])
    caution = frozenset(c.casefold() for c in rule.get("caution", ()))
    if (
        exclude & caution
        or {field.casefold(), code.casefold()} & (exclude | caution)
        or field.casefold() == code.casefold()
        or (
            witness
            and (
                not field
                or len(witness) != 2
                or witness[0].casefold() == field.casefold()
                or witness[1].casefold() == code.casefold()
            )
        )
    ):
        raise ValueError("Conflicting endpoint field roles")
    for source in rule["sources"]:
        cols = schema.columns.get(source, ())
        if not cols or any(c.casefold() == code.casefold() for c in cols):
            continue
        profiles, witnesses = [], []
        for peer in rule["peers"]:
            if peer == source or code not in schema.columns.get(peer, ()):
                continue
            # Register the role even if this snapshot cannot compare the keys.
            profiles.append((peer, None))

            def comparable(a, b):
                typ = schema.get_column_type(source, a)
                return bool(
                    typ
                    and typ == schema.get_column_type(peer, b)
                    and a in cols
                    and b in schema.columns[peer]
                )

            if not field or not comparable(field, code):
                continue
            projection, disagreement = "", "0"
            if witness and comparable(*witness):
                projection = f", MIN({quote(witness[1])}) w"
                disagreement = (
                    f"COUNT(CASE WHEN r.k IS NOT NULL AND "
                    f"(l.{quote(witness[0])} = r.w) IS NOT TRUE THEN 1 END)"
                )
                witnesses.append((peer, tuple(witness)))
            cursor.execute(
                f"SELECT (SELECT COUNT(*) FROM {quote(source)}), COUNT(*), COUNT(r.k), "
                f"COALESCE(MAX(r.n),0), {disagreement} FROM {quote(source)} l LEFT JOIN "
                f"(SELECT {quote(code)} k, COUNT(*) n{projection} FROM {quote(peer)} "
                f"GROUP BY {quote(code)}) r ON l.{quote(field)} = r.k"
            )
            rows, joined, hits, peak, bad = cursor.fetchone()
            if joined == rows:
                profiles[-1] = (peer, Evidence(rows, hits, peak, bad))
        if profiles:
            yield FieldRule(
                source, code, exclude, caution, field, tuple(profiles), tuple(witnesses)
            )


def rank(edited, clash, mapped, profile):
    """EndpointRoles.rank. 0/1 preferred, 2 neutral, 3 omit, 4 veto."""
    if not edited:
        return 2
    if clash:
        return 4
    if not mapped or profile is None:
        return 2
    if not (0 < profile.hits <= profile.rows and profile.peak == 1 and profile.conflicts == 0):
        return 3
    return 0 if profile.hits == profile.rows else 1


def profile_endpoints(schema, cursor, rules):
    """One bounded aggregate per declared pair, no raw values retained.

    Group the peer first to avoid materializing fanout. A single peer row must
    corroborate the code using the independent label. NULL is not agreement.
    """
    result = []
    for rule in rules:
        if "exclude" in rule:
            result.extend(_field_rules(schema, cursor, rule))
            continue
        code, label, field = (rule[k] for k in ("missing", "label", "candidate"))
        if len({c.casefold() for c in (code, label, field)}) != 3:
            raise ValueError("Endpoint names must be distinct")
        for source in rule["sources"]:
            cols = schema.columns.get(source, ())
            if not {label, field}.issubset(cols) or any(
                c.casefold() == code.casefold() for c in cols
            ):
                continue
            profiles = []
            for peer in rule["peers"]:
                if source == peer or not {label, code}.issubset(schema.columns.get(peer, ())):
                    continue
                if any(
                    not schema.get_column_type(source, a)
                    or schema.get_column_type(source, a) != schema.get_column_type(peer, b)
                    for a, b in ((field, code), (label, label))
                ):
                    continue
                # Use the source count as a separate control even if grouping
                # and comparison use different collations.
                cursor.execute(
                    f"SELECT (SELECT COUNT(*) FROM {quote(source)}), COUNT(*), COUNT(r.k), "
                    f"COALESCE(MAX(r.n),0), COUNT(CASE WHEN r.k IS NOT NULL AND "
                    f"(l.{quote(label)} = r.w) IS NOT TRUE THEN 1 END) "
                    f"FROM {quote(source)} l LEFT JOIN "
                    f"(SELECT {quote(code)} k, COUNT(*) n, MIN({quote(label)}) w "
                    f"FROM {quote(peer)} GROUP BY {quote(code)}) r ON l.{quote(field)} = r.k"
                )
                rows, joined, hits, peak, bad = cursor.fetchone()
                if joined != rows:
                    peak = max(2, peak)
                profiles.append((peer, Evidence(rows, hits, peak, bad)))
            result.append(Endpoint(source, code, label, field, tuple(profiles)))
    return tuple(result)


def _base(node, schema):
    if isinstance(node, exp.Table) and not node.db and not node.catalog:
        return schema.table_key(node.name)
    return None


def _facts(col, peer, sources, schema):
    """Resolve the local source, never the SQL text of an alias or a CTE."""
    if not all(isinstance(c, exp.Column) and len(c.parts) == 2 for c in (col, peer)):
        return
    norm = str.lower if schema.lower_case_table_names else str
    if norm(col.table) == norm(peer.table) or col.name.casefold() != peer.name.casefold():
        return
    source = _base(sources.get(norm(col.table)), schema)
    opposite = _base(sources.get(norm(peer.table)), schema)
    for rule in schema.endpoint_roles:
        if rule.source == source and rule.missing.casefold() == col.name.casefold():
            profiles = dict(rule.profiles)
            if isinstance(rule, FieldRule) and opposite not in profiles:
                continue
            yield rule, profiles.get(opposite), opposite


def _rank(rule, profile, peer, col):
    if isinstance(rule, FieldRule):
        mapped = col == rule.candidate.casefold() and peer in dict(rule.witnesses)
        return field_rank(True, col in rule.excluded, mapped, profile)
    return rank(True, col == rule.label.casefold(), col == rule.candidate.casefold(), profile)


def conflict(old, new, sources, schema):
    """Additional veto for a same-role edit. Existing valid SQL is untouched."""
    if not sources or not getattr(schema, "endpoint_roles", ()):
        return False
    norm = str.lower if schema.lower_case_table_names else str
    for a, b, c, d in (
        (old.left, old.right, new.left, new.right),
        (old.right, old.left, new.right, new.left),
    ):
        a, b, c, d = (x.unnest() for x in (a, b, c, d))
        if not all(isinstance(x, exp.Column) and len(x.parts) == 2 for x in (a, b, c, d)):
            continue
        if norm(a.table) != norm(c.table) or d.name.casefold() != b.name.casefold():
            continue
        if a.name.casefold() == c.name.casefold():
            continue
        for rule, profile, peer in _facts(a, b, sources, schema):
            if _rank(rule, profile, peer, c.name.casefold()) == 4:
                return True
    return False


def endpoint_sites(sql, schema):
    """Index all relevant occurrences. The weakest site determines priority."""
    if not getattr(schema, "endpoint_roles", ()):
        return {}
    # Avoid walking unrelated blocks on every failed proposal.
    text = sql.casefold()
    if not any(r.missing.casefold() in text for r in schema.endpoint_roles):
        return {}
    norm = str.lower if schema.lower_case_table_names else str
    try:
        blocks, bad = scope_sources(parse_mysql_query(sql), schema.lower_case_table_names)
    except (SqlglotError, ValueError, RecursionError):
        return {}
    if bad:
        return {}
    sites = {}
    for i, (scope, sources) in enumerate(blocks.items()):
        q = scope.expression
        if not isinstance(q, exp.Select):
            continue
        for j in q.args.get("joins") or ():
            on = j.args.get("on")
            if on is None:
                continue
            visible = join_chain(q, schema.lower_case_table_names, j)
            for eq in on.find_all(exp.EQ):
                if eq.find_ancestor(exp.Select) is not q:
                    continue
                for x, y in ((eq.left, eq.right), (eq.right, eq.left)):
                    a, b = x.unnest(), y.unnest()
                    for rule, profile, peer in _facts(a, b, sources, schema):
                        if norm(a.table) not in visible or norm(b.table) not in visible:
                            profile = None
                        sites.setdefault((i, column_key(a)), []).append((rule, profile, peer))
    return sites


def priority(sites, plan):
    evidence = sites.get((plan.block, plan.reference), ())
    if not evidence or any(plan.table != rule.source for rule, _, _ in evidence):
        return 2
    col = plan.column.casefold()
    return max(_rank(r, p, t, col) for r, p, t in evidence)


def instruction(sites, key):
    facts = sites.get(key, ())
    fields = [r for r, _, _ in facts if isinstance(r, FieldRule)]
    if not fields:
        return "Match a code to a code. Do not substitute its descriptive label."
    forbidden = sorted({c for r in fields for c in r.excluded})
    return "Keep the identifier's role. " + (
        "Do not use " + ", ".join(forbidden) + " here."
        if forbidden
        else "Use NONE in a menu if the keys identify different entities."
    )


def note(sites, plan):
    evidence = sites.get((plan.block, plan.reference), ())
    notes = []
    for rule, p, peer in evidence:
        if not isinstance(rule, FieldRule) or plan.table != rule.source:
            continue
        if plan.column.casefold() in rule.caution:
            notes.append(
                "Different key role. Choose NONE unless the question establishes this relationship"
            )
        elif plan.column.casefold() == rule.candidate.casefold() and p is not None:
            text = f"{peer}: {p.hits}/{p.rows} base rows match"
            witness = dict(rule.witnesses).get(peer)
            if p.peak > 1:
                text += f", up to {p.peak} peers per row"
            elif witness and p.hits:
                text += f", {p.hits - p.conflicts}/{p.hits} agree on {witness[0]} vs {witness[1]}"
            if not p.hits:
                text += ". No overlap in this snapshot"
            notes.append(text)
    if notes:
        return "; ".join(dict.fromkeys(notes))
    if priority(sites, plan) >= 2:
        return ""
    facts = sorted({(p.hits, p.rows, r.label) for r, p, _ in evidence if isinstance(r, Endpoint)})
    return "; ".join(
        f"{n}/{total} base rows match, at most one peer per row; {label} agrees on matched rows"
        for n, total, label in facts
    )
