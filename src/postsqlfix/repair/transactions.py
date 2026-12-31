"""Executable specialization of Suite.Transactions and Suite.Splice.

Cells are immutable, None is absence. SQL NULL is an ordinary AST node.
The caller derives the book from the committed state, never from a draft.
"""

from dataclasses import dataclass
from itertools import combinations


@dataclass(frozen=True)
class Write:
    pos: tuple
    old: object
    new: object


@dataclass(frozen=True)
class Operation:
    family: str
    reads: tuple
    writes: tuple


def delta(source, target):
    return tuple(
        Write(p, source.get(p), target.get(p))
        for p in dict.fromkeys((*source, *target))
        if source.get(p) != target.get(p)
    )


def net(source, drafts):
    # Suite.Splice.minimal: the final difference is unique up to permutation.
    # Do not union writes, trust intermediate grants or commit intermediate SQL.
    return delta(source, drafts[-1]) if drafts else ()


def patch(source, writes):
    seen = set()
    result = source.copy()
    for w in writes:
        if w.pos in seen or source.get(w.pos) != w.old or w.old == w.new:
            return None
        seen.add(w.pos)
        if w.new is None:
            result.pop(w.pos)
        else:
            result[w.pos] = w.new
    return result


def _supported(source, op):
    return (
        bool(op.writes)
        and all(source.get(p) == v for p, v in op.reads)
        and len({w.pos for w in op.writes}) == len(op.writes)
        and all(source.get(w.pos) == w.old and w.old != w.new for w in op.writes)
    )


def _compatible(ops):
    read, written = set(), set()
    for op in ops:
        rs = {p for p, _ in op.reads}
        ws = {w.pos for w in op.writes}
        if not (written.isdisjoint(rs) and read.isdisjoint(ws) and written.isdisjoint(ws)):
            return False
        read.update(rs)
        written.update(ws)
    return True


def assemble(source, book, ops):
    if not ops or not _compatible(ops):
        return None
    if any(op not in book or not _supported(source, op) for op in ops):
        return None
    return patch(source, (w for op in ops for w in op.writes))


def extract(source, draft, book):
    """Unique maximum by written sites, including all writes of each operator."""
    options = tuple(
        op
        for op in book
        if _supported(source, op) and all(draft.get(w.pos) == w.new for w in op.writes)
    )
    if not options:
        return None
    if _compatible(options):
        return options
    # Exponential reference search is only needed on conflicts. Abstain on
    # oversized conflicting menus instead of truncating and inventing uniqueness.
    if len(options) > 12:
        return None
    best, score = None, 0
    for size in range(1, len(options) + 1):
        for group in combinations(options, size):
            weight = sum(len(op.writes) for op in group)
            if weight >= score and _compatible(group):
                best = group if weight > score else None
                score = weight
    return best
