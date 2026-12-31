"""Project finite property witnesses without mixing alternative plans.

The analyzer supplies observations, each use supplies acceptable values and
the edit contract supplies permission. No SQL string or candidate cap enters
this step.
"""


def domains(read, requirements, permitted):
    """Return ordered alternatives only for failed slots.

    Missing key = satisfied. Empty tuple = failed and no allowed value.
    Different sites may be repaired independently only when the SQL contract
    allows that. Choices spanning several slots still require a shared plan.
    """
    common = {}
    for slot, values in requirements:
        if slot not in common:
            common[slot] = dict.fromkeys(values)
        else:
            available = set(values)
            common[slot] = {v: None for v in common[slot] if v in available}
    return {
        slot: tuple(v for v in values if permitted(slot, v))
        for slot, values in common.items()
        if read(slot) not in values
    }


def signature_rows(source, accepted, templates, casts):
    """Signatures are (operation, type, (left, right)).

    Templates are (renderer ID, operation, (left, right)). They change the
    surrounding arguments as a unit. The distinguished operand stays in place.
    """
    op, ty, rest = source
    if source in accepted:
        return ()
    rows = []
    for template in (None, *templates):
        fn, args = template[1:] if template is not None else (op, rest)
        for target, arg, others in accepted:
            if (fn, args) == (target, others) and (arg == ty or arg in casts):
                rows.append((template, arg))
    return tuple(rows)


def sole(rows):
    """Authorize one distinct resolution, even if the catalog repeats it."""
    return rows[0] if rows and all(r == rows[0] for r in rows) else None


def lift_names(sources, keys, free, pool):
    """Choose fresh names on resolved (source, column) identities.

    The caller excludes surrounding aliases and supplies normalized names.
    Refuse to change group granularity just to expose a free scalar read.
    """
    if not free <= keys:
        return ()
    labels = {name for _, name in free}
    return tuple(
        (table, value)
        for table, value in pool
        if table and value and table not in sources and value not in labels
    )


# The agenda orders private edits, never public commits.
AGENDA = ("typing", "binding", "grouping", "nesting")


def joint_options(source, step, clean):
    """Enumerate the 11 ordered subsequences with at least two families.

    A failed guard kills only that branch. Even a nondecreasing prefix can
    be necessary to expose a later repair. No prefix is sent to the engine.
    """
    paths = [((), source)]
    for family in AGENDA:
        extensions = []
        for script, state in paths:
            after = step(state, family)
            if after is not None:
                extensions.append((script + (family,), after))
        paths.extend(extensions)
    return tuple((script, q) for script, q in paths if len(script) >= 2 and clean(q))


def blocked(before, previews):
    """An isolated clean draft always gets priority, even before execution."""
    return all(
        count >= before or (count > 0 and terminal_only) for count, terminal_only in previews
    )
