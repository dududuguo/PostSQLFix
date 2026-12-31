"""Bounded, state-local MySQL rejection evidence. No permissions or SQL are installed."""

from collections import Counter
from difflib import SequenceMatcher

from sqlglot import Dialect, exp
from sqlglot.errors import SqlglotError
from sqlglot.optimizer.scope import traverse_scope

from postsqlfix.core.mysql_reference import column_key
from postsqlfix.core.sql_parser import parse_mysql_query
from postsqlfix.temporal.identity import block_label, violation_key


def _brief(text, limit):
    text = " ".join(str(text).split())
    return text if len(text) <= limit else text[: limit - 3] + "..."


def monitor_delta(old, new, retired, errors, aliases):
    """Use the gate's canonical sets for comparison, the draft's sites for display."""
    labels = {}
    for error in errors:
        raw = violation_key(error)
        key = aliases.get(raw, raw)
        ref = (error.context or {}).get("reference") or error.target
        label = f"{error.error_type} {ref}" if ref else error.message
        labels.setdefault(key, block_label(raw) + _brief(label, 80))
    text = [f"Draft violations {len(old)} -> {len(new)}"]
    remaining = 3
    for title, keys in (
        ("returned", new & retired),
        ("introduced", new - old - retired),
        ("still present", (new & old) - retired),
    ):
        items = [s for k, s in labels.items() if k in keys][:remaining]
        if items:
            text.append(title + ": " + ", ".join(items))
            remaining -= len(items)
    return ". ".join(text)


def binding_feedback(original, proposal, errors):
    """Explain a failed binding frame without granting any new edits."""
    from postsqlfix.repair.frame import _at_path, _binding_match, _binding_targets

    try:
        tree, draft = map(parse_mysql_query, (original, proposal))
        targets = _binding_targets(
            tree, [e for e in errors if not e.context.get("diagnostic_only")]
        )
        for index, scope in enumerate(traverse_scope(tree), 1):
            if not isinstance(scope.expression, exp.Select):
                continue
            seen = {}
            for col in scope.find_all(exp.Column):
                if col.find_ancestor(exp.Select) is not scope.expression:
                    continue
                node, path = col, []
                while node is not tree:
                    path.append((node.arg_key, node.index))
                    node = node.parent
                dest = _at_path(draft, reversed(path))
                label = f"Block {index}, {_brief(column_key(col), 60)}"
                if id(col) not in targets:
                    if not _binding_match(col, dest, {}):
                        return label + ": preserve this reference at its original position."
                    continue
                if not isinstance(dest, exp.Column) or dest.db or dest.catalog:
                    return label + ": use a column reference in this position."
                mode, key, owners, _ = targets[id(col)]
                names = tuple(p.name for p in dest.parts)
                if seen.setdefault(key, names) != names:
                    return label + ": use the same replacement at every marked occurrence."
                if not _binding_match(col, dest, targets):
                    if mode == "intersection":
                        return (
                            label
                            + ": this edit must satisfy every use of the reference, including its JOIN role."
                        )
                    if mode == "correlated":
                        return (
                            label
                            + ": keep the qualifier or use a listed owner with the original column."
                        )
                    if mode == "qualify" or owners:
                        return label + ": keep the column name and change only the qualifier."
                    return label + ": use a named column, never a wildcard."
    except (
        SqlglotError,
        ValueError,
        TypeError,
        AttributeError,
        KeyError,
        IndexError,
        RecursionError,
    ):
        pass
    return "Copy all clauses, aliases and expressions. Replace only the marked column references."


def _changes(original, proposal):
    if original.strip() == proposal.strip():
        return "SQL unchanged"
    dialect = Dialect.get_or_raise("mysql")
    # Use block and structural address, not a zip of columns across subqueries.
    before, after = (parse_mysql_query(s) for s in (original, proposal))
    changes = []
    scopes = list(traverse_scope(before))
    other = list(traverse_scope(after))
    if len(scopes) == len(other):
        from postsqlfix.repair.frame import _at_path

        for idx, (left, right) in enumerate(zip(scopes, other), 1):
            if not isinstance(left.expression, exp.Select) or not isinstance(
                right.expression, exp.Select
            ):
                continue
            for key, label in (
                ("where", "WHERE"),
                ("having", "HAVING"),
                ("group", "GROUP BY"),
                ("limit", "LIMIT"),
            ):
                if left.expression.args.get(key) and not right.expression.args.get(key):
                    changes.append(f"block {idx}: removed {label}")
                    if len(changes) == 4:
                        return ", ".join(changes)
            for col in left.find_all(exp.Column):
                if col.find_ancestor(exp.Select) is not left.expression:
                    continue
                path, node = [], col
                while node is not left.expression:
                    path.append((node.arg_key, node.index))
                    node = node.parent
                dest = _at_path(right.expression, reversed(path))
                if isinstance(dest, exp.Column) and column_key(col) != column_key(dest):
                    item = f"block {idx}: {column_key(col)} -> {column_key(dest)}"
                    if item not in changes:
                        changes.append(item)
                    if len(changes) == 4:
                        return ", ".join(changes)
    if before == after:
        return "same parsed query"
    # A removed menu item must not reappear as executable JOIN text.
    # Report its relationship alongside the changed column instead.
    # ON edits change the Join AST but do not introduce a new source.
    previous = Counter(j.this for j in before.find_all(exp.Join))
    joined = []
    for j in after.find_all(exp.Join):
        if previous[j.this]:
            previous[j.this] -= 1
        else:
            joined.append(j)
    if joined:
        changes.extend("joined " + j.this.alias_or_name for j in joined[:2])
        return ", ".join(changes)
    # For structural edits and changed constants give a small token window,
    # never a second full query. Bound the diff cost on generated SQL.
    a, b = (
        [s[t.start : t.end + 1] for t in dialect.tokenize(s)][:512] for s in (original, proposal)
    )
    for op, i, j, k, end in SequenceMatcher(None, a, b, autojunk=False).get_opcodes():
        if op == "equal":
            continue
        old, new = " ".join(a[i:j]), " ".join(b[k:end])
        if changes and (
            old
            and new
            and not any(ch in "'\"" for ch in old + new)
            and not any(token.isnumeric() for token in a[i:j] + b[k:end])
        ):
            continue
        changes.append(f"{_brief(old, 42) or '[insert]'} -> {_brief(new, 42) or '[deleted]'}")
        if len(changes) >= 4:
            break
    return ", ".join(changes) or "structural rewrite"


class RetryEvidence:
    def __init__(self, sql):
        self.sql = sql
        self.entries = {}
        self.rejected_sql = set()

    def reject(self, draft, details):
        self.rejected_sql.add(draft)
        try:
            delta = _changes(self.sql, draft)
        except (
            SqlglotError,
            ValueError,
            TypeError,
            IndexError,
            KeyError,
            AttributeError,
            RecursionError,
        ):
            delta = "unreadable SQL edit"
        reason = _brief(details["reason"], 130)
        if details.get("edit_hint"):
            reason = _brief(details["edit_hint"], 165) + " / " + reason
        elif details.get("monitor_delta"):
            reason += " / " + _brief(details["monitor_delta"], 225)
        elif details.get("diagnostics"):
            reason += " / " + _brief(details["diagnostics"], 115)
        key = (_brief(delta, 150), reason)
        self.entries[key] = self.entries.pop(key, 0) + 1
        if len(self.entries) > 4:
            del self.entries[next(iter(self.entries))]

    def prompt(self, latest):
        if not self.entries:
            return latest
        rows = [
            f"- {edit} | {why}" + (f" (repeated {n} times)" if n > 1 else "")
            for (edit, why), n in reversed(self.entries.items())
        ]
        return (
            "Rejected edits (latest first). Draft diagnostics apply only to that attempt. "
            "Start from the current SQL. Do not repeat a failed draft.\n"
            + "\n".join(rows)
            + (
                "\n" + latest
                if latest and not any(latest in why for _, why in self.entries)
                else ""
            )
        )
