"""Dialect-specific reconstruction is separate from monitor admission."""

import re
from dataclasses import dataclass


@dataclass(frozen=True)
class Reference:
    """An exact source-derived edit. None of these flags bypasses the monitor."""

    sql: str
    source: str
    sources: bool = False
    syntax: bool = False
    missing_source: bool = False
    intermediate: bool = False


def select_reference(source, candidate, primary, menu, *, terminal, exclusive, adding):
    """Witness.selectGrant: match a whole reconstruction, never merge its rights."""
    def matches(grant):
        return (
            grant.source == source
            and grant.sql == candidate
            and (terminal or grant.intermediate)
            and (not adding or grant.sources)
        )

    for grant in primary:
        if matches(grant):
            return grant
    if exclusive or not terminal:
        return None
    return next((g for g in menu if not g.intermediate and matches(g)), None)


@dataclass(frozen=True)
class Guidance:
    prompt: str = ""
    diagnostics: str = ""
    instructions: str = ""
    choices: tuple = ()

    def interpret(self, answer, key):
        if (
            not self.choices
            or not isinstance(answer, str)
            or answer.strip().lower() in {"give up", "give up."}
        ):
            return answer
        # Parse a selector only in a turn with a real menu. Extra text
        # must itself be the chosen statement; it cannot grant any edits.
        selection = re.fullmatch(r"(?is)option\s+([1-9][0-9]?)(?:\s*:\s*(.+))?", answer.strip())
        if selection:
            index = int(selection[1]) - 1
            if index >= len(self.choices):
                return None
            sql = self.choices[index].sql
            return sql if selection[2] is None or key(sql) == key(selection[2]) else None
        # Unrecognized drafts retain the ordinary checks, without receiving
        # the permissions of any menu item.
        actual = key(answer)
        return next((p.sql for p in self.choices if key(p.sql) == actual), answer)


class Adapter:
    """Default: preserve original input; no proposal or extra authority."""

    def __init__(self, config):
        self.config = config

    def unwrap(self, raw):
        return raw

    def frame_source(self, sql, schema):
        return sql

    def recover(self, raw):
        return None

    def align_spelling(self, sql, executor, validator):
        return None

    def propose(self, context, executor):
        return None

    def reference(self, sql, errors, schema, candidate, *, question="", terminal=True, adding=False):
        return None

    def requires_reference(self, errors):
        """Does this diagnosis admit only an independently reconstructed plan?"""
        return False

    def guidance(self, context, errors, catalog, strategy, retry, *, specialized, nested):
        return Guidance()


def adapter_for(dialect, config):
    # Code chooses the registry. A schema or a configuration file cannot
    # install a handler or change the active language.
    if config is not None and getattr(config, "sqlglot_dialect", None) != dialect:
        return Adapter(None)
    if dialect == "sqlite":
        from .sqlite import SQLiteAdapter

        return SQLiteAdapter(config)
    return Adapter(config)
