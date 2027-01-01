"""SQLite repair adapter. A value probe or a prompt never grants an edit."""

import re
from dataclasses import replace

from sqlglot import exp
from sqlglot.errors import SqlglotError

from postsqlfix.repair.dialects import Adapter, Guidance, Reference, select_reference
from postsqlfix.repair.sqlite_hints import join_instruction, reference_instruction

from .coordinated import endpoint, grouped_aggregate
from .completion import complete_lexical
from .domains import association, combined_choices, dictionary, domain_choices
from .edits import single
from .exports import grouping_choices
from .fields import (
    contextual_field,
    filter_binding,
    mentioned_binding,
    projection_options,
    visible_binding,
)
from .input import recover_body, serialized_payload, unwrap
from .joint import joint_patch, path_menu
from .keys import key_patch, provider
from .lookup import alternatives, covered_lookup
from .membership import membership_choices
from .quantified import quantified
from .recovery import recovery
from .spans import delimit_tables, spelling_patch


def catalog_choices(sql, errors, schema, config):
    if not config or not config.structural_rules.get("catalog_join_repair"):
        return ()
    rules = config.structural_rules
    choice = quantified(sql, errors, schema, rules, offer=True)
    if choice and choice.action == "count_choice":
        direct = joint_patch(sql, errors, schema, rules)
        if direct and direct.action == "joint_path":
            return (direct, choice)
    menu = path_menu(sql, errors, schema, rules) or alternatives(sql, errors, schema, rules)
    if menu:
        return menu + association(sql, errors, schema, rules)
    if choice and choice.action == "alternate_key":
        return (choice,)
    return (
        domain_choices(sql, errors, schema, rules)
        or association(sql, errors, schema, rules)
        or dictionary(sql, errors, schema, rules)
        or membership_choices(sql, errors, schema, rules)
        or combined_choices(sql, errors, schema, config)
        or grouping_choices(sql, errors, schema, rules)
    )


def catalog_patch(sql, errors, schema, config, *, candidate=None, include_menu=True):
    if not config:
        return None
    local = spelling_patch(sql, errors, config, schema)
    if local and config.structural_rules.get("catalog_join_repair"):
        return complete_lexical(local, errors, schema, config)
    if local or not config.structural_rules.get("catalog_join_repair"):
        return local
    local = key_patch(sql, errors, schema)
    if not local and config.structural_rules.get("shared_key_repair"):
        local = endpoint(sql, errors, schema, config.structural_rules)
    if not local:
        local = quantified(sql, errors, schema, config.structural_rules)
    if not local:
        local = joint_patch(sql, errors, schema, config.structural_rules)
        if local and local.action == "joint_path":
            offered = quantified(sql, errors, schema, config.structural_rules, offer=True)
            if offered and offered.action == "count_choice":
                return next((p for p in (local, offered) if p.sql == candidate), None)
    if local or candidate is None:
        return local
    if len(errors) == 1 and errors[0].error_type == "COLUMN_NOT_FOUND_NEEDS_JOIN":
        exact = contextual_field(
            sql, errors, schema, "", config.structural_rules, candidate=candidate
        )
        if exact:
            return exact
    if not include_menu:
        return None
    return next(
        (p for p in catalog_choices(sql, errors, schema, config) if p.sql == candidate), None
    )


def _describe(sql, plans, question):
    """Explain which existing role supplies each alternative extension."""
    plain = [(p, "") for p in plans]
    try:
        old = single(sql)
        if len(plans) < 2 or not isinstance(old, exp.Select):
            return plain
        tables = {t.alias_or_name.casefold(): t.name for t in old.find_all(exp.Table)}
        if plans[0].action == "shared_key":
            raw = list(old.find_all(exp.Column))
            options = []
            for plan in plans:
                refs = single(plan.sql).find_all(exp.Column)
                changes = [b for a, b in zip(raw, refs) if a != b]
                if len(changes) != 1 or not changes[0].table:
                    return plain
                c = changes[0]
                options.append((plan, f" via {tables[c.table.casefold()]}.{c.name} ({c.table})"))
            return options
        if not old.args.get("distinct"):
            return plain
        ranked = []
        for p in plans:
            tree = single(p.sql)
            joins = [
                j
                for j in tree.args.get("joins", ())
                if j.this.alias_or_name.casefold() not in tables
            ]
            if not joins:
                return plain
            on = joins[0].args.get("on")
            if not isinstance(on, exp.EQ):
                return plain
            role = tables.get(on.left.table.casefold())
            if not role:
                return plain
            hint = " via " + " -> ".join([role, *(j.this.name for j in joins)])
            named = re.search(r"(?i)\b" + re.escape(role) + r"s?\b", question or "")
            ranked.append((p, hint, bool(named)))
        return [(p, h) for p, h, _ in sorted(ranked, key=lambda x: not x[2])]
    except (SqlglotError, ValueError, KeyError, IndexError, RecursionError):
        return plain


class SQLiteAdapter(Adapter):
    def unwrap(self, raw):
        if self.config and self.config.structural_rules.get("recover_sql_envelope"):
            body = serialized_payload(raw)
            if body:
                return body
        return unwrap(raw)

    def recover(self, raw):
        enabled = self.config and self.config.structural_rules.get("recover_sql_envelope")
        return recover_body(raw, extended=enabled) if "```" in raw else None

    def align_spelling(self, sql, executor, validator):
        from .text_values import align_spelling

        limit = self.config.structural_rules.get("alignment_text_limit")
        if type(limit) is int and 0 < limit <= 256:
            return align_spelling(sql, executor, validator, limit)
        return None

    def frame_source(self, sql, schema):
        words = self.config.native_rules.get("reserved_table_names", ()) if self.config else ()
        return delimit_tables(sql, schema, words)

    def requires_reference(self, errors):
        active = [
            e
            for e in errors
            if e.error_type != "DIVISION_BY_ZERO_RISK" and not e.context.get("diagnostic_only")
        ]
        return bool(active) and all(e.context.get("sqlite_token") for e in active)

    def propose(self, context, executor):
        if not self.config:
            return None
        sql = context.current_sql
        errors = context.validation_errors
        schema = context.schema
        rules = self.config.structural_rules
        if (
            rules.get("quote_reserved_sources")
            and any(e.context.get("sqlite_token") == "source" for e in errors)
            and any(
                not e.context.get("sqlite_token") and e.error_type != "DIVISION_BY_ZERO_RISK"
                for e in errors
            )
        ):
            # A diagnosed binding and lexical quoting can close in one
            # candidate. The monitor reconstructs the quoting independently.
            others = [e for e in errors if e.context.get("sqlite_token") != "source"]
            errors = others or errors
        local = catalog_patch(sql, errors, schema, self.config)
        if not local:
            local = recovery(sql, errors, schema, rules, context.query)
        if not local and rules.get("propose_grouped_aggregate"):
            local = grouped_aggregate(sql, errors, schema)
        if not local and rules.get("unique_filter_binding"):
            local = filter_binding(sql, errors, schema, executor, joined=rules.get("joined_value"))
        if not local and (rules.get("literal_evidence") or rules.get("entity_labels")):
            local = contextual_field(sql, errors, schema, context.query, rules)
        if not local and rules.get("visible_binding"):
            local = visible_binding(sql, errors, schema)
        if not local and rules.get("mentioned_binding"):
            local = mentioned_binding(sql, errors, schema, context.query)
        if (
            not local
            and rules.get("single_witness_plan")
            and any(
                ("on", None) in addr for e in errors for addr, _ in e.context.get("edit_sites", ())
            )
        ):
            options = catalog_choices(sql, errors, schema, self.config)
            if (
                len(options) == 1
                and options[0].action == "tuple_membership"
                and options[0].replacement == "single"
            ):
                local = options[0]
        if (
            not local
            and rules.get("lookup_evidence")
            and len(errors) == 1
            and errors[0].error_type in {"COLUMN_NOT_FOUND", "COLUMN_NOT_FOUND_NEEDS_JOIN"}
        ):
            local = covered_lookup(catalog_choices(sql, errors, schema, self.config), executor)
        if not local and rules.get("propose_unique_provider"):
            local = provider(sql, errors, schema)
        if local and local.action in {"value_binding", "visible_provider", "mentioned_field"}:
            local = replace(local, sql=self.frame_source(local.sql, schema))
        return local

    def reference(self, sql, errors, schema, candidate, *, question="", terminal=True, adding=False):
        plan = catalog_patch(sql, errors, schema, self.config, candidate=candidate, include_menu=False)
        if not plan and self.config:
            plan = recovery(sql, errors, schema, self.config.structural_rules, question)

        def menu():
            # Rebuild the same menu from this state. The prompt, option
            # number and rejected drafts cannot issue a grant.
            for item in catalog_choices(sql, errors, schema, self.config):
                yield self._reference(item, errors)

        return select_reference(
            sql, candidate, (self._reference(plan, errors),) if plan else (), menu(),
            terminal=terminal,
            exclusive=self.requires_reference(errors) or any(
                e.error_type == "PARSE_ERROR" for e in errors
            ),
            adding=adding,
        )

    @staticmethod
    def _reference(plan, errors):
        spelling = plan.action == "sqlite_spelling"
        lexical = (spelling or plan.action == "literal_hole") and any(
            e.error_type == "PARSE_ERROR" for e in errors
        )
        return Reference(
            sql=plan.sql,
            source=plan.source,
            sources=plan.action
            in {
                "fk_bridge",
                "joint_path",
                "key_source",
                "output_lookup",
                "linked_sort",
                "alternate_key",
                "count_witness",
                "count_choice",
                "key_image",
                "filter_lookups",
                "membership",
                "dictionary",
                "tuple_membership",
                "cte_lookup",
                "linked_predicate",
                "paired_bounds",
                "group_lookup",
            },
            syntax=lexical,
            missing_source=plan.action in {"key_source", "dictionary"},
            intermediate=spelling and not lexical,
        )

    def guidance(self, context, errors, catalog, strategy, retry, *, specialized, nested):
        if specialized:
            return Guidance()
        sql, schema = context.current_sql, context.schema
        routes = catalog_choices(sql, errors, schema, self.config)
        if routes:
            described = _describe(sql, routes, context.query)
            if routes[-1].action == "count_choice":
                guide = (
                    "Choose the unit of counting. A JOIN counts matching records, "
                    "including repeated matches. EXISTS counts each original row once "
                    "if it has one or more matches. Neither option invents a DISTINCT key."
                )
            elif routes[0].action == "shared_key":
                guide = (
                    "Several tables already joined in this query carry the requested key. "
                    "Which table owns the attribute used to filter or group the result? "
                    "The entity being counted may differ from the entity whose attribute is tested. "
                    "Each option keeps all existing tables and the other equality operand."
                )
            elif routes[-1].action == "membership":
                guide = (
                    (
                        f"The only proposed relationship is membership through {routes[-1].reference}. "
                        if len(routes) == 1
                        else f"Option {len(routes)} tests membership through {routes[-1].reference}. "
                    )
                    + "It counts each pair once across all numbered roles. A member can belong "
                    "to multiple groups. Choose it only if an observed association answers "
                    "the question. It cannot establish an intrinsic attribute."
                )
            elif routes[0].action == "grouped_fk_label":
                guide = (
                    "Which role connects the grouped rows to the outer table? "
                    "Use the foreign key for the action described in the question. "
                    "Each option preserves the exported column label and all filters."
                )
            elif routes[0].action in ("paired_bounds", "group_lookup"):
                guide = (
                    "Check both the key and the fields supplied by the related table. "
                    "The lookup can match at most one row per original row. "
                    "Keep the exact bounds, group and aggregate from the request."
                )
            elif routes[0].action == "linked_predicate":
                guide = (
                    "The broken JOIN needs a bridge and the filter column is missing. "
                    "Check which participant actually has the requested field. "
                    "The proposed edit preserves the filter operator and literal."
                )
            elif routes[0].action == "tuple_membership":
                guide = (
                    "Choose the relationship that supplies the missing JOIN column. "
                    "Each IN test checks the required keys together on one row. "
                    "A matching pair counts once even if there are several witnesses. "
                    "A LEFT JOIN keeps unmatched rows."
                )
            elif routes[0].action == "dictionary":
                guide = (
                    "The referenced table is missing. The existing source stores these values "
                    "directly. Check whether projecting them under the missing table's column "
                    "names supplies the intended lookup. The original filter and JOIN stay in place."
                )
            elif routes[0].action == "key_image":
                guide = (
                    "The missing key is exported through a table with a unique key. "
                    "The original ON stays in place. Check whether the shared grouping "
                    "field expresses the relationship asked for. Members of the same "
                    "group can have different attributes."
                )
            elif routes[0].action == "domain_endpoint":
                guide = (
                    "Check the replacement key. A declared foreign key elsewhere in "
                    "the catalog uses that spelling for this unique target column. "
                    "The other operand and all filters stay unchanged."
                )
            elif routes[0].action == "filter_lookups":
                guide = (
                    "The requested filters are available via shared primary key names. "
                    "Each lookup has at most one match per source row. "
                    "Check that the keys refer to the requested entities."
                )
            elif routes[0].action == "linked_sort":
                guide = "Choose the output and ordering fields named in the question. Check units."
            elif routes[0].action == "alternate_key":
                guide = (
                    "Check the key mapping. Resolve the missing id by looking up "
                    "the unique alternate key on the same destination table."
                )
            elif routes[0].action == "output_lookup":
                guide = (
                    "The missing field has one catalog owner reachable by a shared key. "
                    "Check that this owner supplies the requested field. "
                    "A LEFT JOIN preserves unmatched rows."
                )
            else:
                guide = (
                    "Select the JOIN path that expresses the relationship in the question. "
                    "Check both endpoints and what the intermediate tables represent. "
                    "For a list of distinct items, follow the relationships of the requested entity. "
                    "Matching an attribute shared by unrelated rows can change counts."
                )
            prompt = (
                f"{guide} "
                "Return only Option N (the number of your chosen query) or give up.\n"
                f"Question: {context.query}\nOriginal SQL: {sql}\n"
                + "\n".join(
                    (f"Path{hint}\n" if hint else "") + f"Option {i}: {p.sql}"
                    for i, (p, hint) in enumerate(described, 1)
                )
            )
            return Guidance(prompt=prompt, choices=tuple(p for p, _ in described))
        if self.config and self.config.structural_rules.get("projection_menu"):
            choices = projection_options(
                sql, errors, schema, defer_if_named=context.query if not retry else ""
            )
            if choices:
                prompt = (
                    f"Question: {context.query}\nOriginal SQL: {sql}\n"
                    f"The projected field {choices[0].reference} is missing. "
                    "Select its replacement from this role. If asked to identify an entity "
                    "and there is no descriptive label, prefer its primary key. "
                    "Keep every JOIN and filter. Return only Option N, or give up.\n"
                    + "\n".join(f"Option {i}: {p.replacement}" for i, p in enumerate(choices, 1))
                )
                return Guidance(prompt=prompt, choices=choices)
        intro = f"Question: {context.query}\n{strategy}\nCurrent SQLite query:\n{sql}\n"
        if retry < 2:
            joins = join_instruction(sql, errors, schema)
            if joins:
                return Guidance(
                    prompt=intro
                    + joins
                    + "\nReturn the complete corrected SQL only or give up if no option fits."
                )
        if not errors or nested or errors[0].error_type != "COLUMN_NOT_FOUND_NEEDS_JOIN":
            return Guidance()
        focus = errors[0]
        if retry >= 2:
            return Guidance(prompt=f"Catalog:\n{catalog}\n" + intro + reference_instruction(focus))
        paths = "\n".join(dict.fromkeys(focus.candidates or []))
        return Guidance(
            diagnostics=focus.message + "\nCandidate paths (use visible aliases):\n" + paths,
            instructions="""
Fix the reported column in its SELECT block. Use the schema and question to choose
the source. Add only the needed JOINs, using existing aliases. If a JOIN key is
invalid, replace that link with a path connecting both tables. Keep valid JOIN
conditions, filters, projections, grouping and sorting. Do not invent columns.
""",
        )
