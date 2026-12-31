# From an execution failure to a verified query

A repair session has one original SQL string and a current state. Each accepted step changes the state. Only a verified terminal state may replace the original SQL in the public result.

## 1. Establish the starting state

The public repair API accepts one `SELECT` query, optionally starting with `WITH`. It asks the executor to run the original first. Rows and an empty result both end the session immediately. A connection failure or malformed executor response cannot authorize an edit.

For a SQL failure, the analyzer reconstructs sources, visible columns, joins, projections, grouping and nested scopes. It associates diagnostics with the relevant parts of the query. Static validation alone is also available through `validate`.

## 2. Derive candidate edits

The analyzer checks properties and identifies the slots that violate them. The available actions depend on visible schema evidence, enabled dialect rules and the supported edits at that site.

| Property | Evidence used for a possible repair | Example candidate |
| --- | --- | --- |
| Binding | Visible sources and ownership of a field | Rebind a qualified reference to its visible owner |
| Type checking | A supported signature and matching engine diagnostic | Use the MySQL cast target `SIGNED` |
| Grouping | Group keys and known dependencies of projected expressions | Add a required grouping key |
| Nested aggregation | Scope, grouping and the role of the aggregate | Compute a supported outer aggregate over grouped results |

A unique supported edit can be proposed directly. Ambiguous cases may require a choice by a configured model. Missing evidence can leave the query unresolved. The implementation does not enumerate every possible SQL rewrite.

Some edits must be proposed together. The opt-in MySQL planner considers ordered combinations of typing, binding, grouping and nesting. It reanalyzes private intermediate drafts so later edits see the updated query. It submits only a complete candidate to the monitor. [A worked example](mysql.md) illustrates the dependency.

## 3. Check a proposed step

The monitor checks the proposed change against the permissions of its repair plan and reanalyzes the candidate. For an ordinary step with known violations, the number of tracked violations must strictly decrease and a previously resolved violation must not recur. The history records the identities that disappeared on accepted steps. A different, newly exposed violation may still remain after a partial step.

When the original has only an execution error, the initial static count can be zero. Such a path needs a supported runtime diagnostic and a successful execution check. The static count alone cannot justify it.

A rejected proposal consumes budget. It cannot replace the accepted state or retire a violation. If a later attempt uses feedback from the rejection, its candidate is checked again. The public API allows five proposals at the initial state and five more after each accepted transition, subject to the repair depth bound. Callers can also set a total proposal cap.

## 4. Decide what to return

A changed result requires a clean terminal state and execution evidence tied to that exact query and executor. A partial repair remains internal. Failed or interrupted attempts cannot be published as repairs. The public single-query path leaves empty results alone. The separate batch alignment helper can emit suggestions to a side file.

These checks depend on the accuracy of scope resolution, schema metadata, violation identities and the executor. They cannot establish that a join has the intended business meaning or that a query answers a natural-language question.

## Source map

| Responsibility | Starting point |
| --- | --- |
| Public entry points and statuses | [public.py](../src/postsqlfix/public.py) |
| Schema and query structure | [core/cqs.py](../src/postsqlfix/core/cqs.py) |
| Diagnostics | [validation/validator.py](../src/postsqlfix/validation/validator.py) |
| Candidate derivation | [repair/property_derivation.py](../src/postsqlfix/repair/property_derivation.py) |
| Combined MySQL plans | [repair/mysql_joint.py](../src/postsqlfix/repair/mysql_joint.py) |
| State transitions | [repair/repair_orchestrator.py](../src/postsqlfix/repair/repair_orchestrator.py) |
| Cross-round identity | [temporal/identity.py](../src/postsqlfix/temporal/identity.py) |
| Monitor | [temporal/repair_monitor.py](../src/postsqlfix/temporal/repair_monitor.py) |
| Execution evidence and final output | [repair/feedback.py](../src/postsqlfix/repair/feedback.py) and [api/validator_api.py](../src/postsqlfix/api/validator_api.py) |
