# Repair loop

1. **Run the input.** Return executable SQL unchanged. Stop on connection failures.
2. **Analyze the failure.** Resolve names in each query block and check the dialect rules against the schema.
3. **Plan the edits.** Use a direct fix when the evidence identifies one. A configured model can choose between alternatives.
4. **Check the proposal.** Reanalyze the SQL, check edit permissions, and compare violations with the accepted history.
5. **Run the result.** Return a changed query only after it passes validation and executes successfully.

## Repair plans

| Property | Evidence used for a possible repair | Example candidate |
| --- | --- | --- |
| Binding | Visible sources and ownership of a field | Rebind a qualified reference to its visible owner |
| Type checking | A supported signature and matching engine diagnostic | Use the MySQL cast target `SIGNED` |
| Grouping | Group keys and known dependencies of projected expressions | Add a required grouping key |
| Nested aggregation | Scope, grouping and the role of the aggregate | Compute a supported outer aggregate over grouped results |

Some repairs require several edits together. In the [MySQL example](mysql.md), correcting the column reference determines which column belongs in `GROUP BY`. The monitor checks the complete proposal.

## Accepted steps

For a query with tracked violations, a step must reduce their count without reviving a resolved violation. A newly exposed violation can remain for the next step. An execution-only failure requires a supported diagnostic and a successful execution check.

A rejection spends one attempt and leaves the current SQL and history unchanged. Only an accepted step starts a fresh budget. If the repair stops partway through, the caller gets the original SQL.

[API and budgets](integration.md#repair-results) · [Lean guarantees](../proofs/README.md#top-level-theorem)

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
