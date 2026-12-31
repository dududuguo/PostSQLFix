# Repair models and proofs

## Top-level theorem

[`PostSQLFix.guarantees`](Integration/PostSQLFixGuarantees.lean#L34) connects the monitor, schema, SQL representation and database receipts. The development contains 428 Lean modules in 12 layers.

```lean
import PostSQLFixGuarantees

#check PostSQLFix.guarantees.refinement
#check PostSQLFix.guarantees.sqlite.general
#check PostSQLFix.guarantees.mysql.general
#check PostSQLFix.guarantees.sqlite.trees
#check PostSQLFix.guarantees.mysql.trees
```

For SQLite and MySQL, the monitor and the [acceptance policy](Integration/StructuralRefinement.lean#L219) agree on the first valid repair in proposal order.

```lean
∀ offers sql, run s reader job rules checks dialect log offers = some sql ↔
              AC.Accept (task job) (policy s reader job rules dialect log) offers sql
```

| Proof | Result |
| --- | --- |
| [SQL representation](Integration/ASTFrame.lean) | Each changed position in the output tree has a [witness](Integration/StructuralRefinement.lean#L265) in a committed plan. |
| [Schema](Integration/StructuralRefinement.lean#L74) | More metadata can refine diagnostics. Edit permissions come from the base schema. |
| [Kernel](Integration/KernelRefinement.lean#L255) | The kernel replays every attempt through publication with the same history and budget. |
| [Publication](Integration/StructuralRefinement.lean#L298) | The final SQL matches the checked tree and the execution record for that attempt. |

The general theorem assumes [local rule laws](Acceptance/Composition.lean) and a parser that agrees with its syntax relation. The tree instances prove these for indexed edits and [parse records](Integration/StructuralRefinement.lean#L21). The model takes tree extraction, schema facts, rule declarations and database observations as inputs.

[SQL examples](Integration/RefinementExamples.lean) · [CTEs and derived tables](Integration/StructuralExamples.lean) · [SELECT parser](Integration/SQLRepresentation.lean)

## Check the proofs

Install Elan, Git and Python 3.12. The kernel pins Mathlib and its dependencies in [the manifest](Kernel/lake-manifest.json). The first build needs network access to fetch missing dependencies. From the repository root, run

```sh
cd proofs/Kernel
lake exe cache get
cd ../..
python proofs/check.py
```

The cache step is optional. Use Lean 4.29.1 as pinned by the two Lake projects. The checker builds both projects, runs the kernel tests and compiles the other layers in import order. It checks the type of `PostSQLFix.guarantees` and audits every theorem, including private and generated helpers. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`.

For a smaller machine, use `python proofs/check.py --jobs 2`. To keep objects and logs, add `--output` followed by the path to a new directory outside the source tree. Otherwise the additional layers build in a temporary directory. The Python package does not need Lean.

## Dialect acceptance

[`sqlite_accept` and `mysql_accept`](Dialects/DialectAcceptance.lean) specialize [`AC.Accept`](Acceptance/AC.lean) for any ordered proposal stream under the rule and adapter contracts. Each job uses its own receipt log. A terminal step must match the charged attempt and exact SQL text. A rejected receipt consumes an attempt and leaves the previous query and history in place.

| Theorem | Additional evidence for the final SQL |
| --- | --- |
| `sqlite_accept` | The [cursor trace](Dialects/SQLiteReceipt.lean) consists of zero or more `SQLITE_ROW` events followed by exactly one `SQLITE_DONE`. |
| `mysql_accept` | The [MySQL 8 model](Dialects/MySQLReceipt.lean) parses one query in its supported fragment and the server finishes fetching it. For SQL containing `GROUP_CONCAT`, the number of warning codes matches the reported count and the list excludes 1260. |

The Lean [MySQL parser](Dialects/MySQL/Parser.lean) checks the modeled grammar. The Python implementation uses SQLGlot and a database executor. The [diagnostic proofs](Dialects/MySQLDiagnostics.lean) cover nonempty projections and the evidence needed to report a missing function.

[`SchemaDefaults`](Dialects/SchemaDefaults.lean) models the distinction between schema facts and session settings. It proves that incomplete metadata preserves the offline fallback and that a complete snapshot yields the same checks as the explicit catalog. The `lookup_leak` example shows why grouping evidence must stay separate from JOIN permissions.

### SQLite execution test

The optional [native test](../examples/CheckSQLite.lean) uses Brenno Rodrigues's [sqlite-lean](https://github.com/BRonen/sqlite-lean/tree/5b9091e8a3b6043f0f5b5d15f63c3ba6ed5dd547) bindings to record actual [SQLite step results](https://www.sqlite.org/c3ref/step.html). It checks an empty result, two rows, division by zero, a preparation failure and an error after the first row. The proof checker works independently of the native library.

```sh
git clone https://github.com/BRonen/sqlite-lean.git ../sqlite-lean
python proofs/check_sqlite.py ../sqlite-lean
```

The script builds the pinned revision in a temporary directory with Lean 4.29.1. Set `CC` to the C compiler if needed. On Windows use MinGW GCC.

## How the layers fit together

| Layer | Files | Question and starting point |
| --- | ---: | --- |
| [Kernel](Kernel/Proofs.lean) | 64 | How do progress, preservation, history and bounded retries constrain a trace? |
| [Acceptance](Acceptance/Answer.lean) | 64 | When does the monitor agree with an independent specification of the ordered proposals? |
| [Representation](Representation/FidelityAnswer.lean) | 38 | How are identities, ledgers and execution records represented? See the [bridge](Representation/Solution.lean). |
| [PropertyDerivation](PropertyDerivation/PropertyDerivation.lean) | 12 | Which replacements follow from a goal in the finite property language? |
| [OperatorContracts](OperatorContracts/Submission.lean) | 45 | What edits does the available [evidence](OperatorContracts/EvidenceAnswer.lean) authorize? |
| [PlanSynthesis](PlanSynthesis/PlanRealization.lean) | 14 | When can a set of edits be realized as an ordered, legal plan? |
| [Search](Search/SearchAnswer.lean) | 30 | Which prefixes can be pruned, and how are failed attempts charged? |
| [Reachability](Reachability/Repairability.lean) | 8 | Is a verified terminal query reachable from a given state with the remaining budget? |
| [Dialects](Dialects/DialectAcceptance.lean) | 39 | How do [MySQL grouping](Dialects/GroupDependencies.lean), [SQLite warnings](Dialects/SQLiteRisk.lean) and dialect-specific receipts affect validation and acceptance? |
| [Engineering](Engineering/EngineeringLoop.lean) | 95 | How do specific scheduling, binding, JOIN and publication decisions behave in the models? |
| [ModelChecking](ModelChecking/ModelMain.lean) | 8 | Can finite examples expose disagreements between the checker and its reference model? |
| [Integration](Integration/PostSQLFixGuarantees.lean) | 11 | Which committed edits explain the published SQL, and can the kernel replay them? |

For example, a missing column may require adding a source and rebinding a reference. Derivation identifies possible edits. The plan model checks whether an order is legal and whether earlier obligations survive later edits. Search charges rejected proposals to the correct state. The monitor still needs a successful receipt for the exact final query.

Plan completeness is conditional. In [PlanRealization](PlanSynthesis/PlanRealization.lean), `Covers` requires the generator to include each authorized successor in the chosen finite domain. `Justified` requires evidence that the dependency constraints are necessary. The theorem does not establish those assumptions for every production candidate generator.

## Explicit state checks

The checker explores nine reference models up to depth 21 and runs eight deliberately faulty variants up to depth 6. A mutation must produce a counterexample at the expected shortest depth and replay successfully. `CLOSED` means the model has no remaining frontier. `BOUNDED` means deeper states may remain. A failed check reports a path of actions. These are synthetic transitions, not benchmark queries.

The search layer uses the corrected 192-goal specification. Its proofs retain counterexamples to three earlier formulations involving implication and equivalence. The [scope check](Representation/CheckGoalScope.lean) inspects the elaborated goal types for both the search and representation suites.

### Reference run

| Model | Depth reached | States | Transitions | Remaining frontier |
| --- | ---: | ---: | ---: | ---: |
| Ordered plans | 21 | 61 | 6,960 | 3 |
| Compact plans | 10 | 401 | 48,024 | 0 |
| Binding, empty result (each) | 21 | 1,133 | 13,596 | 0 |
| Infrastructure failure, mismatched SQL, stale snapshot (each) | 21 | 906 | 10,872 | 0 |
| Retry | 21 | 1,132 | 13,584 | 0 |
| Executable original | 1 | 1 | 12 | 0 |

The ordered plan model keeps the full edit prefix. Repeated redirects can extend it further, so its row reports a bounded check. The compact model merges equivalent obligations in its finite domain. Its [equivalence result](ModelChecking/Compact.lean) concerns that representation. Closure of the compact model does not imply that every SQL repair path has been explored.

All eight faulty variants produced replayable counterexamples. For example, forgetting an earlier edit's preservation condition was detected after three actions. The retry-budget mutation was detected after six actions. The checker stores the paths in `explore-mutations.log` when given `--output`.

## What to read

| Question | Start here |
| --- | --- |
| When may the state advance, and how does the history change? | [Kernel definitions](Kernel/PostSQLFix/Kernel.lean) and [final theorems](Kernel/Proofs.lean) |
| Which concrete edits are covered? | [Column binding](Kernel/Binding.lean), [lookup, batch and lift](Kernel/Contracts.lean), [foreign-key branches](Kernel/FKBranchTargets.lean) |
| When can references retain their identity across scopes? | [Transport](Kernel/Transport.lean), [scope and CTEs](Kernel/ScopeCTE.lean), [identity proofs](Acceptance/IdentityAnswer.lean) |
| How do modeled diagnostics and execution receipts reach the gate? | [Adapter statements](Acceptance/Adapter.lean) and [proofs](Acceptance/AdapterAnswer.lean) |
| How can multiple authorized edits compose? | [Composition](Acceptance/Composition.lean), [abstract acceptance](Acceptance/Kernel.lean) and [aggregate proof](Acceptance/Answer.lean) |

The general results quantify over environments and contracts. Their hypotheses matter. For example, a guarantee about violation history depends on how reports are mapped to stable identities. The binding and mixed-rule examples instantiate specific fragments. The library does not prove complete SQL semantics, arbitrary SQL equivalence, search completeness for an unrestricted model, or correspondence of the entire Python implementation with Lean.
