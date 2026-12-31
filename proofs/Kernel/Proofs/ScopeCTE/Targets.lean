import ScopeCTE
import Proofs.ScopeCTE.Scope
import Proofs.ScopeCTE.Exports
import Proofs.ScopeCTE.Recursive
import Proofs.ScopeCTE.RecursiveExamples

/-! # Proof of `PostSQLFix.ScopeCTE.Targets` -/

set_option autoImplicit false

namespace PostSQLFix.ScopeCTE.Proofs

theorem recursiveTargets : Recursive.Targets :=
  ⟨Recursive.Proofs.shapeExact, Recursive.Proofs.detection, Recursive.Proofs.candidateExact,
    Recursive.Proofs.preservation, Recursive.Proofs.gateExact, Recursive.Proofs.exactCommit,
    Recursive.Proofs.pathFrame, Recursive.ExamplesProof.examples⟩

theorem targets : PostSQLFix.ScopeCTE.Targets :=
  ⟨Scope.Proofs.targets, Exports.Proofs.targets, recursiveTargets⟩

end PostSQLFix.ScopeCTE.Proofs
