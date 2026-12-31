import FKBranchTargets
import Proofs.FKBranch.Bare
import Proofs.FKBranch.On
import Proofs.FKBranch.Batch
import Proofs.FKBranch.Witnesses

/-! # Proof of `PostSQLFix.FKBranch.Targets` -/

set_option autoImplicit false

namespace PostSQLFix.FKBranch.Proofs

theorem targets : PostSQLFix.FKBranch.Targets :=
  ⟨BareProofs.bareLocal, BareProofs.bareUnaffected, BareProofs.bareCapture,
    OnProofs.onCut, OnProofs.onFresh, OnProofs.onExact, BareProofs.innerWins,
    BatchProofs.independent, BatchProofs.confluence, BatchProofs.frame,
    BatchProofs.exactCandidate, BatchProofs.prefixGrant, WitnessProofs.witnesses⟩

end PostSQLFix.FKBranch.Proofs
