import PostSQLFix
import Proofs.Gate
import Proofs.Run
import Proofs.Safety
import Proofs.ReplayProof
import Proofs.K2aProof
import Proofs.Binding.Acceptance
import Proofs.Ext.Targets
import Proofs.Contracts.Targets
import Proofs.Transport.Targets
import Proofs.ScopeCTE.Targets
import Proofs.FKBranch.Targets

/-! Author's proof workspace. Final statements of every kernel target that holds for
all environments. The statement library never imports this file. -/
set_option autoImplicit false
namespace PostSQLFix.Proofs.Final
open PostSQLFix PostSQLFix.Proofs

variable {Q Key Op Hint Obl : Type}
variable [DecidableEq Key] [DecidableEq Op]
variable (E : Env Q Key Op Hint) (S : Spec Q Key Op Obl)

theorem acceptedDecrease_holds : AcceptedDecrease E :=
  PostSQLFix.Proofs.acceptedDecrease E

theorem advanceRefines_holds : AdvanceRefines E S :=
  PostSQLFix.Proofs.advanceRefines E S

theorem stepPreserves_holds : StepPreserves E S :=
  PostSQLFix.Proofs.stepPreserves E S

theorem stepDecreases_holds : StepDecreases E S :=
  PostSQLFix.Proofs.stepDecreases E S

theorem traceBound_holds : TraceBound E S :=
  PostSQLFix.Proofs.traceBound E S

theorem runtime2_holds : Runtime2 E :=
  PostSQLFix.Proofs.runtime2 E

theorem runtime1_holds : Runtime1 E S :=
  PostSQLFix.Proofs.runtime1 E S

theorem runtime1Frame_holds {Pos Val : Type} (B : Slots Q Op Pos Val) :
    Runtime1Frame E S B :=
  PostSQLFix.Proofs.runtime1Frame E S B

theorem t1_holds : T1 E S :=
  PostSQLFix.Proofs.t1 E S

theorem t2_holds : T2 E S :=
  PostSQLFix.Proofs.t2 E S

theorem t3_holds : T3 E S :=
  PostSQLFix.Proofs.t3 E S

theorem t4_holds {Pos Val : Type} (B : Slots Q Op Pos Val) :
    T4 E S B :=
  PostSQLFix.Proofs.t4 E S B

theorem k1a_holds : K1a E S :=
  PostSQLFix.Proofs.k1a E S

theorem k1b_holds : K1b E S :=
  PostSQLFix.Proofs.k1b E S

theorem k1c_holds : K1c E :=
  PostSQLFix.Proofs.k1c E

theorem entityInterval_holds {Fault : Type} (D : FaultDomain Q Key Fault) :
    EntityInterval E S D :=
  PostSQLFix.Proofs.entityInterval E S D

theorem gateExact_holds : GateExact E S :=
  PostSQLFix.Proofs.gateExact E S

section
variable [DecidableEq Q] [DecidableEq Hint]

theorem k2a_holds : K2a E :=
  PostSQLFix.Proofs.k2a E

theorem k2b_holds : K2b E :=
  PostSQLFix.Proofs.k2b E

theorem exactReplay_holds : ExactReplay E :=
  PostSQLFix.Proofs.exactReplay E

end

end PostSQLFix.Proofs.Final

/-! Concrete fragment and extension targets. -/
namespace PostSQLFix.Proofs.Final

/-- Final acceptance target of the R1/R2 binding fragment. -/
theorem binding_acceptance : PostSQLFix.Binding.Acceptance :=
  PostSQLFix.Binding.Proofs.acceptance

/-- All twenty extension targets. -/
theorem extensions_targets : PostSQLFix.Extensions.Targets :=
  PostSQLFix.Extensions.Proofs.targets

/-- Third batch: LEFT JOIN lookup, atomic batch plans and the restricted lift. -/
theorem contracts_targets : PostSQLFix.Contracts.Targets :=
  PostSQLFix.Contracts.Proofs.targets

/-- Fourth batch: identity transport across rounds, gate agreement and no resurrection. -/
theorem transport_targets : PostSQLFix.Transport.Targets :=
  PostSQLFix.Transport.Proofs.targets

/-- Final batch: scoped name resolution, projection-only CTE chains and the recursive CTE. -/
theorem scope_cte_targets : PostSQLFix.ScopeCTE.Targets :=
  PostSQLFix.ScopeCTE.Proofs.targets

/-- Engineering FK branch: bare-column capture, ON-site cuts and disjoint block batches. -/
theorem fk_branch_targets : PostSQLFix.FKBranch.Targets :=
  PostSQLFix.FKBranch.Proofs.targets

end PostSQLFix.Proofs.Final
