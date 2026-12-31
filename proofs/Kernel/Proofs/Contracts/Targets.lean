import Contracts
import Proofs.Contracts.Lookup
import Proofs.Contracts.Batch
import Proofs.Contracts.Lift

/-! Assembly of `PostSQLFix.Contracts.Targets`. -/
set_option autoImplicit false
namespace PostSQLFix.Contracts.Proofs

theorem targets : PostSQLFix.Contracts.Targets :=
  ⟨Lookup.Proofs.targets, Batch.Proofs.targets, Lift.Proofs.targets⟩

end PostSQLFix.Contracts.Proofs
