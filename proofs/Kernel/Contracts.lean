import Contracts.Lookup
import Contracts.Batch
import Contracts.Lift

namespace PostSQLFix.Contracts

def Targets : Prop := Lookup.Targets ∧ Batch.Targets ∧ Lift.Targets

end PostSQLFix.Contracts
