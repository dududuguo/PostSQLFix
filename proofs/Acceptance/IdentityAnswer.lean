import Targets
import IdentityWork.OriginsProof
import IdentityWork.MigrationProof
import IdentityWork.GateProof
import IdentityWork.ContinuityProof
import IdentityWork.PublicationProof
import IdentityWork.TextProof
import IdentityWork.BridgeProof
import IdentityWork.ExamplesProof
set_option autoImplicit false

namespace P0.Solution

theorem all : P0.Targets where
  origins := Work.origins
  migration := Work.migration
  gate := Work.gate
  continuity := Work.continuity
  publication := Work.publication
  text := Work.text
  bridge := Work.bridge
  examples := Work.examples

end P0.Solution
