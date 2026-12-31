import Fidelity.Targets
import Fidelity.Work.Keys
import Fidelity.Work.Ledger
import Fidelity.Work.Path
import Fidelity.Work.Negative
import Fidelity.Work.Archive
import Fidelity.Work.Wire
import Fidelity.Work.Machine
import Fidelity.Work.EndToEnd

-- Add imports of Fidelity.Work.* here, then assemble Fidelity.Solution.all.
#check Fidelity.Targets
#print axioms Recovery.archive
#print axioms Recovery.bounded

namespace Fidelity.Solution

theorem all : Fidelity.Targets where
  keysPart := Fidelity.Keys.Proof.targets
  ledgerPart := Fidelity.Ledger.Proof.targets
  pathPart := Fidelity.Path.Proof.targets
  negativePart := Fidelity.Negative.Proof.targets
  archivePart := Fidelity.Archive.Proof.targets
  wirePart := Fidelity.Wire.Proof.targets
  machinePart := Fidelity.Machine.Proof.targets
  endToEndPart := Fidelity.EndToEnd.Proof.targets

end Fidelity.Solution
