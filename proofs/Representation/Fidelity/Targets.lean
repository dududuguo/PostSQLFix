import Fidelity.EndToEnd
set_option autoImplicit false
namespace Fidelity
structure Targets : Prop where
  keysPart : Keys.Goals
  ledgerPart : Ledger.Goals
  pathPart : Path.Goals
  negativePart : Negative.Goals
  archivePart : Archive.Goals
  wirePart : Wire.Goals
  machinePart : Machine.Goals
  endToEndPart : EndToEnd.Goals
end Fidelity
