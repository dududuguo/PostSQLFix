import Bridge.Targets
import Bridge.Examples
import Proofs
import Work.Representation
import Work.Local
import Work.RunLocal
import Work.Legacy
import Work.Rewrite
import Work.Delta
import Work.Joins
import Work.Runtime
import Work.Kernel

/- Author workspace. Import your proof modules here. The final declaration
   must be named Bridge.Solution.all and have type Bridge.Targets.
   Run python check.py --verify after completing the proofs. -/
namespace Bridge.Solution
#check Bridge.Targets.mk
#check PostSQLFix.Proofs.Final.runtime1_holds
#check PostSQLFix.Proofs.Final.runtime2_holds

theorem all : Bridge.Targets where
  representation := Bridge.Work.Rep.representationProof
  reconstruction := Bridge.Work.Rw.rewriteProof
  legacy := Bridge.Work.Leg.legacyProof
  joins := Bridge.Work.Jn.joinProof
  kernel := Bridge.Work.Kern.kernelProof
  runtime := Bridge.Work.Rt.runtimeProof

end Bridge.Solution
