import FrontierLab.Targets
import FrontierLab.Work.Meter
import FrontierLab.Work.Replay
import FrontierLab.Work.Spine
import FrontierLab.Work.Dominance
import FrontierLab.Work.Pruning
import FrontierLab.Work.Scheduler
import FrontierLab.Work.Simulation
import FrontierLab.Work.Audit
import FrontierLab.Work.Oracle
import FrontierLab.Work.Publish
import FrontierLab.Work.TraceCheck
import FrontierLab.Work.Diamond

#check FrontierLab.Targets
#print axioms Recovery.archive
#print axioms Recovery.bounded

-- The following three counterexamples concern v1 only.
namespace FrontierLab.Solution
#check @FrontierLab.Meter.Proof.not_suffix
#check @FrontierLab.Meter.Proof.not_feasible
#check @FrontierLab.TraceCheck.Proof.not_unavoidable
#check @FrontierLab.Meter.Proof.suffix_intended
#check @FrontierLab.Meter.Proof.feasible_intended
#check @FrontierLab.TraceCheck.Proof.unavoidable_intended

theorem replay : Replay.Goals := FrontierLab.Replay.Proof.targets
theorem spine : Spine.Goals := FrontierLab.Spine.Proof.targets
theorem dominance : Dominance.Goals := FrontierLab.Dominance.Proof.targets
theorem pruning : Cache.Goals := FrontierLab.Cache.Proof.targets
theorem scheduler : DFS.Goals := FrontierLab.DFS.Proof.targets
theorem simulation : Model.Goals := FrontierLab.Model.Proof.targets
theorem audit : Audit.Goals := FrontierLab.Audit.Proof.targets
theorem oracle : Oracle.Goals := FrontierLab.Oracle.Proof.targets
theorem publish : Publish.Goals := FrontierLab.Publish.Proof.targets
theorem diamond : Diamond.Goals := FrontierLab.Diamond.Proof.targets

theorem all : FrontierLab.Targets where
  meter := Meter.Proof.targets
  replay := replay
  spine := spine
  dominance := dominance
  pruning := pruning
  scheduler := scheduler
  simulation := simulation
  audit := audit
  oracle := oracle
  publish := publish
  traceCheck := TraceCheck.Proof.targets
  diamond := diamond

#print axioms all
#print axioms publish
#print axioms diamond

end FrontierLab.Solution
