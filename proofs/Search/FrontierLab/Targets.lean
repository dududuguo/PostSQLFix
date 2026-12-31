import FrontierLab.TraceCheck
import FrontierLab.Diamond

set_option autoImplicit false
namespace FrontierLab
structure Targets : Prop where
  meter : Meter.Goals
  replay : Replay.Goals
  spine : Spine.Goals
  dominance : Dominance.Goals
  pruning : Cache.Goals
  scheduler : DFS.Goals
  simulation : Model.Goals
  audit : Audit.Goals
  oracle : Oracle.Goals
  publish : Publish.Goals
  traceCheck : TraceCheck.Goals
  diamond : Diamond.Goals
end FrontierLab
