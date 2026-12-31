import FirstBinding
import MixedRun
import Extension
set_option autoImplicit false

namespace AbstractAC
/-- One proof submission. Composition, ExactAcceptance and Runtime are
    universally quantified and also available by importing Kernel alone.
    The concrete instances are obligations, never premises of those results. -/
structure Targets : Prop where
  composition : Composition
  exactAcceptance : ExactAcceptance
  runtime : Runtime
  extension : Registry.Targets
  binding : FirstBinding.Targets
  mixed : Mixed.Targets
  mixedRun : Mixed.RunTargets
end AbstractAC
