import Top
import AbstractWork.CompTargets
import AbstractWork.Runtime
import AbstractWork.Registry
import AbstractWork.Binding
import AbstractWork.Mixed
import AbstractWork.MixedRun
set_option autoImplicit false

namespace AbstractAC.Solution

theorem all : AbstractAC.Targets where
  composition := AbstractWork.composition
  exactAcceptance := AbstractWork.exactAcceptance
  runtime := AbstractWork.runtime
  extension := AbstractWork.Reg.targets
  binding := AbstractWork.Bind.targets
  mixed := AbstractWork.MixedProof.targets
  mixedRun := AbstractWork.MixedRunProof.targets

end AbstractAC.Solution
