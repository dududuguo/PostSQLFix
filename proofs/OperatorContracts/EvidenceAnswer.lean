import Evidence.Ceiling
import Evidence.Work.Index
import Evidence.Work.Authority
import Evidence.Work.Gate
import Evidence.Work.Binding
import Evidence.Work.Decision
import Evidence.Work.Ceiling

-- Add imports from Evidence.Work.* and prove Evidence.Solution.all : Evidence.Targets.
#check Evidence.Targets
#print axioms Suite.Solution.all

namespace Evidence.Solution

theorem all : Evidence.Targets where
  index := Evidence.Index.Proof.targets
  authority := Evidence.Auth.AProof.targets
  gate := Evidence.Auth.GProof.targets
  binding := Evidence.Binding.Proof.targets
  decision := Evidence.Decision.Proof.targets
  ceiling := Evidence.Ceiling.Proof.targets

end Evidence.Solution
