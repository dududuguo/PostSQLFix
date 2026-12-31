import Suite.Targets
import Suite.Examples
import ProofLab.Scope
import ProofLab.Lineage
import ProofLab.Boundary
import ProofLab.Bags
import ProofLab.Patch
import ProofLab.Bundle
import ProofLab.Codec
import ProofLab.Projection
import ProofLab.Integration
import ProofLab.Protocol
import ProofLab.Search
import ProofLab.Splice
import ProofLab.Certified
import ProofLab.Refinement

/- Proof entry point. Add one import ProofLab.Name per line here.
   Supply Suite.Solution.all : Suite.Targets after completing the groups. -/
namespace Suite.Solution
#check Suite.Targets.mk
#check Suite.V1.previous
#check PostSQLFix.Proofs.Final.transport_targets

theorem all : Suite.Targets where
  scope := Suite.Lab.Scope.targets
  interfaces := Suite.Lab.Lineage.targets
  boundary := Suite.Lab.Boundary.targets
  bags := Suite.Lab.Bags.targets
  transactions := Suite.Lab.Patch.targets
  composition := Suite.Lab.Bundle.targets
  translation := Suite.Lab.Codec.targets
  projection := Suite.Lab.Projection.targets
  integration := Suite.Lab.Integration.targets
  protocol := Suite.Lab.Protocol.targets
  search := Suite.Lab.Search.targets
  splicing := Suite.Lab.Splice.targets
  certified := Suite.Lab.Certified.targets
  refinement := Suite.Lab.Refinement.targets

end Suite.Solution
