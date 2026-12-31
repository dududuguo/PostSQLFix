import Suite.Search
import Suite.Splice
import Suite.Certified
import Suite.Bags
import Suite.Refinement
set_option autoImplicit false
namespace Suite

/-- The only final target. Each field is a closed collection of universal
    obligations; no free choice of a convenient environment or fragment. -/
structure Targets : Prop where
  scope : ScopeTargets
  interfaces : LineageTargets
  boundary : BoundaryTargets
  bags : Bag.Targets
  transactions : PatchTargets
  composition : BundleTargets
  translation : CodecTargets
  projection : ProjectionTargets
  integration : IntegrationTargets
  protocol : ProtocolTargets
  search : SearchTargets
  splicing : SpliceTargets
  certified : CertifiedTargets
  refinement : V1.Targets
end Suite
