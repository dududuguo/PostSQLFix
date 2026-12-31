import Examples
set_option autoImplicit false
namespace P0
structure Targets : Prop where
  origins : OriginTargets
  migration : MigrationTargets
  gate : GateTargets
  continuity : ContinuityTargets
  publication : PublicationTargets
  text : Text.Targets
  bridge : Bridge.Targets
  examples : Examples.Targets
end P0
