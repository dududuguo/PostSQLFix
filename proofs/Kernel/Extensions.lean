import Extensions.Bounds
import Extensions.Binding
import Extensions.Transport

/-! Additional targets beyond the frozen kernel. The propositions are unproved. -/
set_option autoImplicit false
namespace PostSQLFix.Extensions

def Targets : Prop :=
  (∀ {Q Key Op Hint : Type} [DecidableEq Key] [DecidableEq Op]
      (E : Env Q Key Op Hint), MonitorTargets E) ∧
  (∀ {Q Key Op Hint : Type} [DecidableEq Q] [DecidableEq Key] [DecidableEq Op]
      [DecidableEq Hint] (ρ : Transport.Renaming Q Key Op Hint)
      (E F : Env Q Key Op Hint), Transport.TransportTargets ρ E F) ∧
  Bounds.Sharp ∧ Binding.BindingTargets

end PostSQLFix.Extensions
