import PostSQLFix
import Extensions
import Proofs.Ext.MonitorA
import Proofs.Ext.MonitorB
import Proofs.Ext.Sharp
import Proofs.Ext.Transport
import Proofs.Ext.BindingA
import Proofs.Ext.BindingB

/-! Assembly of `PostSQLFix.Extensions.Targets`. -/
set_option autoImplicit false
namespace PostSQLFix.Extensions.Proofs
open PostSQLFix PostSQLFix.Extensions

theorem monitorTargets {Q Key Op Hint : Type} [DecidableEq Key] [DecidableEq Op]
    (E : Env Q Key Op Hint) : MonitorTargets E :=
  ⟨commitDeterminism E, budgetExtension E, historySpace E, noCommitCycle E,
    historyDistinguishability E, essentialKey E, freshKeyBound E⟩

theorem transportTargets {Q Key Op Hint : Type} [DecidableEq Q] [DecidableEq Key]
    [DecidableEq Op] [DecidableEq Hint] (ρ : Transport.Renaming Q Key Op Hint)
    (E F : Env Q Key Op Hint) : Transport.TransportTargets ρ E F :=
  ⟨Transport.Proofs.gateTransport ρ E F, Transport.Proofs.runTransport ρ E F,
    Transport.Proofs.replayTransport ρ E F, Transport.Proofs.replayReflection ρ E F⟩

theorem bindingTargets : Binding.BindingTargets :=
  ⟨Binding.Proofs.solvability, Binding.Proofs.exactProgress,
    Binding.Proofs.constructiveRepair, Binding.Proofs.unavailablePersists,
    Binding.Proofs.stableSites, Binding.Proofs.independentDiamond,
    Binding.Proofs.exactOutputs, Binding.Proofs.ambiguityWitness⟩

theorem targets : Targets :=
  ⟨fun E => monitorTargets E, fun ρ E F => transportTargets ρ E F,
    Bounds.Proofs.sharp, bindingTargets⟩

end PostSQLFix.Extensions.Proofs
