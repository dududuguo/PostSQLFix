import Binding
import Extensions.Monitor

/-! All claims refer to the frozen two-source R1/R2 fragment.
    No obligation about full SQL evaluation or natural-language intent. -/
set_option autoImplicit false
namespace PostSQLFix.Extensions.Binding
open PostSQLFix.Binding

abbrev Policy := Proposer Query Key Edit Bool
abbrev Session := Result Query Key Edit Bool

/-- A semantic criterion, independent of the analyzer, edit generator and gate. -/
def Supported (q : Query) : Prop :=
  ∀ i, ∃ role, Exposes role (atSite q i).column

def Solvable (K : Nat) (q : Query) : Prop :=
  ∃ (P : Policy) (z : Session), run environment K q P = some z ∧ z.tag = .clean

/-- Deterministic completeness witness. This supplies no evidence of intent. -/
def firstChoice : Policy :=
  fun c _ =>
    match (choices c.state.q).head? with
    | some e => .candidate (applyEdit c.state.q e) false
    | none => .invalid

/-- The zero-budget case is already bound, not merely supported. -/
def Solvability : Prop :=
  ∀ K q, Solvable K q ↔
    (∀ i, Bound (atSite q i)) ∨ (0 < K ∧ Supported q)

/-- Every qualifier repair removes exactly one distinct key, even when
    several positions contain the same invalid reference. -/
def ExactProgress : Prop :=
  ∀ K q (P : Policy) z, run environment K q P = some z →
    let u := z.last.state
    u.V ⊆ violations q ∧ u.H = violations q \ u.V ∧
    countAccept z.log + u.V.card = (violations q).card ∧
    countAccept z.log = u.H.card

def ConstructiveRepair : Prop :=
  ∀ K q, 0 < K → Supported q →
    ∃ z, run environment K q firstChoice = some z ∧
      z.tag = .clean ∧ z.log.length = (violations q).card ∧
      countAccept z.log = z.log.length

/-- An absent column cannot be invented by an arbitrary proposer. -/
def UnavailablePersists : Prop :=
  ∀ K q (P : Policy) z i, run environment K q P = some z →
    (∀ role, ¬ Exposes role (atSite q i).column) →
    z.tag = .exhausted ∧ atSite z.last.state.q i = atSite q i ∧
    Key.unbound (atSite q i) ∈ z.last.state.V

/-- A position that was already bound is never rebound. Equality of repeated
    requests survives every accepted prefix. -/
def StableSites : Prop :=
  ∀ K q es c, Execution environment K (init q (violations q)) es c →
    c.state.q.threshold = q.threshold ∧
    (∀ i, (atSite c.state.q i).column = (atSite q i).column) ∧
    (∀ i, Bound (atSite q i) → atSite c.state.q i = atSite q i) ∧
    (∀ i j, atSite q i = atSite q j → atSite c.state.q i = atSite c.state.q j)

def takes (s : State Query Key) (e : Edit) (t : State Query Key) : Prop :=
  gate environment s (.candidate (applyEdit s.q e) false) = .accept {e} t

/-- Both orders are legal at the monitor and join at the SAME committed
    state, including the resolved-key history. The two logs can differ. -/
def IndependentDiamond : Prop :=
  ∀ q a b, Applicable q a → Applicable q b → a.source ≠ b.source →
    let s := (init q (violations q)).state
    ∃ u v t, takes s a u ∧ takes s b v ∧ takes u b t ∧ takes v a t ∧
      t.q = applyEdit (applyEdit q a) b ∧ t.q = applyEdit (applyEdit q b) a ∧
      t.H = {Key.unbound a.source, Key.unbound b.source}

/-- Exact description of reachable clean outputs. A deterministic decision
    for each distinct failing reference must be used at all of its sites. -/
def ValidCompletion (q t : Query) : Prop :=
  t.threshold = q.threshold ∧
  (∀ i, Bound (atSite t i) ∧ (atSite t i).column = (atSite q i).column ∧
    (Bound (atSite q i) → atSite t i = atSite q i) ∧
    (¬ Bound (atSite q i) → (atSite t i).qualifier ≠ none)) ∧
  (∀ i j, atSite q i = atSite q j → atSite t i = atSite t j)

def Reachable (K : Nat) (q t : Query) : Prop :=
  ∃ (P : Policy) (z : Session), run environment K q P = some z ∧ z.tag = .clean ∧ z.last.state.q = t

def ExactOutputs : Prop :=
  ∀ K q t, 0 < K → (Reachable K q t ↔ ValidCompletion q t)

/-- Both owners expose id. Distinct legal completions rule out unconditional
    confluence, even for single-step repairs that never change the filter. -/
def eitherId : Query := {repaired with second := ⟨none, "id"⟩}
def buildingId : Query := {repaired with second := ⟨some .building, "id"⟩}
def AmbiguityWitness : Prop :=
  Reachable 1 eitherId repaired ∧ Reachable 1 eitherId buildingId ∧ repaired ≠ buildingId

def BindingTargets : Prop :=
  Solvability ∧ ExactProgress ∧ ConstructiveRepair ∧ UnavailablePersists ∧
  StableSites ∧ IndependentDiamond ∧ ExactOutputs ∧ AmbiguityWitness

end PostSQLFix.Extensions.Binding
