import PostSQLFix.Trace

/-! History exactness, occurrence intervals and fault identity. -/
set_option autoImplicit false
namespace PostSQLFix

variable {Q Key Op Hint Obl : Type}
variable (E : Env Q Key Op Hint) (S : Spec Q Key Op Obl)
variable [DecidableEq Key] [DecidableEq Op]

/-- Observations of committed states only. Rejected drafts never enter seen. -/
def seen (v : Finset Key) : List (Event Q Key Op Hint) → Finset Key
  | [] => v
  | e :: es =>
    match e.decision with
    | .reject _ => seen v es
    | .accept _ s => seen (v ∪ s.V) es

def T1 : Prop :=
  ∀ K q v es d, E.analyze q = some v → Trace E S K (init q v) es d →
    d.state.H = seen v es \ d.state.V ∧ Disjoint d.state.H d.state.V

/-- Every key occurs on an interval, even if first introduced mid-run. -/
def T2 : Prop :=
  ∀ K (a : Cursor Q Key) b c xs ys k, WF E a.state →
    Trace E S K a xs b → Trace E S K b ys c →
    k ∈ a.state.V → k ∈ c.state.V → k ∈ b.state.V

/-- A fault denotes a persistent semantic entity, not a raw diagnostic.
    Its identity must also survive disappearance and subsequent recreation. -/
structure FaultDomain (Q Key Fault : Type) where
  present : Q → Fault → Prop
  identity : Fault → Key

variable {Fault : Type} (D : FaultDomain Q Key Fault)

def IdentityAdequate : Prop :=
  Function.Injective D.identity ∧
  ∀ q v, E.analyze q = some v → ∀ f, (D.present q f ↔ D.identity f ∈ v)

def EntityInterval : Prop :=
  IdentityAdequate E D →
  ∀ K (a : Cursor Q Key) b c xs ys f, WF E a.state →
    Trace E S K a xs b → Trace E S K b ys c →
    D.present a.state.q f → D.present c.state.q f → D.present b.state.q f

def T3 : Prop :=
  ∀ K c e d, Step E S K c e d → (∃ L s, e.decision = .accept L s) →
    (d.state.V \ c.state.V).card < (c.state.V \ d.state.V).card

end PostSQLFix
