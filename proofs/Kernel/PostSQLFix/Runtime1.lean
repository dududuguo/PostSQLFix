import PostSQLFix.History
import PostSQLFix.Frame

/-! Runtime Invariant 1: safety and preservation. -/
set_option autoImplicit false
namespace PostSQLFix

variable {Q Key Op Hint Obl : Type}
variable (E : Env Q Key Op Hint) (S : Spec Q Key Op Obl)
variable [DecidableEq Key] [DecidableEq Op]
variable {Pos Val : Type} (B : Slots Q Op Pos Val)

/-- Paper Runtime Invariant 1. Every operational prefix refines the
    declarative contract. T2 concerns keys, not arbitrary semantic faults. -/
def Runtime1 : Prop :=
  P2 E S →
    (∀ K q v P z, E.analyze q = some v → run E K q P = some z →
      Execution E K (init q v) z.log z.last) ∧
    (∀ K c es d, WF E c.state → Execution E K c es d →
      Trace E S K c es d ∧ WF E d.state ∧ c.state.H ⊆ d.state.H) ∧
    T1 E S ∧ T2 E S ∧ T3 E S

/-- Fixed-shape specialization of the non-target preservation clause. -/
def Runtime1Frame : Prop :=
  P2 E S → (∀ q t L, S.planRel q t L → SlotPlan B q t L) →
    ∀ K c es d p, WF E c.state → Execution E K c es d →
      Protects B p c es → B.read d.state.q p = B.read c.state.q p

end PostSQLFix
