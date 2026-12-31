import PostSQLFix.Trace

/-! Write permissions and preservation for fixed-shape queries. -/
set_option autoImplicit false
namespace PostSQLFix

variable {Q Key Op Hint Obl : Type}
variable (E : Env Q Key Op Hint) (S : Spec Q Key Op Obl)
variable [DecidableEq Key] [DecidableEq Op]

/-- Independent source-level semantics for a fixed-shape fragment. -/
structure Slots (Q Op Pos Val : Type) where
  read : Q → Pos → Val
  allowed : Q → Op → Pos → Prop
  writes : Q → Op → Pos → Val → Prop
  applicable : Q → Op → Prop
  post : Q → Q → Op → Prop

variable {Pos Val : Type} (B : Slots Q Op Pos Val)

def Written (q : Q) (L : Finset Op) (p : Pos) : Prop :=
  ∃ op ∈ L, ∃ v, B.writes q op p v

def SlotPlan (q t : Q) (L : Finset Op) : Prop :=
  (∀ op ∈ L, B.applicable q op ∧ B.post q t op ∧
    ∀ p v, B.writes q op p v → B.allowed q op p ∧ B.read t p = v) ∧
  (∀ p, ¬ Written B q L p → B.read t p = B.read q p)

def Protects (p : Pos) (c : Cursor Q Key) : List (Event Q Key Op Hint) → Prop
  | [] => True
  | e :: es =>
    (match e.decision with
      | .reject _ => True
      | .accept L _ => ¬ Written B c.state.q L p) ∧
    Protects p (recordedNext c e) es

/-- This equality target is deliberately restricted to slots with stable positions. -/
def T4 : Prop :=
  (∀ q t L, S.planRel q t L → SlotPlan B q t L) →
  ∀ K c es d p, Trace E S K c es d → Protects B p c es →
    B.read d.state.q p = B.read c.state.q p

end PostSQLFix
