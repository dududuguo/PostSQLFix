import PostSQLFix.Kernel

/-! Runtime Invariant 2: bounded halting for arbitrary proposers. -/
set_option autoImplicit false
namespace PostSQLFix

variable {Q Key Op Hint Obl : Type}
variable (E : Env Q Key Op Hint) (S : Spec Q Key Op Obl)
variable [DecidableEq Key] [DecidableEq Op]

/-- Paper Runtime Invariant 2. One proposal per enabled attempt.
    This goal quantifies over all proposers and has no Spec parameter. -/
def Runtime2 : Prop :=
  ∀ K q v P, E.analyze q = some v →
    ∃ z, run E K q P = some z ∧
      Execution E K (init q v) z.log z.last ∧ Follow P (init q v) z.log ∧
      Terminal K z.last z.tag ∧
      countAccept z.log ≤ v.card ∧ z.log.length ≤ v.card * K

end PostSQLFix
