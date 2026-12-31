import PostSQLFix
import Proofs.Gate
import Proofs.Run

set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace PostSQLFix.Proofs
open PostSQLFix

variable {Q Key Op Hint : Type}
variable [DecidableEq Key] [DecidableEq Op] [DecidableEq Q] [DecidableEq Hint]
variable (E : Env Q Key Op Hint)

theorem replayFrom_of_execution' {K : Nat} {c d : Cursor Q Key} {es : List (Event Q Key Op Hint)}
    (h : Execution E K c es d) : replayFrom E K c es = some d := by
  induction h with
  | nil c => rfl
  | cons hen hadv _ ih =>
    have hV : _ := fun hc => hen.1 (Finset.card_eq_zero.1 hc)
    have hK : _ := Nat.not_le_of_lt hen.2
    have hcond : ¬ (_ ∨ _) := fun hdisj => hdisj.elim hV hK
    unfold replayFrom
    simp only [hcond, if_false, hadv, if_true]
    exact ih

theorem k2a : K2a E := by
  intro K q P z hrun
  cases hq : E.analyze q with
  | none =>
    simp [run, hq] at hrun
  | some v =>
    obtain ⟨z', hz', hex, -, hterm⟩ := run_spec E K q v P hq
    rw [hrun] at hz'
    cases hz'
    have hrep := replayFrom_of_execution' E hex
    unfold replay
    simp only [hq, hrep, decide_true, Bool.true_and]
    rcases hterm with ⟨htag, hV⟩ | ⟨htag, hV, hj⟩
    · rw [htag]
      simp [hV]
    · rw [htag]
      have hpos : 0 < z.last.state.V.card :=
        Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hV)
      simp [hpos, hj]

end PostSQLFix.Proofs
