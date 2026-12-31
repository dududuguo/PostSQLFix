import PostSQLFix
import Proofs.Gate

set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace PostSQLFix.Proofs
open PostSQLFix

variable {Q Key Op Hint : Type}
variable [DecidableEq Key] [DecidableEq Op] [DecidableEq Q] [DecidableEq Hint]
variable (E : Env Q Key Op Hint)

private def trivialSpec : Spec Q Key Op Empty :=
  ⟨fun _ _ => False, fun _ _ => True, fun _ o => o.elim, fun q t L => Pass E q t L⟩

theorem replayFrom_of_execution {K : Nat} {c d : Cursor Q Key} {es : List (Event Q Key Op Hint)}
    (h : Execution E K c es d) : replayFrom E K c es = some d := by
  induction h with
  | nil c => rfl
  | @cons c d f e es hen hcomp _ ih =>
    unfold replayFrom
    have hnot : ¬ (c.state.V.card = 0 ∨ c.j ≥ K) := by
      rintro (hcard | hj)
      · exact hen.1 (Finset.card_eq_zero.1 hcard)
      · exact Nat.not_lt.2 hj hen.2
    rw [if_neg hnot, hcomp]
    simp [ih]

theorem execution_of_replayFrom {K : Nat} : ∀ {c d : Cursor Q Key} {es : List (Event Q Key Op Hint)},
    replayFrom E K c es = some d → Execution E K c es d := by
  intro c d es
  induction es generalizing c with
  | nil =>
    intro h
    simp only [replayFrom, Option.some.injEq] at h
    subst h
    exact Execution.nil c
  | cons e es ih =>
    intro h
    unfold replayFrom at h
    by_cases hstop : c.state.V.card = 0 ∨ c.j ≥ K
    · rw [if_pos hstop] at h
      cases h
    · rw [if_neg hstop] at h
      have hen : Enabled K c :=
        ⟨fun hV => hstop (Or.inl (by simp [hV])),
          Nat.lt_of_not_ge (fun hj => hstop (Or.inr hj))⟩
      cases hadv : advance E c e.reply with
      | mk e' d' =>
        rw [hadv] at h
        dsimp only at h
        by_cases heq : e = e'
        · rw [if_pos heq] at h
          subst heq
          exact Execution.cons hen hadv (ih h)
        · rw [if_neg heq] at h
          cases h

private theorem drive_script_of_execution {K : Nat} {z : Result Q Key Op Hint}
    {c d : Cursor Q Key} {log : List (Event Q Key Op Hint)}
    (hex : Execution E K c log d) :
    ∀ (n : Nat) (es : List (Event Q Key Op Hint)),
      es ++ log = z.log →
      fuel K c ≤ n →
      (match z.tag with
       | .clean => d.state.V.card = 0
       | .exhausted => 0 < d.state.V.card ∧ d.j = K) →
      drive E K (script z) n c es = ⟨d, z.tag, es ++ log⟩ := by
  induction hex with
  | nil c =>
    intro n es _ _ htag
    cases n with
    | zero =>
      cases hzt : z.tag <;> rw [hzt] at htag
      · simp [drive, htag]
      · have hne : c.state.V.card ≠ 0 := Nat.ne_of_gt htag.1
        simp [drive, hne]
    | succ n' =>
      cases hzt : z.tag <;> rw [hzt] at htag
      · simp [drive, htag]
      · have hne : c.state.V.card ≠ 0 := Nat.ne_of_gt htag.1
        have hge : c.j ≥ K := htag.2.ge
        simp [drive, hne, hge]
  | @cons c d' f e log' hen hcomp _ ih =>
    intro n es hlog hfuel htag
    have hstep : Step E (trivialSpec E) K c e d' :=
      (advance_step E (trivialSpec E) (fun _ _ _ h => h) hen hcomp).2
    have hdec : fuel K d' + 1 ≤ fuel K c :=
      stepDecreases E (trivialSpec E) K c e d' hstep
    cases n with
    | zero => omega
    | succ n' =>
      have hcard : c.state.V.card ≠ 0 := by
        intro h0
        exact hen.1 (Finset.card_eq_zero.1 h0)
      have hnotge : ¬ c.j ≥ K := Nat.not_le.2 hen.2
      have hscript : script z c es = e.reply := by
        simp [script, ← hlog]
      simp only [drive, hcard, hnotge, ↓reduceIte, hscript, hcomp]
      have hih := ih n' (es ++ [e]) (by simpa [List.append_assoc] using hlog) (by omega) htag
      simpa [List.append_assoc] using hih

theorem exactReplay : ExactReplay E := by
  intro K q z hrep
  unfold replay at hrep
  cases ha : E.analyze q with
  | none => simp [ha] at hrep
  | some v =>
    simp only [ha] at hrep
    cases hrf : replayFrom E K (init q v) z.log with
    | none => simp [hrf] at hrep
    | some c =>
      simp only [hrf, Bool.and_eq_true, decide_eq_true_eq] at hrep
      obtain ⟨hlast, htag⟩ := hrep
      have hex : Execution E K (init q v) z.log c := execution_of_replayFrom E hrf
      have htag' : match z.tag with
          | .clean => c.state.V.card = 0
          | .exhausted => 0 < c.state.V.card ∧ c.j = K := by
        cases hz : z.tag <;> simp [hz] at htag ⊢ <;> exact htag
      have hfuel : fuel K (init q v) ≤ K * v.card := by
        simp [fuel, init]
      have hdrive := drive_script_of_execution E hex (K * v.card) [] (by simp) hfuel htag'
      simp only [List.nil_append] at hdrive
      unfold run
      rw [ha]
      simp only [Option.map_some, Option.some.injEq]
      rw [hdrive, hlast]

theorem k2b : K2b E := by
  intro K q z hrep
  have hrun := exactReplay E K q z hrep
  cases ha : E.analyze q with
  | none => simp [run, ha] at hrun
  | some v => exact ⟨v, script z, rfl, hrun⟩

end PostSQLFix.Proofs
