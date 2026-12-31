import PostSQLFix

/-! Characterisation of the executable `gate`, `advance` and single steps. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace PostSQLFix.Proofs
open PostSQLFix

variable {Q Key Op Hint Obl : Type}
variable [DecidableEq Key] [DecidableEq Op]

section Gate
variable (E : Env Q Key Op Hint)

/-- The predicate used by `gate` to search the enumerated plans. -/
theorem pass_iff_pred (q t : Q) (L : Finset Op) :
    Pass E q t L ↔
      ((decide (0 < L.card) && decide (L ⊆ E.candidateOps q) && E.planCheck q t L) = true) := by
  simp [Pass, Finset.card_pos, Bool.and_eq_true, decide_eq_true_eq, and_assoc]

/-- Inversion of an accepting `gate` decision. -/
theorem gate_eq_accept {s : State Q Key} {r : Reply Q Hint} {L : Finset Op}
    {t : State Q Key} (hg : gate E s r = .accept L t) :
    ∃ tq h w, r = .candidate tq h ∧ E.analyze tq = some w ∧ w.card < s.V.card ∧
      Disjoint w s.H ∧ L ∈ E.enumerate s.q tq h ∧ Pass E s.q tq L ∧
      t = ⟨tq, w, s.H ∪ (s.V \ w)⟩ := by
  cases r with
  | invalid => simp [gate] at hg
  | candidate tq h =>
    cases ha : E.analyze tq with
    | none => simp [gate, ha] at hg
    | some w =>
      simp only [gate, ha] at hg
      split_ifs at hg with h1 h2
      split at hg
      · simp at hg
      · rename_i L' hfind
        simp only [Decision.accept.injEq] at hg
        obtain ⟨rfl, rfl⟩ := hg
        have hp := List.find?_some hfind
        refine ⟨tq, h, w, rfl, ha, by omega, ?_, List.mem_of_find?_eq_some hfind,
          (pass_iff_pred E _ _ _).2 hp, rfl⟩
        rw [Finset.disjoint_iff_inter_eq_empty]
        exact Finset.card_eq_zero.1 (not_not.1 h2)

/-- A candidate that is analysable, progressing, history-respecting and has an
    enumerated passing plan is accepted by `gate` (with some enumerated plan). -/
theorem gate_accepts_of {s : State Q Key} {tq : Q} {h : Hint} {w : Finset Key}
    (ha : E.analyze tq = some w) (hlt : w.card < s.V.card) (hd : Disjoint w s.H)
    (hM : ∃ M ∈ E.enumerate s.q tq h, Pass E s.q tq M) :
    ∃ L, gate E s (.candidate tq h) = .accept L ⟨tq, w, s.H ∪ (s.V \ w)⟩ := by
  obtain ⟨M, hMmem, hMpass⟩ := hM
  have hinter : (w ∩ s.H).card = 0 := by
    rw [Finset.card_eq_zero, ← Finset.disjoint_iff_inter_eq_empty]; exact hd
  have hge : ¬ (w.card ≥ s.V.card) := by omega
  cases hfind : (E.enumerate s.q tq h).find? (fun L => decide (0 < L.card) &&
      decide (L ⊆ E.candidateOps s.q) && E.planCheck s.q tq L) with
  | none =>
    exfalso
    rw [List.find?_eq_none] at hfind
    exact hfind M hMmem ((pass_iff_pred E _ _ _).1 hMpass)
  | some L =>
    refine ⟨L, ?_⟩
    simp only [gate, ha, hge, if_false, hinter, ne_eq, not_true_eq_false, hfind]

/-- `AcceptedDecrease` holds for every environment. -/
theorem acceptedDecrease : AcceptedDecrease E := by
  intro s r L t hg
  obtain ⟨tq, h, w, -, -, hlt, -, -, -, rfl⟩ := gate_eq_accept E hg
  exact hlt

end Gate

section Steps
variable (E : Env Q Key Op Hint) (S : Spec Q Key Op Obl)

/-- `advance` refines `Step` whenever every passing plan satisfies `planRel`.
    No well-formedness of the source state is needed. -/
theorem advance_step (hP : ∀ q t L, Pass E q t L → S.planRel q t L)
    {K : Nat} {c d : Cursor Q Key} {r : Reply Q Hint} {e : Event Q Key Op Hint}
    (hen : Enabled K c) (hadv : advance E c r = (e, d)) :
    e.reply = r ∧ Step E S K c e d := by
  simp only [advance, Prod.mk.injEq] at hadv
  obtain ⟨rfl, rfl⟩ := hadv
  refine ⟨rfl, ?_⟩
  cases hg : gate E c.state r with
  | reject why =>
    exact Step.reject c r why hen
  | accept L t =>
    obtain ⟨tq, h, w, rfl, ha, hlt, hd, -, hpass, rfl⟩ := gate_eq_accept E hg
    exact Step.accept c tq h w L hen ha hlt hd hpass.1 hpass.2.1 (hP _ _ _ hpass)

theorem advanceRefines : AdvanceRefines E S := by
  intro hP2 K c r e d _ hen hadv
  exact advance_step E S (fun q t L h => hP2 q t L h) hen hadv

theorem step_enabled {K : Nat} {c d : Cursor Q Key} {e : Event Q Key Op Hint}
    (h : Step E S K c e d) : Enabled K c := by
  cases h with
  | reject _ _ hen => exact hen
  | accept _ _ _ _ hen => exact hen

theorem step_next {K : Nat} {c d : Cursor Q Key} {e : Event Q Key Op Hint}
    (h : Step E S K c e d) : recordedNext c e = d := by
  cases h <;> rfl

theorem step_j {K : Nat} {c d : Cursor Q Key} {e : Event Q Key Op Hint}
    (h : Step E S K c e d) : d.j ≤ K := by
  cases h with
  | reject _ _ hen => exact hen.2
  | accept => exact Nat.zero_le _

theorem stepPreserves : StepPreserves E S := by
  intro K c e d hwf h
  have hj := step_j E S h
  cases h with
  | reject => exact ⟨hwf, hj, subset_rfl⟩
  | accept t hh w L hen ha hlt hd =>
    refine ⟨⟨ha, ?_⟩, hj, Finset.subset_union_left⟩
    rw [Finset.disjoint_union_right]
    exact ⟨hd, Finset.disjoint_sdiff⟩

theorem stepDecreases : StepDecreases E S := by
  intro K c e d h
  cases h with
  | reject r why hen =>
    obtain ⟨hV, hj⟩ := hen
    have hpos : 0 < c.state.V.card := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hV)
    have hK : K ≤ K * c.state.V.card := Nat.le_mul_of_pos_right K hpos
    simp only [fuel]
    generalize K * c.state.V.card = m at hK
    omega
  | accept t hh w L hen ha hlt =>
    obtain ⟨-, hj⟩ := hen
    have hmul : K * (w.card + 1) ≤ K * c.state.V.card := Nat.mul_le_mul_left K hlt
    rw [Nat.mul_succ] at hmul
    simp only [fuel]
    generalize K * c.state.V.card = m at hmul
    generalize K * w.card = a at hmul
    omega

theorem countAccept_cons (e : Event Q Key Op Hint) (es : List (Event Q Key Op Hint)) :
    countAccept (e :: es) =
      countAccept es + (match e.decision with | .reject _ => 0 | .accept _ _ => 1) := by
  unfold countAccept
  rw [List.countP_cons]
  cases e.decision <;> simp

theorem step_count {K : Nat} {c d : Cursor Q Key} {e : Event Q Key Op Hint}
    (h : Step E S K c e d) :
    (match e.decision with | .reject _ => 0 | .accept _ _ => 1) + d.state.V.card ≤
      c.state.V.card := by
  cases h with
  | reject => simp
  | accept t hh w L hen ha hlt => simp; omega

theorem traceBound : TraceBound E S := by
  intro K c es d h
  induction h with
  | nil c => simp [countAccept]
  | cons hs _ ih =>
    have h1 := stepDecreases E S _ _ _ _ hs
    have h2 := step_count E S hs
    rw [countAccept_cons]
    simp only [List.length_cons]
    omega

end Steps

end PostSQLFix.Proofs
