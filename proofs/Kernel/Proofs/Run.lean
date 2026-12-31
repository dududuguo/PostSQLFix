import PostSQLFix
import Proofs.Gate

/-! Operational executions, the fuel-driven loop `drive`, and `run`. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace PostSQLFix.Proofs
open PostSQLFix

variable {Q Key Op Hint Obl : Type}
variable [DecidableEq Key] [DecidableEq Op]
variable (E : Env Q Key Op Hint)

/-- Auxiliary specification whose plan relation is exactly `Pass`.
    It is used only to reuse the `Step` lemmas for operational executions. -/
def passSpec : Spec Q Key Op Empty where
  obligation _ _ := False
  holds _ _ := True
  key _ o := o.elim
  planRel q t L := Pass E q t L

/-- Every operational prefix refines `Trace` for any spec satisfying `P2`-like soundness. -/
theorem execution_trace (S : Spec Q Key Op Obl) (hP : ∀ q t L, Pass E q t L → S.planRel q t L)
    {K : Nat} {c d : Cursor Q Key} {es : List (Event Q Key Op Hint)}
    (h : Execution E K c es d) : Trace E S K c es d := by
  induction h with
  | nil c => exact Trace.nil c
  | cons hen hadv _ ih => exact Trace.cons (advance_step E S hP hen hadv).2 ih

theorem execution_passTrace {K : Nat} {c d : Cursor Q Key} {es : List (Event Q Key Op Hint)}
    (h : Execution E K c es d) : Trace E (passSpec E) K c es d :=
  execution_trace E (passSpec E) (fun _ _ _ h => h) h

/-- Prefix-relative form of `Follow`, used to reason about `drive`'s accumulator. -/
def FollowAfter (P : Proposer Q Key Op Hint) (c0 : Cursor Q Key)
    (es log : List (Event Q Key Op Hint)) : Prop :=
  ∀ pre e post, log = pre ++ e :: post →
    e.reply = P ((es ++ pre).foldl recordedNext c0) (es ++ pre)

theorem followAfter_nil (P : Proposer Q Key Op Hint) (c0 : Cursor Q Key)
    (es : List (Event Q Key Op Hint)) : FollowAfter P c0 es [] := by
  intro pre e post h
  cases pre <;> simp at h

theorem followAfter_cons (P : Proposer Q Key Op Hint) (c0 : Cursor Q Key)
    (es : List (Event Q Key Op Hint)) (e : Event Q Key Op Hint) (log : List (Event Q Key Op Hint))
    (he : e.reply = P (es.foldl recordedNext c0) es)
    (hrest : FollowAfter P c0 (es ++ [e]) log) : FollowAfter P c0 es (e :: log) := by
  intro pre e' post h
  cases pre with
  | nil =>
    simp only [List.nil_append, List.cons.injEq] at h
    obtain ⟨rfl, -⟩ := h
    simpa using he
  | cons x pre =>
    simp only [List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, h⟩ := h
    have := hrest pre e' post h
    simpa using this

theorem follow_iff (P : Proposer Q Key Op Hint) (c0 : Cursor Q Key)
    (log : List (Event Q Key Op Hint)) : Follow P c0 log ↔ FollowAfter P c0 [] log := by
  simp [Follow, FollowAfter]

theorem terminal_of_fuel {K : Nat} {c : Cursor Q Key} (hj : c.j ≤ K) (hf : fuel K c = 0)
    (hV : c.state.V.card ≠ 0) : c.state.V ≠ ∅ ∧ c.j = K := by
  refine ⟨fun h => hV (by simp [h]), ?_⟩
  have hpos : 0 < c.state.V.card := Nat.pos_of_ne_zero hV
  have hK : K ≤ K * c.state.V.card := Nat.le_mul_of_pos_right K hpos
  simp only [fuel] at hf
  generalize K * c.state.V.card = m at hK hf
  omega

/-- The main loop invariant: with enough fuel, `drive` returns a terminal result whose
    new events form an operational execution following the proposer. -/
theorem drive_spec (K : Nat) (P : Proposer Q Key Op Hint) (c0 : Cursor Q Key) :
    ∀ (n : Nat) (c : Cursor Q Key) (es : List (Event Q Key Op Hint)),
      c.j ≤ K → fuel K c ≤ n → es.foldl recordedNext c0 = c →
      ∃ log, (drive E K P n c es).log = es ++ log ∧
        Execution E K c log (drive E K P n c es).last ∧
        FollowAfter P c0 es log ∧
        Terminal K (drive E K P n c es).last (drive E K P n c es).tag := by
  intro n
  induction n with
  | zero =>
    intro c es hj hf _
    refine ⟨[], by simp [drive], Execution.nil c, followAfter_nil P c0 es, ?_⟩
    by_cases h0 : c.state.V.card = 0
    · left; simp [drive, Finset.card_eq_zero.1 h0]
    · right
      have := terminal_of_fuel hj (Nat.le_zero.1 hf) h0
      simp [drive, h0, this.1, this.2]
  | succ n ih =>
    intro c es hj hf hc
    by_cases h0 : c.state.V.card = 0
    · refine ⟨[], by simp [drive, h0], ?_, followAfter_nil P c0 es, ?_⟩
      · simp only [drive, h0, if_true]; exact Execution.nil c
      · left; simp [drive, Finset.card_eq_zero.1 h0]
    by_cases hK : c.j ≥ K
    · refine ⟨[], by simp [drive, h0, hK], ?_, followAfter_nil P c0 es, ?_⟩
      · simp only [drive, h0, hK, if_true, if_false]; exact Execution.nil c
      · right
        refine ⟨by simp [drive, h0, hK], ?_, by simp [drive, h0, hK]; omega⟩
        simp only [drive, h0, hK, if_true, if_false]
        intro h; exact h0 (by simp [h])
    have hen : Enabled K c := ⟨fun h => h0 (by simp [h]), by omega⟩
    rcases hadv : advance E c (P c es) with ⟨e, d⟩
    have hstep := advance_step E (passSpec E) (fun _ _ _ h => h) hen hadv
    have hdj := step_j E (passSpec E) hstep.2
    have hdf := stepDecreases E (passSpec E) _ _ _ _ hstep.2
    have hdn := step_next E (passSpec E) hstep.2
    have hdrive : drive E K P (n + 1) c es = drive E K P n d (es ++ [e]) := by
      simp only [drive, h0, hK, if_false, hadv]
    have hfold : (es ++ [e]).foldl recordedNext c0 = d := by
      rw [List.foldl_append, hc]; simpa using hdn
    obtain ⟨log, hlog, hex, hfol, hterm⟩ := ih d (es ++ [e]) hdj (by omega) hfold
    rw [hdrive]
    refine ⟨e :: log, by simp [hlog], ?_, ?_, hterm⟩
    · exact Execution.cons hen (by rw [hstep.1]; exact hadv) hex
    · exact followAfter_cons P c0 es e log (by rw [hstep.1, hc]) hfol

/-- `run` succeeds after a successful initial analysis, with an execution that follows
    the proposer and ends in a terminal cursor. -/
theorem run_spec (K : Nat) (q : Q) (v : Finset Key) (P : Proposer Q Key Op Hint)
    (hq : E.analyze q = some v) :
    ∃ z, run E K q P = some z ∧ Execution E K (init q v) z.log z.last ∧
      Follow P (init q v) z.log ∧ Terminal K z.last z.tag := by
  obtain ⟨log, hlog, hex, hfol, hterm⟩ :=
    drive_spec E K P (init q v) (K * v.card) (init q v) [] (Nat.zero_le _)
      (by simp [fuel, init]) rfl
  refine ⟨_, by simp [run, hq], ?_, ?_, hterm⟩
  · simpa [hlog] using hex
  · rw [follow_iff]; simpa [hlog] using hfol

theorem runtime2 : Runtime2 E := by
  intro K q v P hq
  obtain ⟨z, hz, hex, hfol, hterm⟩ := run_spec E K q v P hq
  refine ⟨z, hz, hex, hfol, hterm, ?_⟩
  obtain ⟨h1, h2⟩ := traceBound E (passSpec E) K _ _ _ (execution_passTrace E hex)
  have hfi : fuel K (init q v) = K * v.card := by simp [fuel, init]
  refine ⟨by simp [init] at h2; omega, ?_⟩
  rw [hfi, Nat.mul_comm] at h1
  omega

end PostSQLFix.Proofs
