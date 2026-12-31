import PostSQLFix
import Proofs.Gate
import Proofs.Run
import Proofs.Safety
import Extensions.Monitor
import Proofs.ReplayProof
import Extensions.Transport
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace PostSQLFix.Extensions.Transport.Proofs
open PostSQLFix PostSQLFix.Proofs PostSQLFix.Extensions PostSQLFix.Extensions.Transport
variable {Q Key Op Hint : Type}

/-! ### Helper lemmas for renaming transport -/

private theorem cursor_init (ρ : Renaming Q Key Op Hint) (q : Q) (v : Finset Key) :
    cursor ρ (init q v) = init (ρ.query q) (v.map ρ.key) := by
  simp [cursor, state, init]

private theorem recordedNext_cursor (ρ : Renaming Q Key Op Hint)
    (c : Cursor Q Key) (e : Event Q Key Op Hint) :
    recordedNext (cursor ρ c) (event ρ e) = cursor ρ (recordedNext c e) := by
  cases e with
  | mk r d =>
    cases d <;> rfl

private theorem state_injective (ρ : Renaming Q Key Op Hint)
    (hinj : Function.Injective ρ.query) : Function.Injective (state ρ) := by
  intro s₁ s₂ h
  cases s₁
  cases s₂
  simp only [state, State.mk.injEq] at h
  simp only [State.mk.injEq]
  exact ⟨hinj h.1, Finset.map_injective ρ.key h.2.1, Finset.map_injective ρ.key h.2.2⟩

private theorem cursor_injective (ρ : Renaming Q Key Op Hint)
    (hinj : Function.Injective ρ.query) : Function.Injective (cursor ρ) := by
  intro c₁ c₂ h
  cases c₁
  cases c₂
  simp only [cursor, Cursor.mk.injEq] at h
  exact congrArg₂ Cursor.mk (state_injective ρ hinj h.1) h.2

private theorem decision_injective (ρ : Renaming Q Key Op Hint)
    (hinj : Function.Injective ρ.query) : Function.Injective (decision ρ) := by
  intro d₁ d₂ h
  cases d₁ <;> cases d₂ <;> simp only [decision, Decision.reject.injEq, Decision.accept.injEq,
    reduceCtorEq] at h
  · exact congrArg Decision.reject h
  · exact congrArg₂ Decision.accept (Finset.map_injective ρ.op h.1)
      (state_injective ρ hinj h.2)

/-! ### Gate transport -/

theorem gateTransport (ρ : Renaming Q Key Op Hint) (E F : Env Q Key Op Hint)
    [DecidableEq Key] [DecidableEq Op] : GateTransport ρ E F := by
  intro hC s r
  obtain ⟨hA, hOps, hEnum, hPlan⟩ := hC
  cases r with
  | invalid =>
    simp [gate, reply, decision]
  | candidate t h =>
    simp only [gate, reply, state]
    rw [hA]
    cases ha : E.analyze t with
    | none =>
      simp [decision]
    | some w =>
      simp only [Option.map_some, Finset.card_map, ← Finset.map_inter]
      by_cases hprog : w.card ≥ s.V.card
      · simp [hprog, decision]
      · simp only [hprog, ↓reduceIte]
        by_cases hreg : (w ∩ s.H).card ≠ 0
        · simp [hreg, decision]
        · simp only [hreg, ↓reduceIte]
          rw [hEnum, List.find?_map]
          simp only [Function.comp_def, Finset.card_map, hOps, Finset.map_subset_map, hPlan]
          cases hfind : (E.enumerate s.q t h).find? (fun L =>
              decide (0 < L.card) && decide (L ⊆ E.candidateOps s.q) &&
                E.planCheck s.q t L) with
          | none =>
            simp [decision]
          | some L =>
            simp only [Option.map_some, decision, state, Decision.accept.injEq, State.mk.injEq,
              true_and]
            rw [Finset.map_union, Finset.map_sdiff]

/-! ### Run transport -/

private theorem advance_transport (ρ : Renaming Q Key Op Hint) (E F : Env Q Key Op Hint)
    [DecidableEq Key] [DecidableEq Op] (hC : Compatible ρ E F)
    (c : Cursor Q Key) (r : Reply Q Hint) :
    advance F (cursor ρ c) (reply ρ r) =
      (event ρ (advance E c r).1, cursor ρ (advance E c r).2) := by
  simp only [advance, event, cursor, Prod.mk.injEq]
  refine ⟨?_, ?_⟩
  · simp [gateTransport ρ E F hC c.state r]
  · have hg := gateTransport ρ E F hC c.state r
    have hrec := recordedNext_cursor ρ c ⟨r, gate E c.state r⟩
    simpa [cursor, event, hg] using hrec

private theorem drive_transport (ρ : Renaming Q Key Op Hint) (E F : Env Q Key Op Hint)
    [DecidableEq Key] [DecidableEq Op] (hC : Compatible ρ E F)
    (K : Nat) (P P' : Proposer Q Key Op Hint) (hP : Coupled ρ P P') :
    ∀ (n : Nat) (c : Cursor Q Key) (es : List (Event Q Key Op Hint)),
      drive F K P' n (cursor ρ c) (es.map (event ρ)) = result ρ (drive E K P n c es) := by
  intro n
  induction n with
  | zero =>
    intro c es
    simp only [drive, result, cursor, state, Finset.card_map]
  | succ n ih =>
    intro c es
    simp only [drive, cursor, state, Finset.card_map]
    by_cases h0 : c.state.V.card = 0
    · simp [h0, result, cursor, state]
    · simp only [h0, ↓reduceIte]
      by_cases hK : c.j ≥ K
      · simp [hK, result, cursor, state]
      · simp only [hK, ↓reduceIte]
        have hcoup : P' ⟨⟨ρ.query c.state.q, c.state.V.map ρ.key, c.state.H.map ρ.key⟩, c.j⟩
            (es.map (event ρ)) = reply ρ (P c es) := hP c es
        rw [hcoup]
        have hadv := advance_transport ρ E F hC c (P c es)
        simp only [cursor, state] at hadv
        rw [hadv]
        have hmap : es.map (event ρ) ++ [event ρ (advance E c (P c es)).1] =
            (es ++ [(advance E c (P c es)).1]).map (event ρ) := by
          simp
        rw [hmap]
        exact ih (advance E c (P c es)).2 (es ++ [(advance E c (P c es)).1])

theorem runTransport (ρ : Renaming Q Key Op Hint) (E F : Env Q Key Op Hint)
    [DecidableEq Key] [DecidableEq Op] : RunTransport ρ E F := by
  intro hC K q P P' hP
  unfold run
  rw [hC.1]
  cases ha : E.analyze q with
  | none =>
    simp
  | some v =>
    simp only [Option.map_some, Finset.card_map]
    rw [← cursor_init ρ q v]
    simpa using drive_transport ρ E F hC K P P' hP (K * v.card) (init q v) []

/-! ### Replay transport and reflection -/

private theorem replayFrom_transport (ρ : Renaming Q Key Op Hint) (E F : Env Q Key Op Hint)
    [DecidableEq Key] [DecidableEq Op] [DecidableEq Q] [DecidableEq Hint]
    (hC : Compatible ρ E F) (K : Nat) :
    ∀ (es : List (Event Q Key Op Hint)) (c d : Cursor Q Key),
      replayFrom E K c es = some d →
      replayFrom F K (cursor ρ c) (es.map (event ρ)) = some (cursor ρ d) := by
  intro es
  induction es with
  | nil =>
    intro c d h
    simp only [replayFrom, Option.some.injEq] at h
    subst h
    rfl
  | cons e es ih =>
    intro c d h
    simp only [List.map_cons]
    unfold replayFrom at h ⊢
    by_cases hstop : c.state.V.card = 0 ∨ c.j ≥ K
    · rw [if_pos hstop] at h
      cases h
    · rw [if_neg hstop] at h
      have hstop' : ¬ ((cursor ρ c).state.V.card = 0 ∨ (cursor ρ c).j ≥ K) := by
        simpa [cursor, state] using hstop
      rw [if_neg hstop']
      have hadv := advance_transport ρ E F hC c e.reply
      simp only [event] at hadv ⊢
      rw [hadv]
      dsimp only at h ⊢
      by_cases heq : e = (advance E c e.reply).1
      · rw [if_pos heq] at h
        have heq' : event ρ e = event ρ (advance E c e.reply).1 := congrArg (event ρ) heq
        simp only [event] at heq'
        rw [if_pos heq']
        exact ih (advance E c e.reply).2 d h
      · rw [if_neg heq] at h
        cases h

theorem replayTransport (ρ : Renaming Q Key Op Hint) (E F : Env Q Key Op Hint)
    [DecidableEq Key] [DecidableEq Op] [DecidableEq Q] [DecidableEq Hint] :
    ReplayTransport ρ E F := by
  intro hC K q z hrep
  unfold replay at hrep ⊢
  rw [hC.1]
  cases ha : E.analyze q with
  | none =>
    simp [ha] at hrep
  | some v =>
    simp only [ha, Option.map_some, result] at hrep ⊢
    cases hrf : replayFrom E K (init q v) z.log with
    | none =>
      simp [hrf] at hrep
    | some c =>
      simp only [hrf, Bool.and_eq_true, decide_eq_true_eq] at hrep
      obtain ⟨hlast, htag⟩ := hrep
      rw [← cursor_init ρ q v, replayFrom_transport ρ E F hC K z.log (init q v) c hrf]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨congrArg (cursor ρ) hlast, ?_⟩
      cases hz : z.tag <;> simp only [hz, decide_eq_true_eq, cursor, state, Finset.card_map] at htag ⊢
      · exact htag
      · exact htag

private theorem replayFrom_reflect (ρ : Renaming Q Key Op Hint) (E F : Env Q Key Op Hint)
    [DecidableEq Key] [DecidableEq Op] [DecidableEq Q] [DecidableEq Hint]
    (hC : Compatible ρ E F) (hinj : Function.Injective ρ.query) (K : Nat) :
    ∀ (es : List (Event Q Key Op Hint)) (c d₂ : Cursor Q Key),
      replayFrom F K (cursor ρ c) (es.map (event ρ)) = some d₂ →
      ∃ d, replayFrom E K c es = some d ∧ d₂ = cursor ρ d := by
  intro es
  induction es with
  | nil =>
    intro c d₂ h
    simp only [List.map_nil, replayFrom, Option.some.injEq] at h
    exact ⟨c, rfl, h.symm⟩
  | cons e es ih =>
    intro c d₂ h
    simp only [List.map_cons] at h
    unfold replayFrom at h ⊢
    by_cases hstop : c.state.V.card = 0 ∨ c.j ≥ K
    · have hstop' : (cursor ρ c).state.V.card = 0 ∨ (cursor ρ c).j ≥ K := by
        simpa [cursor, state] using hstop
      rw [if_pos hstop'] at h
      cases h
    · have hstop' : ¬ ((cursor ρ c).state.V.card = 0 ∨ (cursor ρ c).j ≥ K) := by
        simpa [cursor, state] using hstop
      rw [if_neg hstop'] at h
      rw [if_neg hstop]
      have hadv := advance_transport ρ E F hC c e.reply
      have hrep_eq : (event ρ e).reply = reply ρ e.reply := rfl
      rw [hrep_eq, hadv] at h
      dsimp only at h ⊢
      by_cases heq' : event ρ e = event ρ (advance E c e.reply).1
      · rw [if_pos heq'] at h
        have hdec_eq : decision ρ e.decision = decision ρ (advance E c e.reply).1.decision :=
          congrArg Event.decision heq'
        have hdec : e.decision = (advance E c e.reply).1.decision :=
          decision_injective ρ hinj hdec_eq
        have heq : e = (advance E c e.reply).1 := by
          cases e with
          | mk er ed =>
            simp only [advance] at hdec ⊢
            exact congrArg (Event.mk er) hdec
        rw [if_pos heq]
        exact ih (advance E c e.reply).2 d₂ h
      · rw [if_neg heq'] at h
        cases h

theorem replayReflection (ρ : Renaming Q Key Op Hint) (E F : Env Q Key Op Hint)
    [DecidableEq Key] [DecidableEq Op] [DecidableEq Q] [DecidableEq Hint] :
    ReplayReflection ρ E F := by
  intro hC hinj K q z hrep
  unfold replay at hrep ⊢
  rw [hC.1] at hrep
  cases ha : E.analyze q with
  | none =>
    simp [ha] at hrep
  | some v =>
    simp only [ha, Option.map_some, result] at hrep ⊢
    rw [← cursor_init ρ q v] at hrep
    cases hrf₂ : replayFrom F K (cursor ρ (init q v)) (z.log.map (event ρ)) with
    | none =>
      simp [hrf₂] at hrep
    | some d₂ =>
      simp only [hrf₂, Bool.and_eq_true, decide_eq_true_eq] at hrep
      obtain ⟨hlast₂, htag₂⟩ := hrep
      obtain ⟨d, hrf, hd₂⟩ := replayFrom_reflect ρ E F hC hinj K z.log (init q v) d₂ hrf₂
      rw [hrf]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      have hlast : d = z.last := cursor_injective ρ hinj (hd₂.symm.trans hlast₂)
      refine ⟨hlast, ?_⟩
      cases hz : z.tag <;> simp only [hz, decide_eq_true_eq] at htag₂ ⊢
      · simpa [hd₂, cursor, state] using htag₂
      · simpa [hd₂, cursor, state] using htag₂

end PostSQLFix.Extensions.Transport.Proofs
