import FKBranchTargets
set_option autoImplicit false
namespace PostSQLFix.FKBranch.WitnessProofs
open PostSQLFix PostSQLFix.FKBranch PostSQLFix.ScopeCTE.Scope

private lemma userGrant_ticket (n : Nat) : UserGrant catalog0 sample (ticket n) := by
  unfold UserGrant
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [catalog0, ticket]
  · dsimp only [ticket]; decide
  · dsimp only [ticket]; decide
  · dsimp only [ticket, sample]; decide
  · dsimp only [ticket, sample]; decide
  · dsimp only [ticket]; decide
  · exact ⟨10, rfl⟩
  · exact ⟨11, rfl⟩

private lemma legal_pair : Legal catalog0 sample pair := by
  unfold Legal
  refine ⟨by decide, by decide, ?_⟩
  intro t ht
  simp only [pair, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact userGrant_ticket 2
  · exact userGrant_ticket 4

private lemma not_legal_dup : ¬Legal catalog0 sample [ticket 2, ticket 2] := by
  intro h
  exact absurd h.2.1 (by decide)

private lemma not_slotPlan_extra :
    ¬SlotPlan (blocks catalog0) sample (install (batch sample pair) (ticket 3)) pair.toFinset := by
  intro h
  have hnot : ¬Written (blocks catalog0) sample pair.toFinset 3 := by
    rintro ⟨op, hop, v, haddr, _⟩
    simp only [pair, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hop
    rcases hop with rfl | rfl <;> exact absurd haddr (by decide)
  have heq := h.2 3 hnot
  have hne :
      (blocks catalog0).read (install (batch sample pair) (ticket 3)) 3 ≠
        (blocks catalog0).read sample 3 := by
    decide
  exact hne heq

theorem witnesses : Witnesses := by
  unfold Witnesses
  refine ⟨legal_pair, not_legal_dup, rfl, rfl, not_slotPlan_extra, rfl, rfl, rfl, rfl, rfl, rfl⟩

end PostSQLFix.FKBranch.WitnessProofs
