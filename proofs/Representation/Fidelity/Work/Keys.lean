import Fidelity.Keys
set_option autoImplicit false
namespace Fidelity.Keys.Proof
open Suite PostSQLFix.Transport FrontierLab Recovery

private theorem idxOf_inj_of_mem {α : Type*} [BEq α] [LawfulBEq α] :
    ∀ {l : List α} {a b : α}, a ∈ l → b ∈ l → l.idxOf a = l.idxOf b → a = b
  | [], _, _, ha, _, _ => nomatch ha
  | x :: xs, a, b, ha, hb, h => by
    by_cases hax : x = a <;> by_cases hbx : x = b
    · exact hax.symm.trans hbx
    · subst hax
      simp [hbx] at h
    · subst hbx
      simp [hax] at h
    · simp [hax, hbx] at h
      have ha' : a ∈ xs := (List.mem_cons.mp ha).resolve_left (Ne.symm hax)
      have hb' : b ∈ xs := (List.mem_cons.mp hb).resolve_left (Ne.symm hbx)
      exact idxOf_inj_of_mem ha' hb' h

private theorem idxOf_append_of_mem_left {α : Type*} [BEq α] [LawfulBEq α] :
    ∀ {l r : List α} {a : α}, a ∈ l → (l ++ r).idxOf a = l.idxOf a
  | [], _, _, ha => nomatch ha
  | x :: xs, r, a, ha => by
    by_cases hax : x = a
    · simp [hax]
    · have ha' : a ∈ xs := (List.mem_cons.mp ha).resolve_left (Ne.symm hax)
      simp [hax, idxOf_append_of_mem_left ha']

theorem edgeEq : ∀ c, Faithful c → ∀ s t u v, edge c s t = edge c u v ↔ s.lex = u.lex ∧ t.edit = v.edit := by
  intro c ⟨hs, he⟩ s t u v
  unfold edge
  simp only [Prod.mk.injEq, hs.eq_iff, he.eq_iff]

theorem lookup : ∀ xs f s, s ∈ xs → (∀ t ∈ xs, t.tree = s.tree → f t = f s) →
    byTree xs f s.tree = f s := by
  intro xs f s hs hf
  unfold byTree
  cases h : xs.find? (fun q => q.tree == s.tree) with
  | none =>
    have hne := List.find?_eq_none.mp h s hs
    exact absurd (beq_self_eq_true s.tree) hne
  | some q =>
    have hqmem : q ∈ xs := List.mem_of_find?_eq_some h
    have hqbeq := List.find?_some h
    have hqtree : q.tree = s.tree := beq_iff_eq.mp hqbeq
    simp only [Option.map_some, Option.getD_some]
    exact hf q hqmem hqtree

theorem construct : ∀ xs c, Factors xs → Agree c (compile c xs) xs := by
  intro xs c hfac s hs
  refine ⟨?_, ?_⟩
  · exact lookup xs (fun x => c.state x.lex) s hs (fun t ht htree =>
      congrArg c.state (hfac t ht s hs htree).1)
  · exact lookup xs (fun x => c.edit x.edit) s hs (fun t ht htree =>
      congrArg c.edit (hfac t ht s hs htree).2)

theorem necessary : ∀ xs c k, Faithful c → Agree c k xs → Factors xs := by
  intro xs c k ⟨hs, he⟩ hagree s hsm t htm htree
  have ⟨hs1, hs2⟩ := hagree s hsm
  have ⟨ht1, ht2⟩ := hagree t htm
  refine ⟨hs ?_, he ?_⟩
  · rw [← hs1, htree, ht1]
  · rw [← hs2, htree, ht2]

theorem iffExists : ∀ xs c, Faithful c → ((∃ k, Agree c k xs) ↔ Factors xs) := by
  intro xs c hfaith
  exact ⟨fun ⟨k, hk⟩ => necessary xs c k hfaith hk, fun hf => ⟨compile c xs, construct xs c hf⟩⟩

theorem unique : ∀ xs c k l, Agree c k xs → Agree c l xs → ∀ s ∈ xs,
    k.state s.tree = l.state s.tree ∧ k.edit s.tree = l.edit s.tree := by
  intro xs c k l hk hl s hs
  exact ⟨(hk s hs).1.trans (hl s hs).1.symm, (hk s hs).2.trans (hl s hs).2.symm⟩

theorem restrict : ∀ xs ys, xs ⊆ ys → Factors ys → Factors xs := by
  intro xs ys hsub hfac s hs t ht htree
  exact hfac s (hsub hs) t (hsub ht) htree

theorem union : ∀ xs ys, Factors xs → Factors ys →
    (Factors (xs ++ ys) ↔ ∀ s ∈ xs, ∀ t ∈ ys, s.tree = t.tree → s.lex = t.lex ∧ s.edit = t.edit) := by
  intro xs ys hxs hys
  constructor
  · intro h s hs t ht htree
    exact h s (List.mem_append_left ys hs) t (List.mem_append_right xs ht) htree
  · intro h s hs t ht htree
    rcases List.mem_append.mp hs with hs | hs <;> rcases List.mem_append.mp ht with ht | ht
    · exact hxs s hs t ht htree
    · exact h s hs t ht htree
    · have ⟨h1, h2⟩ := h t ht s hs htree.symm
      exact ⟨h1.symm, h2.symm⟩
    · exact hys s hs t ht htree

theorem projection : ∀ xs c k, Agree c k xs → ∀ s ∈ xs, ∀ t ∈ xs,
    (k.state s.tree,k.edit t.tree) = edge c s t := by
  intro xs c k hk s hs t ht
  exact Prod.ext (hk s hs).1 (hk t ht).2

theorem finite : ∀ xs s t, s ∈ xs → t ∈ xs → (localId xs s = localId xs t ↔ s.lex = t.lex) := by
  intro xs s t hs ht
  constructor
  · intro h
    exact idxOf_inj_of_mem (List.mem_map_of_mem hs) (List.mem_map_of_mem ht) h
  · intro h
    unfold localId
    rw [h]

theorem stable : ∀ xs ys s, s ∈ xs → localId (xs ++ ys) s = localId xs s := by
  intro xs ys s hs
  unfold localId
  rw [List.map_append]
  exact idxOf_append_of_mem_left (List.mem_map_of_mem hs)

theorem counter : bare.lex ≠ quoted.lex ∧ bare.edit = quoted.edit ∧ ¬ Factors [bare,quoted] := by
  have hne : bare.lex ≠ quoted.lex := by decide
  refine ⟨hne, rfl, ?_⟩
  intro hfac
  have ⟨hlex, _⟩ := hfac bare (by simp) quoted (by simp) rfl
  exact hne hlex

theorem unavoidable : ∀ k : Tree → Nat, ¬ (k bare.tree = localId [bare,quoted] bare ∧
    k quoted.tree = localId [bare,quoted] quoted) := by
  intro k ⟨h1, h2⟩
  have h01 : localId [bare,quoted] bare ≠ localId [bare,quoted] quoted := by decide
  have htree : bare.tree = quoted.tree := rfl
  rw [htree] at h1
  exact h01 (h1.symm.trans h2)

theorem chargeCollision : ∀ k : Tree → Nat, ∃ l : Limits,
    Meter.Fits l [localId [bare,quoted] bare] [localId [bare,quoted] quoted] ∧
    ¬ Meter.Fits l [k bare.tree] [k quoted.tree] := by
  intro k
  refine ⟨⟨1, 2, 1⟩, ?_, ?_⟩
  · have hb : localId [bare,quoted] bare = 0 := by decide
    have hq : localId [bare,quoted] quoted = 1 := by decide
    rw [hb, hq]
    refine ⟨by simp, by simp, ?_⟩
    intro i
    cases i with
    | zero => simp
    | succ n =>
      cases n with
      | zero => simp
      | succ m => simp
  · intro hfit
    have hcnt := hfit.2.2 (k bare.tree)
    have htree : bare.tree = quoted.tree := rfl
    rw [htree] at hcnt
    simp at hcnt

theorem targets : Goals :=
  ⟨Fidelity.Keys.Proof.edgeEq, Fidelity.Keys.Proof.lookup, Fidelity.Keys.Proof.construct,
   Fidelity.Keys.Proof.necessary, Fidelity.Keys.Proof.iffExists, Fidelity.Keys.Proof.unique,
   Fidelity.Keys.Proof.restrict, Fidelity.Keys.Proof.union, Fidelity.Keys.Proof.projection,
   Fidelity.Keys.Proof.finite, Fidelity.Keys.Proof.stable, Fidelity.Keys.Proof.counter,
   Fidelity.Keys.Proof.unavoidable, Fidelity.Keys.Proof.chargeCollision⟩

end Fidelity.Keys.Proof
