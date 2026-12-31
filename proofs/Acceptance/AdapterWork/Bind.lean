import Adapter
import AdapterWork.Scope

namespace AdapterWork.Bind
open Adapter Adapter.Scope Adapter.Bind

theorem split_scan (a : Name) (s : Source) (ys : List Entry) :
    ∀ xs : List Entry, a ∉ xs.map Prod.fst →
      (xs ++ (a,s) :: ys).takeWhile (fun e => decide (e.1 ≠ a)) = xs ∧
      (xs ++ (a,s) :: ys).find? (fun e => decide (e.1 = a)) = some (a,s)
  | [], _ => by simp
  | x :: xs, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    obtain ⟨h1, h2⟩ := split_scan a s ys xs h.2
    have hx : x.1 ≠ a := fun e => h.1 e.symm
    refine ⟨?_, ?_⟩
    · rw [List.cons_append, List.takeWhile_cons_of_pos (by simp [hx]), h1]
    · rw [List.cons_append, List.find?_cons_of_neg (by simp [hx]), h2]

theorem split_locate (p : Path) (xs : List Entry) (a : Name) (s : Source) (ys : List Entry)
    (h : a ∉ xs.map Prod.fst) : locate ⟨p, xs ++ [(a,s)] ++ ys⟩ a = some (role xs s) := by
  obtain ⟨h1, h2⟩ := split_scan a s ys xs h
  simp only [locate, List.append_assoc, List.cons_append, List.nil_append] at h1 h2 ⊢
  rw [h1, h2]
  rfl

theorem first_split (a : Name) : ∀ l : List Entry, a ∈ l.map Prod.fst →
    ∃ xs s ys, l = xs ++ [(a,s)] ++ ys ∧ a ∉ xs.map Prod.fst
  | [], h => by simp at h
  | (b, t) :: l, h => by
    by_cases hb : b = a
    · subst hb
      exact ⟨[], t, l, by simp, by simp⟩
    · have h' : a ∈ l.map Prod.fst := by
        simp only [List.map_cons, List.mem_cons] at h
        rcases h with h | h
        · exact absurd h.symm hb
        · exact h
      obtain ⟨xs, s, ys, e, hn⟩ := first_split a l h'
      refine ⟨(b,t) :: xs, s, ys, by simp [e], ?_⟩
      simp only [List.map_cons, List.mem_cons, not_or]
      exact ⟨fun e => hb e.symm, hn⟩

theorem locate_none (b : Block) (a : Name) : locate b a = none ↔ a ∉ b.entries.map Prod.fst := by
  simp only [locate, Option.map_eq_none_iff, List.find?_eq_none, decide_eq_true_eq,
    List.mem_map, not_exists, not_and]

theorem key_shape (r : Path) (a c : Name) : ∀ fs : List Frame,
    key r a c fs = .unresolved r a c ∨ ∃ p k, key r a c fs = .bound r p k c
  | [] => Or.inl rfl
  | f :: fs => by
    simp only [key]
    split
    · exact key_shape r a c fs
    · split
      · exact Or.inl rfl
      · split
        · split
          · exact Or.inr ⟨_, _, rfl⟩
          · exact Or.inl rfl
        · exact key_shape r a c fs

theorem key_skip (r : Path) (a c : Name) (f : Frame) (fs : List Frame) (ha : a ≠ "")
    (hn : a ∉ (slots f).map Prod.fst) : key r a c (f :: fs) = key r a c fs := by
  simp only [key]
  split
  · rfl
  · simp [pick, ha, hn]

theorem key_witness (r : Path) (a c : Name) : ∀ (fs : List Frame) (p : Path) (k : Role),
    key r a c fs = .bound r p k c →
      ∃ f ∈ fs, ∃ x ∈ (slots f).map Prod.fst, f.block.path = p ∧ locate f.block x = some k
  | [], p, k, h => by simp [key] at h
  | f :: fs, p, k, h => by
    simp only [key] at h
    split at h
    · obtain ⟨g, hg, x, hx, h1, h2⟩ := key_witness r a c fs p k h
      exact ⟨g, List.mem_cons_of_mem _ hg, x, hx, h1, h2⟩
    · split at h
      · cases h
      · rename_i x _
        split at h
        · rename_i hx
          split at h
          · rename_i k' hk
            cases h
            exact ⟨f, List.mem_cons_self, x, hx, rfl, hk⟩
          · cases h
        · obtain ⟨g, hg, y, hy, h1, h2⟩ := key_witness r a c fs p k h
          exact ⟨g, List.mem_cons_of_mem _ hg, y, hy, h1, h2⟩

theorem key_prefix (r : Path) (a c : Name) (ha : a ≠ "") : ∀ (fs gs : List Frame),
    (∀ f ∈ fs, a ∉ (slots f).map Prod.fst) → key r a c (fs ++ gs) = key r a c gs
  | [], gs, _ => rfl
  | f :: fs, gs, h => by
    rw [List.cons_append, key_skip r a c f _ ha (h f List.mem_cons_self)]
    exact key_prefix r a c ha fs gs (fun g hg => h g (List.mem_cons_of_mem _ hg))

theorem key_hit (r : Path) (a c : Name) (f : Frame) (fs gs : List Frame) (ha : a ≠ "")
    (hm : a ∈ (slots f).map Prod.fst) : key r a c (f :: fs) = key r a c (f :: gs) := by
  have hne : slots f ≠ [] := by
    intro h
    rw [h] at hm
    simp at hm
  simp only [key]
  rw [if_neg hne, if_neg hne]
  simp [pick, ha, hm]

theorem targets : Adapter.Bind.Targets where
  baseOrdinal := by intro xs t; rfl
  derivedOrdinal := by intro xs p; rfl
  selfJoin := by
    intro xs a t ys h
    simp only [role, List.filter_append, List.length_append, Role.physical.injEq,
      true_and] at h
    simp [physical] at h
    omega
  skipDerived := by
    intro xs a p t
    simp [role, physical]
  splitLocate := by
    intro p xs a s ys h
    exact split_locate p xs a s ys h
  absent := locate_none
  freshSuffix := by
    intro b a k ys h
    have hm : a ∈ b.entries.map Prod.fst := by
      by_cases hm : a ∈ b.entries.map Prod.fst
      · exact hm
      · rw [(locate_none b a).2 hm] at h
        cases h
    obtain ⟨xs, s, zs, e, hn⟩ := first_split a b.entries hm
    have h1 : locate b a = some (role xs s) := by
      have := split_locate b.path xs a s zs hn
      rw [← e] at this
      exact this
    have h2 : locate {b with entries := b.entries ++ ys} a = some (role xs s) := by
      have := split_locate b.path xs a s (zs ++ ys) hn
      rw [← List.append_assoc, ← e] at this
      exact this
    rw [h2, ← h1, h]
  emptyFrames := by intro r a c; rfl
  skipHidden := by
    intro r a c f fs ha hn
    exact key_skip r a c f fs ha hn
  nearest := by
    intro r a c f fs k ha hm hk
    have hne : slots f ≠ [] := by
      intro h
      rw [h] at hm
      simp at hm
    simp only [key]
    rw [if_neg hne]
    simp [pick, ha, hm, hk]
  qualifiedPrefix := by
    intro r a c fs gs ha h
    exact key_prefix r a c ha fs gs h
  bareSingle := by
    intro r c f fs e k hs hk
    simp only [key]
    rw [hs]
    simp [pick, hk]
  bareAmbiguous := by
    intro r c f fs h
    simp only [key]
    generalize slots f = xs at h ⊢
    match xs, h with
    | e1 :: e2 :: t, _ => simp [pick]
  bareSkip := by
    intro r c f fs h
    simp only [key]
    rw [if_pos h]
  witness := by
    intro r a c fs p k h
    exact key_witness r a c fs p k h
  shadow := by
    intro r a c f fs gs ha hm
    exact key_hit r a c f fs gs ha hm
  sameRole := by
    intro r a b c p s fs gs ha hb
    simp [key, slots, pick, ha, hb, locate, List.takeWhile, List.find?]
  readerSeparated := by
    intro r q a b c d fs gs h
    rcases key_shape r a c fs with h1 | ⟨p1, k1, h1⟩ <;>
      rcases key_shape q b d gs with h2 | ⟨p2, k2, h2⟩ <;>
      rw [h1, h2] at h <;> cases h <;> rfl
  fieldSeparated := by
    intro r q a b c d fs gs h
    rcases key_shape r a c fs with h1 | ⟨p1, k1, h1⟩ <;>
      rcases key_shape q b d gs with h2 | ⟨p2, k2, h2⟩ <;>
      rw [h1, h2] at h <;> cases h <;> rfl
  ownerSeparated := by
    intro r p q k c h
    cases h
    rfl
  barrierStable := by
    intro r a c xs f ys
    rw [AdapterWork.Scope.collect_barrier]
  collisionExample := by
    refine ⟨[], "x", "c", ⟨⟨[], [("x", .base "t")]⟩, ["x"]⟩,
      ⟨⟨[], [("x", .base "t"), ("y", .base "u")]⟩, ["x"]⟩, ?_⟩
    decide

end AdapterWork.Bind
