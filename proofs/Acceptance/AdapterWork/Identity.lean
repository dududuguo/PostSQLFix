import Adapter
import AdapterWork.Lists

namespace AdapterWork.Identity
open Adapter Adapter.Identity

theorem mem_keys (k : Key) (m : Locks) (xs : List Key) :
    k ∈ keys m xs ↔ ∃ x ∈ xs, canon m x = k := by
  simp [keys, List.mem_eraseDups, List.mem_map]

theorem nodup_keys (m : Locks) (xs : List Key) : (keys m xs).Nodup :=
  AdapterWork.Lists.nodup_eraseDups _

theorem canon_mem (m : Locks) (x : Key) (xs : List Key) (h : x ∈ xs) :
    canon m x ∈ keys m xs :=
  (mem_keys _ m xs).2 ⟨x, h, rfl⟩

theorem keys_perm (m : Locks) (xs ys : List Key) (h : Same xs ys) :
    (keys m xs).Perm (keys m ys) := by
  apply AdapterWork.Lists.perm_of_nodup_of_mem (nodup_keys m xs) (nodup_keys m ys)
  intro k
  rw [mem_keys, mem_keys]
  constructor
  · rintro ⟨x, hx, e⟩
    exact ⟨x, (h x).1 hx, e⟩
  · rintro ⟨x, hx, e⟩
    exact ⟨x, (h x).2 hx, e⟩

theorem keys_stable (m n : Locks) (xs : List Key) (h : Stable m n xs) : keys m xs = keys n xs := by
  unfold keys
  rw [List.map_congr_left (fun k hk => h k hk)]

theorem canon_extends (m n : Locks) (k v : Key) (h : Extends m n) (hk : m k = some v) :
    canon n k = v := by
  simp [canon, h k v hk]

theorem step_clean (s t : State) (h : Step s t) : Disjoint t.history (keys t.locks t.active) := by
  obtain ⟨⟨_, _, _, _, hD, _⟩, hH⟩ := h
  intro k hk ht
  rcases (hH k).1 ht with h1 | ⟨_, h2⟩
  · exact hD k hk h1
  · exact h2 hk

theorem step_len (s t : State) (h : Step s t) :
    (keys t.locks t.active).length < (keys s.locks s.active).length := h.1.2.2.2.2.2

theorem step_history (s t : State) (h : Step s t) (k : Key) (hk : k ∈ s.history) :
    k ∈ t.history := (h.2 k).2 (Or.inl hk)

theorem reach_extends {s t : State} (h : Reach s t) : Extends s.locks t.locks := by
  induction h with
  | refl => exact fun _ _ h => h
  | next _ h2 ih => exact fun k v hk => h2.1.2.1 k v (ih k v hk)

theorem reach_history {s t : State} (h : Reach s t) : ∀ k, k ∈ s.history → k ∈ t.history := by
  induction h with
  | refl => exact fun _ h => h
  | next _ h2 ih => exact fun k hk => step_history _ _ h2 k (ih k hk)

theorem reach_clean {s t : State} (h : Reach s t) : Disjoint s.history (keys s.locks s.active) →
    Disjoint t.history (keys t.locks t.active) := by
  induction h with
  | refl => exact fun h => h
  | next _ h2 _ => exact fun _ => step_clean _ _ h2

theorem reach_len {s t : State} (h : Reach s t) :
    (keys t.locks t.active).length ≤ (keys s.locks s.active).length := by
  induction h with
  | refl => exact Nat.le_refl _
  | next _ h2 ih => exact Nat.le_trans (Nat.le_of_lt (step_len _ _ h2)) ih

theorem reach_trans {s t u : State} (h : Reach s t) (h' : Reach t u) : Reach s u := by
  induction h' with
  | refl => exact h
  | next _ h2 ih => exact .next ih h2

theorem locked_never_returns (s t u : State) (k v : Key) (h : Step s t) (hr : Reach t u)
    (hk : t.locks k = some v) (hv : v ∈ t.history) : k ∉ u.active := by
  intro hu
  have h1 : canon u.locks k = v := canon_extends _ _ k v (reach_extends hr) hk
  have h2 : v ∈ u.history := reach_history hr v hv
  have h3 : v ∈ keys u.locks u.active := h1 ▸ canon_mem u.locks k u.active hu
  exact reach_clean hr (step_clean s t h) v h3 h2

theorem no_phantom (s t : State) (hs : Same s.active t.active) : ¬Step s t := by
  intro h
  have hL := step_len s t h
  have e1 : keys s.locks s.active = keys t.locks s.active := keys_stable _ _ _ h.1.2.2.1
  have e2 := (keys_perm t.locks s.active t.active hs).length_eq
  rw [e1, e2] at hL
  exact Nat.lt_irrefl _ hL

theorem targets : Adapter.Identity.Targets where
  recursiveFirst := by intro i b k; rfl
  bindingFirst := by intro b k; rfl
  diagnosticNoise := by intro b k l; rfl
  bindingDistinct := by intro b c k l; simp [raw]
  disjointTags := by intro i b k; simp [raw]
  groupingScope := by intro t c p q a h; cases h; rfl
  unlocked := by intro m k h; simp [canon, h]
  flat := by intro m k v h; simp [canon, h]
  membership := mem_keys
  noDuplicates := nodup_keys
  quotient := keys_perm
  stableCount := keys_stable
  lockPersistence := canon_extends
  freshSupported := by
    intro s prev t k v h hs ht
    exact h.2.2.2.1 k v hs ht
  rawRequired := by
    intro s prev t hn h
    exact hn h.1
  historyVeto := by
    intro s prev t k hk ht h
    exact h.2.2.2.2.1 k ht hk
  noRelabel := by
    intro s prev t k h hk
    exact h.2.2.1 k hk
  terminal := by
    intro s t hs h
    have hL := step_len s t h
    rw [hs] at hL
    simp [keys] at hL
  descent := step_len
  exactRetire := by
    intro s t k h hk
    rw [h.2 k]
    constructor
    · rintro (h1 | h1)
      · exact absurd h1 hk
      · exact h1
    · exact Or.inr
  reachLocks := fun _ _ h => reach_extends h
  reachHistory := fun _ _ k h hk => reach_history h k hk
  reachClean := fun _ _ h hd => reach_clean h hd
  lockedNeverReturns := locked_never_returns
  noCycle := by
    intro s t h hr
    have := reach_len hr
    have := step_len s t h
    omega
  noPhantomProgress := no_phantom
  rawMismatchExample := by
    let m : Locks := fun k => if k = .slot 1 then some (.slot 0) else none
    have ks : keys m [.slot 0] = [.slot 0] := by decide
    have kx : keys m [.slot 1] = [.slot 0] := by decide
    have kn : keys m [] = [] := rfl
    refine ⟨⟨[.slot 0], m, []⟩, ⟨[], m, [.slot 0]⟩, [.slot 1], ?_, ?_, ?_⟩
    · exact kx.trans ks.symm
    · refine ⟨⟨fun _ => Iff.rfl, fun _ _ h => h, fun _ _ => rfl, ?_, ?_, ?_⟩, ?_⟩
      · intro k v h1 h2
        simp only at h1 h2
        rw [h1] at h2
        cases h2
      · intro k hk
        simp only [kn] at hk
        cases hk
      · simp only [ks, kn]
        decide
      · intro k
        simp only [ks, kn]
        simp
    · intro h
      have := (h.1 (.slot 1)).1 (by simp)
      simp at this
  moveExample := by
    let m : Locks := fun k => if k = .slot 1 then some (.slot 0) else none
    have ks : keys (fun _ => none) [.slot 0, .slot 2] = [.slot 0, .slot 2] := by decide
    have kt : keys m [.slot 1] = [.slot 0] := by decide
    refine ⟨⟨[.slot 0, .slot 2], fun _ => none, []⟩, ⟨[.slot 1], m, [.slot 2]⟩,
      .slot 0, .slot 1, by decide, by simp, rfl, by simp, by decide, rfl, rfl, ?_, by decide⟩
    refine ⟨⟨fun _ => Iff.rfl, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · intro k v h
      cases h
    · intro k hk
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl <;> decide
    · intro k v _ h2
      simp only [m] at h2
      by_cases hk : k = .slot 1
      · subst hk
        simp at h2
        subst h2
        simp only [ks, kt]
        decide
      · simp [hk] at h2
    · intro k _ h
      cases h
    · simp only [ks, kt]
      decide
    · intro k
      simp only [ks, kt]
      simp only [List.mem_cons, List.not_mem_nil, or_false, false_or]
      constructor
      · rintro rfl
        decide
      · rintro ⟨h1 | h1, h2⟩
        · exact absurd h1 h2
        · exact h1
  replacementAllowed := by
    have ks : keys (fun _ => none) [.slot 0, .slot 2] = [.slot 0, .slot 2] := by decide
    have kt : keys (fun _ => none) [.slot 3] = [.slot 3] := by decide
    refine ⟨⟨[.slot 0, .slot 2], fun _ => none, []⟩,
      ⟨[.slot 3], fun _ => none, [.slot 0, .slot 2]⟩, .slot 3, ?_, ?_, ?_⟩
    · refine ⟨⟨fun _ => Iff.rfl, fun _ _ h => h, fun _ _ => rfl, ?_, ?_, ?_⟩, ?_⟩
      · intro k v _ h2
        cases h2
      · intro k _ h
        cases h
      · simp only [ks, kt]
        decide
      · intro k
        simp only [ks, kt]
        simp only [List.mem_cons, List.not_mem_nil, or_false, false_or]
        constructor
        · rintro (rfl | rfl) <;> decide
        · rintro ⟨h1, _⟩
          exact h1
    · simp only [kt]
      decide
    · simp only [ks]
      decide

end AdapterWork.Identity
