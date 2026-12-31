import Adapter
import AdapterWork.Lists
import AdapterWork.Identity

namespace AdapterWork.Ledger
open Adapter Adapter.Identity Adapter.Ledger

theorem read_none (m : Map) (k : Key) : Ledger.read m k = none ↔ k ∉ Domain m := by
  simp only [Ledger.read, Domain, Option.map_eq_none_iff, List.find?_eq_none, decide_eq_true_eq,
    List.mem_map, not_exists, not_and]

theorem read_mem (m : Map) (k v : Key) (h : Ledger.read m k = some v) : (k, v) ∈ m := by
  simp only [Ledger.read, Option.map_eq_some_iff] at h
  obtain ⟨e, he, rfl⟩ := h
  have h1 := List.find?_some he
  have h2 := List.mem_of_find?_eq_some he
  simp only [decide_eq_true_eq] at h1
  rw [← h1]
  exact h2

theorem domain_of_read (m : Map) (k v : Key) (h : Ledger.read m k = some v) : k ∈ Domain m :=
  List.mem_map.2 ⟨(k, v), read_mem m k v h, rfl⟩

theorem exists_read (m : Map) (k : Key) (h : k ∈ Domain m) : ∃ v, Ledger.read m k = some v := by
  cases hr : Ledger.read m k with
  | none => exact absurd h ((read_none m k).1 hr)
  | some v => exact ⟨v, rfl⟩

theorem read_some : ∀ (m : Map) (k v : Key), (Domain m).Nodup → (Ledger.read m k = some v ↔ (k, v) ∈ m)
  | [], k, v, _ => by simp [Ledger.read]
  | (k', v') :: m, k, v, h => by
    simp only [Domain, List.map_cons, List.nodup_cons] at h
    by_cases hk : k' = k
    · subst hk
      have hn : (k', v) ∉ m := fun hm => h.1 (List.mem_map.2 ⟨_, hm, rfl⟩)
      simp [Ledger.read, hn, eq_comm]
    · have ih := read_some m k v h.2
      have e : Ledger.read ((k', v') :: m) k = Ledger.read m k := by
        simp [Ledger.read, hk]
      rw [e, ih]
      simp only [List.mem_cons, Prod.mk.injEq]
      constructor
      · exact Or.inr
      · rintro (⟨h1, _⟩ | h1)
        · exact absurd h1.symm hk
        · exact h1

theorem read_perm (m n : Map) (h : (Domain m).Nodup) (hp : m.Perm n) : Ledger.read m = Ledger.read n := by
  have hn : (Domain n).Nodup := (hp.map Prod.fst).nodup_iff.1 h
  funext k
  cases hm : Ledger.read m k with
  | none =>
    have : k ∉ Domain n := fun hk => (read_none m k).1 hm ((hp.map Prod.fst).mem_iff.2 hk)
    exact ((read_none n k).2 this).symm
  | some v =>
    have : (k, v) ∈ n := hp.mem_iff.1 ((read_some m k v h).1 hm)
    exact ((read_some n k v hn).2 this).symm

theorem subset_true (xs ys : List Key) : subset xs ys = true ↔ ∀ k ∈ xs, k ∈ ys := by
  simp [subset, List.all_eq_true]

theorem raw_exact (i : Input) : sameRaw i = true ↔ Same i.previous i.accepted := by
  simp only [sameRaw, Bool.and_eq_true, subset_true, Same]
  constructor
  · rintro ⟨h1, h2⟩ k
    exact ⟨h2 k, h1 k⟩
  · intro h
    exact ⟨fun k hk => (h k).2 hk, fun k hk => (h k).1 hk⟩

theorem retains_exact (i : Input) : retains i = true ↔ Extends (Ledger.read i.locked) (Ledger.read i.staged) := by
  simp only [retains, List.all_eq_true, decide_eq_true_eq]
  constructor
  · intro h k v hk
    rw [← h k (domain_of_read _ k v hk)]
    exact hk
  · intro h k hk
    obtain ⟨v, hv⟩ := exists_read _ k hk
    rw [hv, h k v hv]

theorem stable_exact (i : Input) :
    stableRaw i = true ↔ Stable (Ledger.read i.locked) (Ledger.read i.staged) i.accepted := by
  simp [stableRaw, Stable, List.all_eq_true]

theorem old_mem (i : Input) (h : sameRaw i = true) (v : Key) :
    v ∈ oldKeys i ↔ v ∈ keys (Ledger.read i.locked) i.accepted := by
  have hs := (raw_exact i).1 h
  unfold oldKeys
  rw [AdapterWork.Identity.mem_keys, AdapterWork.Identity.mem_keys]
  constructor
  · rintro ⟨x, hx, e⟩
    exact ⟨x, (hs x).1 hx, e⟩
  · rintro ⟨x, hx, e⟩
    exact ⟨x, (hs x).2 hx, e⟩

theorem old_len (i : Input) (h : sameRaw i = true) :
    (oldKeys i).length = (keys (Ledger.read i.locked) i.accepted).length :=
  (AdapterWork.Identity.keys_perm _ _ _ ((raw_exact i).1 h)).length_eq

theorem fresh_exact (i : Input) (h : sameRaw i = true) :
    supported i = true ↔ Fresh (Ledger.read i.locked) (Ledger.read i.staged) i.accepted i.proposed i.retired := by
  simp only [supported, List.all_eq_true]
  constructor
  · intro H k v h1 h2
    have hk := H k (domain_of_read _ k v h2)
    rw [h1, h2] at hk
    simp only [decide_eq_true_eq] at hk
    obtain ⟨a1, a2, a3, a4⟩ := hk
    exact ⟨a1, a2, (old_mem i h v).1 a3, a4⟩
  · intro F k _
    split
    · rename_i v h1 h2
      obtain ⟨a1, a2, a3, a4⟩ := F k v h1 h2
      simp only [decide_eq_true_eq]
      exact ⟨a1, a2, (old_mem i h v).2 a3, a4⟩
    · rfl

theorem fast_path (i : Input) (hl : (Domain i.locked).Nodup) (hs : (Domain i.staged).Nodup)
    (hr : retains i = true) (hlen : i.locked.length = i.staged.length) : supported i = true := by
  have hE := (retains_exact i).1 hr
  have sub : ∀ k ∈ Domain i.locked, k ∈ Domain i.staged := by
    intro k hk
    obtain ⟨v, hv⟩ := exists_read _ k hk
    exact domain_of_read _ k v (hE k v hv)
  have back := AdapterWork.Lists.subset_back _ _ hl hs sub (by simp [Domain, hlen])
  simp only [supported, List.all_eq_true]
  intro k hk
  split
  · rename_i v h1 _
    exact absurd (back k hk) ((read_none _ k).1 h1)
  · rfl

theorem veto_exact (i : Input) : safe i = true ↔ Disjoint i.retired (newKeys i) := by
  simp [safe, Disjoint, List.all_eq_true]

theorem refine_exact (i : Input) : check i = true ↔ Gate (before i) i.previous (after i) := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
    refine ⟨(raw_exact i).1 h1, (retains_exact i).1 h2, (stable_exact i).1 h3,
      (fresh_exact i h1).1 h4, (veto_exact i).1 h5, ?_⟩
    show (newKeys i).length < (keys (Ledger.read i.locked) i.accepted).length
    rw [← old_len i h1]
    exact h6
  · rintro ⟨g1, g2, g3, g4, g5, g6⟩
    have h1 : sameRaw i = true := (raw_exact i).2 g1
    refine ⟨⟨⟨⟨⟨h1, (retains_exact i).2 g2⟩, (stable_exact i).2 g3⟩,
      (fresh_exact i h1).2 g4⟩, (veto_exact i).2 g5⟩, ?_⟩
    rw [old_len i h1]
    exact g6

theorem exact_update (i : Input) (h : check i = true) : Step (before i) (commit i) := by
  have g := (refine_exact i).1 h
  have h1 : sameRaw i = true := by
    simp only [check, Bool.and_eq_true] at h
    exact h.1.1.1.1.1
  refine ⟨⟨fun _ => Iff.rfl, g.2⟩, ?_⟩
  intro k
  show k ∈ i.retired ++ (oldKeys i).filter (fun k => decide (k ∉ newKeys i)) ↔
    k ∈ i.retired ∨ (k ∈ keys (Ledger.read i.locked) i.accepted ∧ k ∉ newKeys i)
  rw [List.mem_append, List.mem_filter, old_mem i h1, decide_eq_true_eq]

theorem run_true (i : Input) (h : check i = true) : run i = commit i := by
  simp [run, h]

theorem run_false (i : Input) (h : check i = false) : run i = before i := by
  simp [run, h]

theorem targets : Adapter.Ledger.Targets where
  support := read_none
  permutation := read_perm
  rawExact := raw_exact
  retainsExact := retains_exact
  stableExact := stable_exact
  freshExact := fresh_exact
  fastPath := fast_path
  vetoExact := veto_exact
  refine := refine_exact
  exactUpdate := exact_update
  exactRun := by
    intro i
    constructor
    · intro h
      rw [run_true i h]
      exact exact_update i h
    · intro hs
      cases h : check i with
      | true => rfl
      | false =>
        rw [run_false i h] at hs
        exact absurd hs (AdapterWork.Identity.no_phantom _ _ (fun _ => Iff.rfl))
  rollback := run_false
  acceptedOrSame := by
    intro i
    cases h : check i with
    | true =>
      rw [run_true i h]
      exact .next (.refl _) (exact_update i h)
    | false =>
      rw [run_false i h]
      exact .refl _
  reorder := by
    intro i m n hl hs hpm hpn
    have em : Ledger.read m = Ledger.read i.locked := (read_perm i.locked m hl hpm).symm
    have en : Ledger.read n = Ledger.read i.staged := (read_perm i.staged n hs hpn).symm
    simp only [check, sameRaw, retains, stableRaw, supported, safe, oldKeys, newKeys, em, en, Domain]
    rw [(hpm.map Prod.fst).symm.all_eq, (hpn.map Prod.fst).symm.all_eq]
    rfl
  rejectedLock := by
    intro i k v h hk _
    rw [run_false i h]
    exact hk

end AdapterWork.Ledger
