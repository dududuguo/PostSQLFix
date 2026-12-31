import Fidelity.Ledger
import FrontierLab.Work.Dominance
set_option autoImplicit false
namespace Fidelity.Ledger.Proof
open Suite PostSQLFix.Transport FrontierLab Recovery

theorem support : ∀ t x, read t x = none ↔ x ∉ domain t := by
  intro t x
  simp only [read, domain, Option.map_eq_none_iff, List.find?_eq_none, beq_iff_eq,
    List.mem_toFinset, List.mem_map, not_exists, not_and]

theorem entry : ∀ t x k, read t x = some k → (x,k) ∈ t := by
  intro t x k h
  unfold read at h
  rcases Option.map_eq_some_iff.mp h with ⟨p, hfind, rfl⟩
  have hmem : p ∈ t := List.mem_of_find?_eq_some hfind
  have hfst_b := List.find?_some hfind
  have hfst : p.1 = x := beq_iff_eq.mp hfst_b
  rcases p with ⟨a, b⟩
  dsimp only at hfst
  subst hfst
  exact hmem

theorem functional : ∀ t, consistent t ↔ ∀ x k, (x,k) ∈ t → read t x = some k := by
  intro t
  constructor
  · intro hc x k hmem
    have hdom : x ∈ domain t := by
      simp only [domain, List.mem_toFinset, List.mem_map]
      exact ⟨(x, k), hmem, rfl⟩
    cases h : read t x with
    | none => exact absurd hdom ((support t x).mp h)
    | some k' =>
      have hmem' : (x, k') ∈ t := entry t x k' h
      have heq : k' = k := hc x k' k hmem' hmem
      rw [heq]
  · intro hf x a b ha hb
    have h1 := hf x a ha
    have h2 := hf x b hb
    rw [h1] at h2
    exact Option.some.inj h2

theorem ext : ∀ t u, same t u = true ↔ read t = read u := by
  intro t u
  constructor
  · intro h
    funext x
    unfold same at h
    rw [List.all_eq_true] at h
    by_cases hx : x ∈ domain t ∨ x ∈ domain u
    · have hmem : x ∈ (t ++ u).map Prod.fst := by
        simp only [List.map_append, List.mem_append]
        rcases hx with ht | hu
        · exact Or.inl (List.mem_toFinset.mp ht)
        · exact Or.inr (List.mem_toFinset.mp hu)
      exact beq_iff_eq.mp (h x hmem)
    · push Not at hx
      rw [(support t x).mpr hx.1, (support u x).mpr hx.2]
  · intro h
    simp [same, h]

theorem perm : ∀ t u, consistent t → t.Perm u → same t u := by
  intro t u hc hp
  have hcu : consistent u := by
    intro x a b ha hb
    exact hc x a b (hp.mem_iff.mpr ha) (hp.mem_iff.mpr hb)
  refine (ext t u).mpr ?_
  funext x
  cases ht : read t x with
  | none =>
    have hnt : x ∉ domain t := (support t x).mp ht
    have hnu : x ∉ domain u := by
      intro hu
      apply hnt
      simp only [domain, List.mem_toFinset, List.mem_map] at hu ⊢
      rcases hu with ⟨p, hpm, rfl⟩
      exact ⟨p, hp.mem_iff.mpr hpm, rfl⟩
    exact ((support u x).mpr hnu).symm
  | some k =>
    have hmem : (x, k) ∈ u := hp.mem_iff.mp (entry t x k ht)
    exact ((functional u).mp hcu x k hmem).symm

private theorem read_cons (t : Table) (x k y : Nat) :
    read ((x, k) :: t) y = if y = x then some k else read t y := by
  unfold read
  rw [List.find?_cons]
  by_cases h : y = x
  · subst h
    simp
  · have hne : (x == y) = false := beq_false_of_ne (Ne.symm h)
    simp [h, hne]

theorem update : ∀ t x k, (bind t x k).map read = lock (read t) x k := by
  intro t x k
  unfold bind lock
  cases h : read t x with
  | none =>
    simp only [Option.map_some]
    congr 1
    funext y
    exact read_cons t x k y
  | some y =>
    by_cases hy : y = k
    · simp [hy]
    · simp [hy]

theorem preserves : ∀ t x k u, consistent t → bind t x k = some u → consistent u := by
  intro t x k u hc hb
  unfold bind at hb
  cases h : read t x with
  | none =>
    rw [h] at hb
    cases hb
    intro y a b ha hb'
    simp only [List.mem_cons, Prod.mk.injEq] at ha hb'
    rcases ha with ⟨hyx, rfl⟩ | hat
    · rcases hb' with ⟨_, rfl⟩ | hbt
      · rfl
      · exfalso
        subst hyx
        apply (support t y).mp h
        simp only [domain, List.mem_toFinset, List.mem_map]
        exact ⟨(y, b), hbt, rfl⟩
    · rcases hb' with ⟨hyx, rfl⟩ | hbt
      · exfalso
        subst hyx
        apply (support t y).mp h
        simp only [domain, List.mem_toFinset, List.mem_map]
        exact ⟨(y, a), hat, rfl⟩
      · exact hc y a b hat hbt
  | some y =>
    rw [h] at hb
    by_cases hy : y = k
    · simp only [hy, ↓reduceIte, Option.some.injEq] at hb
      subst hb
      exact hc
    · simp [hy] at hb

theorem split : ∀ t xs ys, applyLocks t (xs ++ ys) = (applyLocks t xs).bind (fun u => applyLocks u ys) := by
  intro t xs ys
  exact List.foldlM_append

private theorem consistent_of_mem_iff {t u : Table} (h : ∀ p, p ∈ t ↔ p ∈ u) :
    consistent t ↔ consistent u := by
  constructor
  · intro hc x a b ha hb
    exact hc x a b ((h _).mpr ha) ((h _).mpr hb)
  · intro hc x a b ha hb
    exact hc x a b ((h _).mp ha) ((h _).mp hb)

theorem possible : ∀ t xs, consistent t → ((applyLocks t xs).isSome = true ↔ consistent (t ++ xs)) := by
  intro t xs
  induction xs generalizing t with
  | nil =>
    intro hc
    simp [applyLocks, hc]
  | cons p rest ih =>
    intro hc
    rcases p with ⟨x, k⟩
    unfold applyLocks
    rw [List.foldlM_cons]
    change ((bind t x k).bind (fun u => applyLocks u rest)).isSome = true ↔
      consistent (t ++ (x, k) :: rest)
    cases h : read t x with
    | none =>
      have hbind : bind t x k = some ((x, k) :: t) := by simp [bind, h]
      rw [hbind, Option.bind_some]
      have hc' : consistent ((x, k) :: t) := preserves t x k ((x, k) :: t) hc hbind
      rw [ih ((x, k) :: t) hc']
      exact consistent_of_mem_iff (fun q => by simp only [List.mem_append, List.mem_cons]; tauto)
    | some y =>
      have hxy : (x, y) ∈ t := entry t x y h
      by_cases hy : y = k
      · subst hy
        have hbind : bind t x y = some t := by simp [bind, h]
        rw [hbind, Option.bind_some, ih t hc]
        refine consistent_of_mem_iff (fun q => ?_)
        simp only [List.mem_append, List.mem_cons]
        constructor
        · rintro (hq | hq)
          · exact Or.inl hq
          · exact Or.inr (Or.inr hq)
        · rintro (hq | rfl | hq)
          · exact Or.inl hq
          · exact Or.inl hxy
          · exact Or.inr hq
      · have hbind : bind t x k = none := by simp [bind, h, hy]
        rw [hbind, Option.bind_none]
        simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
        intro hcon
        exact hy (hcon x y k (List.mem_append_left _ hxy) (List.mem_append_right _ (List.mem_cons_self ..)))

theorem effect : ∀ t xs u, applyLocks t xs = some u → ∀ x, read u x = (read t x).or (read xs x) := by
  intro t xs
  induction xs generalizing t with
  | nil =>
    intro u h x
    simp [applyLocks] at h
    subst h
    simp [read]
  | cons p rest ih =>
    intro u h x
    rcases p with ⟨a, k⟩
    unfold applyLocks at h
    rw [List.foldlM_cons] at h
    obtain ⟨t1, hbind, hrest⟩ := Option.bind_eq_some_iff.mp h
    have hih := ih t1 u hrest x
    rw [hih, read_cons]
    unfold bind at hbind
    cases hta : read t a with
    | none =>
      rw [hta] at hbind
      cases hbind
      rw [read_cons]
      by_cases hxa : x = a
      · subst hxa
        simp [hta]
      · simp [hxa]
    | some y =>
      rw [hta] at hbind
      by_cases hy : y = k
      · simp only [hy, ↓reduceIte, Option.some.injEq] at hbind
        subst hbind hy
        by_cases hxa : x = a
        · subst hxa
          simp [hta]
        · simp [hxa]
      · simp [hy] at hbind

private theorem lock_comm (m : PostSQLFix.Transport.Map) (p q : Nat × Nat) :
    (lock m p.1 p.2).bind (fun m1 => lock m1 q.1 q.2) =
    (lock m q.1 q.2).bind (fun m1 => lock m1 p.1 p.2) := by
  rcases p with ⟨a, k⟩
  rcases q with ⟨b, j⟩
  dsimp only
  unfold lock
  by_cases hab : a = b
  · subst hab
    cases hm : m a with
    | none =>
      simp only [Option.bind_some, ↓reduceIte]
      by_cases hkj : k = j
      · subst hkj
        simp
      · have hjk : j ≠ k := Ne.symm hkj
        simp [hkj, hjk]
    | some v =>
      by_cases hvk : v = k
      · subst hvk
        by_cases hvj : v = j
        · subst hvj
          simp [hm]
        · simp [hm, hvj]
      · by_cases hvj : v = j
        · subst hvj
          simp [hm, hvk]
        · simp [hvk, hvj]
  · have hba : b ≠ a := Ne.symm hab
    cases hma : m a with
    | none =>
      cases hmb : m b with
      | none =>
        simp only [Option.bind_some, hab, hba, ↓reduceIte, hma, hmb, Option.some.injEq]
        funext y
        by_cases hyb : y = b <;> by_cases hya : y = a <;> simp [hyb, hya, hab, hba]
      | some w =>
        by_cases hwj : w = j
        · simp [hwj, hba, hmb, hma]
        · simp [hwj, hba, hmb]
    | some v =>
      cases hmb : m b with
      | none =>
        by_cases hvk : v = k
        · simp [hvk, hab, hma, hmb]
        · simp [hvk, hab, hma]
      | some w =>
        by_cases hvk : v = k <;> by_cases hwj : w = j <;> simp [hvk, hwj, hma, hmb]

private theorem map_applyLocks (t : Table) (xs : Table) :
    (applyLocks t xs).map read = xs.foldlM (fun acc p => lock acc p.1 p.2) (read t) := by
  induction xs generalizing t with
  | nil => rfl
  | cons p rest ih =>
    unfold applyLocks
    rw [List.foldlM_cons, List.foldlM_cons]
    have hu := update t p.1 p.2
    cases hbind : bind t p.1 p.2 with
    | none =>
      rw [hbind] at hu
      rw [← hu]
      rfl
    | some u =>
      rw [hbind] at hu
      rw [← hu]
      simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some]
      exact ih u

private theorem foldlM_lock_perm {xs ys : Table} (hp : xs.Perm ys) :
    ∀ m : PostSQLFix.Transport.Map,
      xs.foldlM (fun acc p => lock acc p.1 p.2) m =
      ys.foldlM (fun acc p => lock acc p.1 p.2) m := by
  induction hp with
  | nil =>
    intro m
    rfl
  | cons p _ ih =>
    intro m
    rw [List.foldlM_cons, List.foldlM_cons]
    cases lock m p.1 p.2 with
    | none => rfl
    | some m1 => exact ih m1
  | swap q p rest =>
    intro m
    simp only [List.foldlM_cons, Option.bind_eq_bind, ← Option.bind_assoc]
    rw [lock_comm m p q]
  | trans _ _ ih1 ih2 =>
    intro m
    exact (ih1 m).trans (ih2 m)

theorem commute : ∀ t xs ys, xs.Perm ys → (applyLocks t xs).map read = (applyLocks t ys).map read := by
  intro t xs ys hp
  rw [map_applyLocks, map_applyLocks]
  exact foldlM_lock_perm hp (read t)

theorem sim : ∀ a b, le a b = true ↔ Dominance.Sim (view a) (view b) := by
  intro a b
  unfold le Dominance.Sim Dominance.Weaker view
  simp only [Bool.and_eq_true, beq_iff_eq, ext, List.all_eq_true, List.contains_eq_mem,
    decide_eq_true_eq, Finset.subset_iff, List.mem_toFinset]
  tauto

theorem exact : ∀ a b, (le a b = true ∧ le b a = true) ↔ view a = view b := by
  intro a b
  rw [sim, sim]
  constructor
  · rintro ⟨hab, hba⟩
    exact FrontierLab.Dominance.Proof.antisymm (view a) (view b) hab hba
  · intro h
    rw [h]
    exact ⟨FrontierLab.Dominance.Proof.refl (view b), FrontierLab.Dominance.Proof.refl (view b)⟩

theorem preserved : ∀ a b, le a b → active (view a).ledger = active (view b).ledger := by
  intro a b h
  have hsim : Dominance.Sim (view a) (view b) := (sim a b).mp h
  exact FrontierLab.Dominance.Proof.activeEq (view a).ledger (view b).ledger hsim.2.2.2

theorem ambiguity : ∃ t u : Table, t.Perm u ∧ ¬ consistent t ∧ read t ≠ read u := by
  refine ⟨[(0, 1), (0, 2)], [(0, 2), (0, 1)], List.Perm.swap (0, 2) (0, 1) [], ?_, ?_⟩
  · intro hc
    have h := hc 0 1 2 (by simp) (by simp)
    omega
  · intro h
    have h0 := congrFun h 0
    simp [read] at h0

theorem hidden : ∃ x y : Data, x.raw = y.raw ∧ x.retired = y.retired ∧
    active (view x).ledger = active (view y).ledger ∧
    consistent x.locks ∧ consistent y.locks ∧ le x y = false ∧
    ∃ i k, (bind x.locks i k).isSome ∧ bind y.locks i k = none := by
  let q : Tree := Tree.tip ⟨"", []⟩
  refine ⟨⟨q, q, none, [1], [], []⟩, ⟨q, q, none, [1], [(5, 6)], []⟩,
    rfl, rfl, ?_, ?_, ?_, ?_, 5, 7, rfl, rfl⟩
  · simp [view, active, keys, key, read]
  · simp [consistent]
  · intro a b c h1 h2
    simp only [List.mem_singleton, Prod.mk.injEq] at h1 h2
    omega
  · simp [le, same, read]

theorem targets : Goals :=
  ⟨Fidelity.Ledger.Proof.support, Fidelity.Ledger.Proof.entry, Fidelity.Ledger.Proof.functional,
    Fidelity.Ledger.Proof.ext, Fidelity.Ledger.Proof.perm, Fidelity.Ledger.Proof.update,
    Fidelity.Ledger.Proof.preserves, Fidelity.Ledger.Proof.split, Fidelity.Ledger.Proof.possible,
    Fidelity.Ledger.Proof.effect, Fidelity.Ledger.Proof.commute, Fidelity.Ledger.Proof.sim,
    Fidelity.Ledger.Proof.exact, Fidelity.Ledger.Proof.preserved, Fidelity.Ledger.Proof.ambiguity,
    Fidelity.Ledger.Proof.hidden⟩

end Fidelity.Ledger.Proof
