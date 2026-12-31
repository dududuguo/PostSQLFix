import FrontierLab.Pruning
import FrontierLab.Work.Dominance
set_option autoImplicit false
namespace FrontierLab.Cache.Proof
open Suite PostSQLFix.Transport Recovery Dominance

theorem refl : ∀ p, Covers p p := by
  intro p
  exact ⟨rfl, rfl, FrontierLab.Dominance.Proof.refl p.src⟩

theorem trans : ∀ p q r, Covers p q → Covers q r → Covers p r := by
  intro p q r ⟨ho1, hr1, hs1⟩ ⟨ho2, hr2, hs2⟩
  exact ⟨ho1.trans ho2, hr1.trans hr2, FrontierLab.Dominance.Proof.trans _ _ _ hs1 hs2⟩

theorem anti : ∀ p q, Covers p q → Covers q p → p = q := by
  intro p q ⟨ho1, hr1, hs1⟩ ⟨_, _, hs2⟩
  have hsrc : p.src = q.src := FrontierLab.Dominance.Proof.antisymm p.src q.src hs1 hs2
  cases p
  cases q
  dsimp only at ho1 hr1 hsrc
  subst ho1 hr1 hsrc
  rfl

theorem reject : ∀ E p q, Bad E p → Covers p q → Bad E q := by
  intro E p q hbad ⟨ho, hr, hs⟩
  unfold Bad at hbad ⊢
  rw [← ho, ← hr]
  exact FrontierLab.Dominance.Proof.contrapositive E p.src q.src p.offer p.receipt hs hbad

theorem negative : ∀ E cs q, Trust E cs → Hit cs q → Bad E q := by
  intro E cs q htrust ⟨p, hp, hcov⟩
  exact reject E p q (htrust p hp) hcov

theorem noWinnerLost : ∀ E cs (q : Fact) t, Trust E cs →
    accept E q.src q.offer q.receipt = some t → ¬ Hit cs q := by
  intro E cs q t htrust hacc hhit
  have hbad : Bad E q := negative E cs q htrust hhit
  unfold Bad at hbad
  rw [hbad] at hacc
  cases hacc

theorem exactly : ∀ cs p q, Hit (insertFact cs p) q ↔ Hit cs q ∨ Covers p q := by
  classical
  intro cs p q
  by_cases h : Hit cs p
  · simp only [insertFact, if_pos h]
    constructor
    · exact Or.inl
    · rintro (hq | hpq)
      · exact hq
      · rcases h with ⟨r, hr, hrp⟩
        exact ⟨r, hr, FrontierLab.Cache.Proof.trans r p q hrp hpq⟩
  · simp only [insertFact, if_neg h]
    constructor
    · rintro ⟨r, hr, hrq⟩
      rcases List.mem_cons.mp hr with rfl | hr'
      · exact Or.inr hrq
      · exact Or.inl ⟨r, (List.mem_filter.mp hr').1, hrq⟩
    · rintro (⟨r, hrcs, hrq⟩ | hpq)
      · by_cases hpr : Covers p r
        · exact ⟨p, List.mem_cons_self, FrontierLab.Cache.Proof.trans p r q hpr hrq⟩
        · exact ⟨r, List.mem_cons_of_mem p (List.mem_filter.mpr ⟨hrcs, decide_eq_true_eq.mpr hpr⟩), hrq⟩
      · exact ⟨p, List.mem_cons_self, hpq⟩

theorem subset : ∀ cs p, insertFact cs p ⊆ p::cs := by
  intro cs p x hx
  by_cases h : Hit cs p
  · simp only [insertFact, if_pos h] at hx
    exact List.mem_cons_of_mem p hx
  · simp only [insertFact, if_neg h] at hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem p (List.mem_filter.mp hx').1

theorem reduced : ∀ cs p, Reduced cs → Reduced (insertFact cs p) := by
  classical
  intro cs p hred
  by_cases h : Hit cs p
  · simp only [insertFact, if_pos h]
    exact hred
  · simp only [insertFact, if_neg h]
    unfold Reduced at hred ⊢
    rw [List.pairwise_cons]
    refine ⟨?_, hred.filter _⟩
    intro q hq
    rcases List.mem_filter.mp hq with ⟨hqcs, hnotcov⟩
    refine ⟨decide_eq_true_eq.mp hnotcov, ?_⟩
    intro hqp
    exact h ⟨q, hqcs, hqp⟩

theorem descent : ∀ cs p, ¬ Hit cs p → (∃ q ∈ cs, Covers p q) →
    (insertFact cs p).length ≤ cs.length := by
  classical
  intro cs p hnot ⟨q, hqcs, hpq⟩
  simp only [insertFact, if_neg hnot, List.length_cons]
  have hlt : (cs.filter (fun x => decide (¬ Covers p x))).length < cs.length := by
    rw [List.length_filter_lt_length_iff_exists]
    refine ⟨q, hqcs, ?_⟩
    simp [hpq]
  omega

theorem fold : ∀ cs (xs : List Fact) q, Hit (xs.foldl insertFact cs) q ↔ Hit cs q ∨ Hit xs q := by
  intro cs xs q
  induction xs generalizing cs with
  | nil =>
    simp only [List.foldl_nil]
    constructor
    · exact Or.inl
    · rintro (h | ⟨p, hp, _⟩)
      · exact h
      · cases hp
  | cons x rest ih =>
    simp only [List.foldl_cons]
    rw [ih (insertFact cs x), exactly cs x q]
    constructor
    · rintro ((hcs | hxq) | ⟨p, hp, hpq⟩)
      · exact Or.inl hcs
      · exact Or.inr ⟨x, List.mem_cons_self, hxq⟩
      · exact Or.inr ⟨p, List.mem_cons_of_mem x hp, hpq⟩
    · rintro (hcs | ⟨p, hp, hpq⟩)
      · exact Or.inl (Or.inl hcs)
      · rcases List.mem_cons.mp hp with rfl | hprest
        · exact Or.inl (Or.inr hpq)
        · exact Or.inr ⟨p, hprest, hpq⟩

theorem normalizeExact : ∀ cs q, Hit (normalize cs) q ↔ Hit cs q := by
  intro cs q
  unfold normalize
  rw [fold [] cs q]
  constructor
  · rintro (⟨p, hp, _⟩ | h)
    · cases hp
    · exact h
  · exact Or.inr

private theorem fold_subset : ∀ (cs xs : List Fact), xs.foldl insertFact cs ⊆ cs ++ xs := by
  intro cs xs
  induction xs generalizing cs with
  | nil =>
    intro p hp
    simpa using hp
  | cons x rest ih =>
    intro p hp
    have h1 : p ∈ insertFact cs x ++ rest := ih (insertFact cs x) hp
    rcases List.mem_append.mp h1 with h1 | h1
    · rcases List.mem_cons.mp (subset cs x h1) with rfl | hcs
      · exact List.mem_append_right cs List.mem_cons_self
      · exact List.mem_append_left _ hcs
    · exact List.mem_append_right cs (List.mem_cons_of_mem x h1)

private theorem normalize_subset : ∀ cs, normalize cs ⊆ cs := by
  intro cs p hp
  simpa using fold_subset [] cs hp

theorem normalizeTrusted : ∀ E cs, Trust E cs → Trust E (normalize cs) := by
  intro E cs htrust p hp
  exact htrust p (normalize_subset cs hp)

private theorem fold_reduced : ∀ (cs xs : List Fact), Reduced cs → Reduced (xs.foldl insertFact cs) := by
  intro cs xs
  induction xs generalizing cs with
  | nil =>
    intro h
    exact h
  | cons x rest ih =>
    intro h
    exact ih (insertFact cs x) (reduced cs x h)

theorem normalizeReduced : ∀ cs, Reduced (normalize cs) := by
  intro cs
  exact fold_reduced [] cs List.Pairwise.nil

private theorem reduced_eq_of_covers : ∀ cs, Reduced cs → ∀ p ∈ cs, ∀ q ∈ cs, Covers p q → p = q := by
  intro cs
  induction cs with
  | nil =>
    intro _ p hp
    cases hp
  | cons x rest ih =>
    intro hred p hp q hq hpq
    rw [Reduced, List.pairwise_cons] at hred
    rcases hred with ⟨hx, hrest⟩
    rcases List.mem_cons.mp hp with rfl | hpr <;> rcases List.mem_cons.mp hq with rfl | hqr
    · rfl
    · exact absurd hpq (hx q hqr).1
    · exact absurd hpq (hx p hpr).2
    · exact ih hrest p hpr q hqr hpq

private theorem reduced_nodup : ∀ cs, Reduced cs → cs.Nodup := by
  intro cs hred
  exact hred.imp (by
    intro a b h hab
    subst hab
    exact h.1 (FrontierLab.Cache.Proof.refl a))

theorem minimum : ∀ cs p, p ∈ normalize cs ↔
    p ∈ cs ∧ ∀ q ∈ cs, Covers q p → p = q := by
  intro cs p
  constructor
  · intro hp
    refine ⟨normalize_subset cs hp, ?_⟩
    intro q hqcs hqp
    have hhit : Hit (normalize cs) q :=
      (normalizeExact cs q).mpr ⟨q, hqcs, FrontierLab.Cache.Proof.refl q⟩
    rcases hhit with ⟨r, hrn, hrq⟩
    have hrp : Covers r p := FrontierLab.Cache.Proof.trans r q p hrq hqp
    have hreq : r = p :=
      reduced_eq_of_covers (normalize cs) (normalizeReduced cs) r hrn p hp hrp
    subst hreq
    exact FrontierLab.Cache.Proof.anti r q hrq hqp
  · rintro ⟨hpcs, hmin⟩
    have hhit : Hit (normalize cs) p :=
      (normalizeExact cs p).mpr ⟨p, hpcs, FrontierLab.Cache.Proof.refl p⟩
    rcases hhit with ⟨r, hrn, hrp⟩
    have hpeq : p = r := hmin r (normalize_subset cs hrn) hrp
    rwa [hpeq]

theorem permutation : ∀ cs ds, List.Perm cs ds → List.Perm (normalize cs) (normalize ds) := by
  intro cs ds hperm
  rw [List.perm_ext_iff_of_nodup (reduced_nodup _ (normalizeReduced cs))
    (reduced_nodup _ (normalizeReduced ds))]
  intro p
  rw [minimum cs p, minimum ds p]
  have hmem : ∀ x, x ∈ cs ↔ x ∈ ds := fun x => hperm.mem_iff
  simp only [hmem]

theorem idempotent : ∀ cs, List.Perm (normalize (normalize cs)) (normalize cs) := by
  intro cs
  rw [List.perm_ext_iff_of_nodup (reduced_nodup _ (normalizeReduced _))
    (reduced_nodup _ (normalizeReduced _))]
  intro p
  rw [minimum (normalize cs) p]
  constructor
  · exact And.left
  · intro hp
    exact ⟨hp, fun q hq hqp =>
      (reduced_eq_of_covers (normalize cs) (normalizeReduced cs) q hq p hp hqp).symm⟩

theorem merge : ∀ cs ds, List.Perm (normalize (normalize cs ++ normalize ds)) (normalize (cs ++ ds)) := by
  intro cs ds
  rw [List.perm_ext_iff_of_nodup (reduced_nodup _ (normalizeReduced _))
    (reduced_nodup _ (normalizeReduced _))]
  intro p
  rw [minimum (normalize cs ++ normalize ds) p, minimum (cs ++ ds) p]
  constructor
  · rintro ⟨hp, hmin⟩
    have hp' : p ∈ cs ++ ds := by
      rcases List.mem_append.mp hp with h | h
      · exact List.mem_append_left ds (normalize_subset cs h)
      · exact List.mem_append_right cs (normalize_subset ds h)
    refine ⟨hp', ?_⟩
    intro q hq hqp
    have hhit : Hit (normalize cs ++ normalize ds) q := by
      rcases List.mem_append.mp hq with hqcs | hqds
      · obtain ⟨r, hr, hrq⟩ :=
          (normalizeExact cs q).mpr ⟨q, hqcs, FrontierLab.Cache.Proof.refl q⟩
        exact ⟨r, List.mem_append_left _ hr, hrq⟩
      · obtain ⟨r, hr, hrq⟩ :=
          (normalizeExact ds q).mpr ⟨q, hqds, FrontierLab.Cache.Proof.refl q⟩
        exact ⟨r, List.mem_append_right _ hr, hrq⟩
    rcases hhit with ⟨r, hr, hrq⟩
    have hrp : Covers r p := FrontierLab.Cache.Proof.trans r q p hrq hqp
    have hpr : p = r := hmin r hr hrp
    subst hpr
    exact FrontierLab.Cache.Proof.anti p q hrq hqp
  · rintro ⟨hp, hmin⟩
    have hp' : p ∈ normalize cs ++ normalize ds := by
      rcases List.mem_append.mp hp with hpcs | hpds
      · refine List.mem_append_left _ ((minimum cs p).mpr ⟨hpcs, ?_⟩)
        intro q hqcs hqp
        exact hmin q (List.mem_append_left ds hqcs) hqp
      · refine List.mem_append_right _ ((minimum ds p).mpr ⟨hpds, ?_⟩)
        intro q hqds hqp
        exact hmin q (List.mem_append_right cs hqds) hqp
    refine ⟨hp', ?_⟩
    intro q hq hqp
    have hq' : q ∈ cs ++ ds := by
      rcases List.mem_append.mp hq with h | h
      · exact List.mem_append_left ds (normalize_subset cs h)
      · exact List.mem_append_right cs (normalize_subset ds h)
    exact hmin q hq' hqp

theorem targets : Goals :=
  ⟨FrontierLab.Cache.Proof.refl, FrontierLab.Cache.Proof.trans, FrontierLab.Cache.Proof.anti,
    FrontierLab.Cache.Proof.reject, FrontierLab.Cache.Proof.negative,
    FrontierLab.Cache.Proof.noWinnerLost, FrontierLab.Cache.Proof.exactly,
    FrontierLab.Cache.Proof.subset, FrontierLab.Cache.Proof.reduced,
    FrontierLab.Cache.Proof.descent, FrontierLab.Cache.Proof.fold,
    FrontierLab.Cache.Proof.normalizeExact, FrontierLab.Cache.Proof.normalizeTrusted,
    FrontierLab.Cache.Proof.normalizeReduced, FrontierLab.Cache.Proof.minimum,
    FrontierLab.Cache.Proof.permutation, FrontierLab.Cache.Proof.idempotent,
    FrontierLab.Cache.Proof.merge⟩

end FrontierLab.Cache.Proof
