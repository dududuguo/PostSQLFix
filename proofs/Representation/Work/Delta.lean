import Work.Representation
import Work.Local
import Work.RunLocal
set_option autoImplicit false
namespace Bridge.Work.Delta
open PostSQLFix Bridge Bridge.Work

theorem strict_current : ∀ db gs q t, strict db gs q t = true → current gs q t = true := by
  intro db gs q t h
  simp only [strict, Bool.and_eq_true] at h
  exact h.1.1.1.1.1

theorem strict_shape : ∀ db gs q t, strict db gs q t = true → Shape q t := by
  intro db gs q t h
  have hcur := strict_current db gs q t h
  simp only [current, Bool.and_eq_true, beq_iff_eq] at hcur
  exact (Rep.shapeExact q t).mp hcur.1.1.1

theorem strict_uniform : ∀ db gs q t, strict db gs q t = true → Uniform q t := by
  intro db gs q t h
  have hcur := strict_current db gs q t h
  simp only [current, Bool.and_eq_true] at hcur
  have hunif := (Loc.uniformIff (pairs q t)).mp hcur.2
  intro a b c hab hac
  exact hunif (a, b) ((Rep.positions q t a b).mpr hab) (a, c) ((Rep.positions q t a c).mpr hac) rfl

theorem strict_pairs : ∀ db gs q t, strict db gs q t = true →
    ∀ r s, Occurs q t r s → r = s ∨ (¬ Bound db (sources q) r ∧ Bound db (sources q) s) := by
  intro db gs q t h r s hocc
  simp only [strict, Bool.and_eq_true] at h
  have hp := List.all_eq_true.mp h.1.2 (r, s) ((Rep.positions q t r s).mpr hocc)
  simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, Bool.not_eq_true'] at hp
  rcases hp with rfl | ⟨hrf, hst⟩
  · exact Or.inl rfl
  · right
    refine ⟨fun hbr => ?_, (RunLoc.bindsIff db (sources q) s).mp hst⟩
    have hrt := (RunLoc.bindsIff db (sources q) r).mpr hbr
    rw [hrf] at hrt
    cases hrt

theorem strict_wellFormed : ∀ db gs q t, strict db gs q t = true →
    wellFormed db q = true ∧ wellFormed db t = true := by
  intro db gs q t h
  have hsh := strict_shape db gs q t h
  have hsrc := Rep.roleOrder q t hsh
  simp only [strict, Bool.and_eq_true] at h
  have hwfq : wellFormed db q = true := h.1.1.1.1.2
  refine ⟨hwfq, ?_⟩
  obtain ⟨_, _, hjoins, hitems, _, _⟩ := hsh
  simp only [wellFormed, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hwfq ⊢
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · cases hti : t.items.isEmpty with
    | false => rfl
    | true =>
      have htnil : t.items = [] := List.isEmpty_iff.mp hti
      have hqlen : q.items.length = 0 := by rw [hitems.1, htnil]; rfl
      have hqnil : q.items = [] := List.eq_nil_of_length_eq_zero hqlen
      have hqi : q.items.isEmpty = true := List.isEmpty_iff.mpr hqnil
      rw [hwfq.1.1.1] at hqi
      cases hqi
  · intro j hj
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hj
    have hi_lt : i < q.joins.length := hjoins.1 ▸ (List.getElem?_eq_some_iff.mp hi).1
    have hq_get : q.joins[i]? = some (q.joins[i]) := List.getElem?_eq_getElem hi_lt
    have hq_mem : q.joins[i] ∈ q.joins := List.getElem_mem hi_lt
    have hq_ne : q.joins[i].terms.isEmpty = false := hwfq.1.1.2 (q.joins[i]) hq_mem
    have htlen : q.joins[i].terms.length = j.terms.length := (hjoins.2 i _ j hq_get hi).2.2
    cases hji : j.terms.isEmpty with
    | false => rfl
    | true =>
      have hjnil : j.terms = [] := List.isEmpty_iff.mp hji
      have hqlen : q.joins[i].terms.length = 0 := by rw [htlen, hjnil]; rfl
      have hqnil : q.joins[i].terms = [] := List.eq_nil_of_length_eq_zero hqlen
      have hqi : q.joins[i].terms.isEmpty = true := List.isEmpty_iff.mpr hqnil
      rw [hq_ne] at hqi
      cases hqi
  · rw [← hsrc]
    exact hwfq.1.2
  · rw [← hsrc]
    exact hwfq.2

theorem strict_inScope : ∀ db gs q t, strict db gs q t = true →
    inScope q = true ∧ inScope t = true := by
  intro db gs q t h
  simp only [strict, Bool.and_eq_true] at h
  exact ⟨h.1.1.1.2, h.1.1.2⟩

theorem strict_joinsOK : ∀ db gs q t, strict db gs q t = true → joinsOK q t = true := by
  intro db gs q t h
  simp only [strict, Bool.and_eq_true] at h
  exact h.2

theorem refs_eq_of_occurs : ∀ q t, Shape q t → (∀ r s, Occurs q t r s → r = s) → q = t := by
  intro q t hsh h
  apply Rep.reconstruct q t hsh
  apply List.ext_getElem?
  intro i
  by_cases hi : i < (refs q).length
  · obtain ⟨r, s, hr, hs⟩ := Rep.occurs_lt q t hsh i hi
    have hrs : r = s := h r s ⟨i, hr, hs⟩
    rw [hr, hs, hrs]
  · have hi' : ¬ i < (refs t).length := Rep.lengths q t hsh ▸ hi
    rw [List.getElem?_eq_none (Nat.le_of_not_lt hi),
        List.getElem?_eq_none (Nat.le_of_not_lt hi')]

theorem graphExact : ∀ q t, Shape q t → (joinsOK q t = true ↔ JoinRel q t) := by
  intro q t hsh
  obtain ⟨_, _, hjoins, _, _, _⟩ := hsh
  unfold joinsOK JoinRel Across
  simp only [List.all_eq_true, Prod.forall, List.mem_zipIdx_iff_getElem?,
    List.getElem?_zip_eq_some, Loc.edgeExact]
  constructor
  · intro h
    refine ⟨hjoins.1, fun i a b ha hb => ?_⟩
    refine ⟨(hjoins.2 i a b ha hb).2.2, fun k x y hx hy => ?_⟩
    have hmem : (x, y) ∈ a.terms.zip b.terms :=
      List.mem_iff_getElem?.mpr ⟨k, List.getElem?_zip_eq_some.mpr ⟨hx, hy⟩⟩
    exact h a b i ⟨ha, hb⟩ x y hmem
  · rintro ⟨_, h⟩ a b i ⟨ha, hb⟩ x y hmem
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hmem
    obtain ⟨hx, hy⟩ := List.getElem?_zip_eq_some.mp hk
    exact (h i a b ha hb).2 k x y hx hy

theorem validSlotsFixed : ∀ db gs q t r s, strict db gs q t = true →
    Occurs q t r s → Bound db (sources q) r → r = s := by
  intro db gs q t r s h hocc hb
  rcases strict_pairs db gs q t h r s hocc with rfl | ⟨hnb, _⟩
  · rfl
  · exact absurd hb hnb

theorem destination : ∀ db gs q t r s, strict db gs q t = true →
    Occurs q t r s → r ≠ s → Bound db (sources t) s := by
  intro db gs q t r s h hocc hne
  rcases strict_pairs db gs q t h r s hocc with rfl | ⟨_, hbs⟩
  · exact absurd rfl hne
  · rw [← Rep.roleOrder q t (strict_shape db gs q t h)]
    exact hbs

theorem editExact : ∀ q t r, r ∈ edits q t ↔ ∃ s, Occurs q t r s ∧ r ≠ s := by
  intro q t r
  simp only [edits, List.mem_toFinset, List.mem_map, List.mem_filter, bne_iff_ne,
    Prod.exists, Rep.positions]
  constructor
  · rintro ⟨_, b, ⟨hocc, hne⟩, rfl⟩
    exact ⟨b, hocc, hne⟩
  · rintro ⟨s, hocc, hne⟩
    exact ⟨r, s, ⟨hocc, hne⟩, rfl⟩

theorem eligible : ∀ db gs q t, strict db gs q t = true → edits q t ⊆ available db q := by
  intro db gs q t h r hr
  obtain ⟨s, hocc, hne⟩ := (editExact q t r).mp hr
  have hnb : ¬ Bound db (sources q) r := by
    rcases strict_pairs db gs q t h r s hocc with rfl | ⟨hnb, _⟩
    · exact absurd rfl hne
    · exact hnb
  have ⟨i, hiq, _⟩ := hocc
  simp only [available, List.mem_toFinset, List.mem_filter, Bool.not_eq_true']
  refine ⟨List.mem_iff_getElem?.mpr ⟨i, hiq⟩, ?_⟩
  cases hb : binds db (sources q) r with
  | false => rfl
  | true => exact absurd ((RunLoc.bindsIff db (sources q) r).mp hb) hnb

theorem nonempty : ∀ db gs q t, strict db gs q t = true → q ≠ t → (edits q t).Nonempty := by
  intro db gs q t h hne
  by_contra hemp
  apply hne
  apply refs_eq_of_occurs q t (strict_shape db gs q t h)
  intro r s hocc
  by_contra hrs
  exact hemp ⟨r, (editExact q t r).mpr ⟨s, hocc, hrs⟩⟩

theorem noNewFaults : ∀ db gs q t, strict db gs q t = true → active db t ⊆ active db q := by
  intro db gs q t h k hk
  have hsh := strict_shape db gs q t h
  have hsrc := Rep.roleOrder q t hsh
  obtain ⟨s, hs_mem, hs_nb, hs_key⟩ := (RunLoc.detection db t k).mp hk
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hs_mem
  have hi_q : i < (refs q).length :=
    (Rep.lengths q t hsh).symm ▸ (List.getElem?_eq_some_iff.mp hi).1
  obtain ⟨r, s', hr, hs'⟩ := Rep.occurs_lt q t hsh i hi_q
  have hs_eq : s' = s := Option.some.inj (hs'.symm.trans hi)
  subst hs_eq
  rcases strict_pairs db gs q t h r s' ⟨i, hr, hs'⟩ with rfl | ⟨_, hbs⟩
  · refine (RunLoc.detection db q k).mpr ⟨r, List.mem_iff_getElem?.mpr ⟨i, hr⟩, ?_, ?_⟩
    · rw [hsrc]
      exact hs_nb
    · rw [Rep.keyStable q t hsh r]
      exact hs_key
  · rw [hsrc] at hbs
    exact absurd hbs hs_nb

theorem noOpOrDecrease : ∀ db gs q t, strict db gs q t = true → q ≠ t →
    (active db t).card < (active db q).card := by
  intro db gs q t h hne
  have hsh := strict_shape db gs q t h
  have hsrc := Rep.roleOrder q t hsh
  have hwf := (strict_wellFormed db gs q t h).1
  have hunif := strict_uniform db gs q t h
  obtain ⟨r, hr_ed⟩ := nonempty db gs q t h hne
  obtain ⟨s, hocc, hrs⟩ := (editExact q t r).mp hr_ed
  have hnb : ¬ Bound db (sources q) r := by
    rcases strict_pairs db gs q t h r s hocc with rfl | ⟨hnb, _⟩
    · exact absurd rfl hrs
    · exact hnb
  have ⟨i, hiq, _⟩ := hocc
  have hmem_q : key q r ∈ active db q :=
    (RunLoc.detection db q (key q r)).mpr ⟨r, List.mem_iff_getElem?.mpr ⟨i, hiq⟩, hnb, rfl⟩
  have hnot_t : key q r ∉ active db t := by
    intro ht
    obtain ⟨s', hs'_mem, hs'_nb, hs'_key⟩ := (RunLoc.detection db t (key q r)).mp ht
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hs'_mem
    have hj_q : j < (refs q).length :=
      (Rep.lengths q t hsh).symm ▸ (List.getElem?_eq_some_iff.mp hj).1
    obtain ⟨r', s'', hr', hs''⟩ := Rep.occurs_lt q t hsh j hj_q
    have hs''_eq : s'' = s' := Option.some.inj (hs''.symm.trans hj)
    subst hs''_eq
    have hocc' : Occurs q t r' s'' := ⟨j, hr', hs''⟩
    rcases strict_pairs db gs q t h r' s'' hocc' with rfl | ⟨_, hbs''⟩
    · have hk : key q r' = key q r := (Rep.keyStable q t hsh r').trans hs'_key
      have hr'_eq : r' = r := Rep.keyInjective db q hwf r' r hk
      subst hr'_eq
      exact hrs (hunif r' s r' hocc hocc').symm
    · rw [hsrc] at hbs''
      exact absurd hbs'' hs'_nb
  exact Finset.card_lt_card
    ((Finset.ssubset_iff_of_subset (noNewFaults db gs q t h)).mpr ⟨key q r, hmem_q, hnot_t⟩)

end Bridge.Work.Delta
