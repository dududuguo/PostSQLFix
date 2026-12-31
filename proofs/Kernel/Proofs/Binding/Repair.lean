import Binding

set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace PostSQLFix.Binding.Proofs
open PostSQLFix PostSQLFix.Binding

private lemma mem_columns_iff (r : Role) (c : String) :
    c ∈ columns r ↔ Exposes r c := by
  cases r <;> simp [columns, Exposes]

private lemma ownerPred_iff (x : Ref) (r : Role) :
    (((x.qualifier == none || x.qualifier == some r) &&
      (columns r).contains x.column) = true) ↔ Resolves x r := by
  simp [Resolves, mem_columns_iff]

private lemma r1_local : ∀ x, (owners x).length = 1 ↔ Bound x := by
  intro x
  let p : Role → Bool := fun r =>
    (x.qualifier == none || x.qualifier == some r) && (columns r).contains x.column
  have hp : ∀ r, p r = true ↔ Resolves x r := ownerPred_iff x
  have hown : owners x = [Role.floor, Role.building].filter p := rfl
  rw [hown]
  cases hf : p .floor <;> cases hb : p .building
  · have hnf : ¬ Resolves x .floor := by rw [← hp, hf]; decide
    have hnb : ¬ Resolves x .building := by rw [← hp, hb]; decide
    simp only [List.filter, hf, hb, List.length_nil, Nat.zero_ne_one, false_iff, Bound]
    rintro ⟨r, hr, _⟩
    cases r
    · exact hnf hr
    · exact hnb hr
  · have hnf : ¬ Resolves x .floor := by rw [← hp, hf]; decide
    have hrb : Resolves x .building := (hp .building).mp hb
    simp only [List.filter, hf, hb, List.length_cons, List.length_nil, Nat.zero_add,
      true_iff, Bound]
    refine ⟨.building, hrb, ?_⟩
    intro r hr
    cases r
    · exact (hnf hr).elim
    · rfl
  · have hrf : Resolves x .floor := (hp .floor).mp hf
    have hnb : ¬ Resolves x .building := by rw [← hp, hb]; decide
    simp only [List.filter, hf, hb, List.length_cons, List.length_nil, Nat.zero_add,
      true_iff, Bound]
    refine ⟨.floor, hrf, ?_⟩
    intro r hr
    cases r
    · rfl
    · exact (hnb hr).elim
  · have hrf : Resolves x .floor := (hp .floor).mp hf
    have hrb : Resolves x .building := (hp .building).mp hb
    simp only [List.filter, hf, hb, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.reduceEqDiff, false_iff, Bound]
    rintro ⟨r, _, huniq⟩
    have h1 := huniq .floor hrf
    have h2 := huniq .building hrb
    exact Role.noConfusion (h1.trans h2.symm)

private lemma mem_refs_iff (q : Query) (x : Ref) : x ∈ refs q ↔ Occurs q x := by
  simp only [refs, Occurs, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro (rfl | rfl | rfl)
    · exact ⟨.first, rfl⟩
    · exact ⟨.second, rfl⟩
    · exact ⟨.filterCol, rfl⟩
  · rintro ⟨i, rfl⟩
    cases i <;> simp [atSite]

private lemma mem_violations_iff (q : Query) (x : Ref) :
    Key.unbound x ∈ violations q ↔ Occurs q x ∧ ¬ Bound x := by
  simp only [violations, invalid, List.mem_toFinset, List.mem_map, List.mem_filter,
    Key.unbound.injEq, bne_iff_ne, ne_eq, r1_local, mem_refs_iff]
  constructor
  · rintro ⟨y, ⟨hy1, hy2⟩, rfl⟩
    exact ⟨hy1, hy2⟩
  · rintro ⟨hx1, hx2⟩
    exact ⟨x, ⟨hx1, hx2⟩, rfl⟩

private lemma atSite_applyEdit (q : Query) (e : Edit) (i : Site) :
    atSite (applyEdit q e) i = rebind e (atSite q i) := by
  cases i <;> rfl

theorem bound_target (e : Edit) (h : Exposes e.owner e.source.column) : Bound (target e) := by
  refine ⟨e.owner, ⟨Or.inr rfl, h⟩, ?_⟩
  intro r hr
  rcases hr.1 with hnone | hsome
  · simp [target] at hnone
  · exact (Option.some.inj hsome).symm

theorem r2 : R2 := by
  intro q e happ
  rcases happ with ⟨hocc, hunb, hexp⟩
  have hbt : Bound (target e) := bound_target e hexp
  constructor
  · refine ⟨e, rfl, ⟨hocc, hunb, hexp⟩, ?_, ?_, rfl⟩
    · intro i hi
      rw [atSite_applyEdit, rebind, if_pos hi]
      exact ⟨rfl, hbt⟩
    · intro i hi
      rw [atSite_applyEdit, rebind, if_neg hi]
  · ext k
    cases k with
    | unbound x =>
      rw [Finset.mem_erase, mem_violations_iff, mem_violations_iff]
      constructor
      · rintro ⟨⟨i, hi⟩, hnb⟩
        rw [atSite_applyEdit, rebind] at hi
        by_cases hsrc : atSite q i = e.source
        · rw [if_pos hsrc] at hi
          subst hi
          exact (hnb hbt).elim
        · rw [if_neg hsrc] at hi
          subst hi
          exact ⟨fun heq => hsrc (Key.unbound.inj heq), ⟨i, rfl⟩, hnb⟩
      · rintro ⟨hne, ⟨i, hi⟩, hnb⟩
        have hsrc : atSite q i ≠ e.source := by
          intro heq
          apply hne
          rw [← hi, heq]
        refine ⟨⟨i, ?_⟩, hnb⟩
        rw [atSite_applyEdit, rebind, if_neg hsrc, hi]

theorem frame : Frame := by
  intro q t L h
  rcases h with ⟨e, rfl, happ, hpost, hframe, hthr⟩
  constructor
  · intro op hop
    rw [Finset.mem_singleton] at hop
    subst hop
    refine ⟨happ, hpost, ?_⟩
    intro p v hw
    rcases hw with ⟨i, rfl, his, rfl⟩
    refine ⟨⟨i, rfl, his, ?_⟩, ?_⟩
    · rw [his]
      exact happ.2.1
    · simp only [slots, read, Value.ref.injEq]
      exact (hpost i his).1
  · intro p hnw
    cases p with
    | threshold =>
      simp only [slots, read, Value.literal.injEq]
      exact hthr
    | ref i =>
      simp only [slots, read, Value.ref.injEq]
      apply hframe i
      intro his
      apply hnw
      exact ⟨e, Finset.mem_singleton_self e, .ref (target e), i, rfl, his, rfl⟩

theorem readExt : ReadExt := by
  intro q t h
  have h1 := h (.ref .first)
  have h2 := h (.ref .second)
  have h3 := h (.ref .filterCol)
  have h4 := h .threshold
  cases q
  cases t
  simp_all [read, atSite]

theorem applyEdit_of_planRel {q t : Query} {e : Edit} (h : PlanRel q t {e}) : t = applyEdit q e := by
  rcases h with ⟨e', heq, _, hpost, hframe, hthr⟩
  have hee : e = e' := Finset.singleton_inj.mp heq
  subst hee
  apply readExt
  intro p
  cases p with
  | threshold =>
    simp only [read, applyEdit, Value.literal.injEq]
    exact hthr
  | ref i =>
    simp only [read, Value.ref.injEq]
    rw [atSite_applyEdit, rebind]
    by_cases hi : atSite q i = e.source
    · rw [if_pos hi]
      exact (hpost i hi).1
    · rw [if_neg hi]
      exact hframe i hi

end PostSQLFix.Binding.Proofs
