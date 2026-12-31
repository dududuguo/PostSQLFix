import ScopeCTE.Recursive
set_option autoImplicit false
namespace PostSQLFix.ScopeCTE.Recursive.Proofs
open PostSQLFix PostSQLFix.ScopeCTE.Recursive

theorem shapeExact : ShapeExact := by
  intro q
  simp only [shape, Interface, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff,
    ne_eq, bne_iff_ne, beq_iff_eq, decide_eq_true_eq, List.isEmpty_iff, List.contains_iff_mem]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩
    exact ⟨h1, h2, h3.symm, h4, h5, h6, h7.symm, h8.symm, h9⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    exact ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3.symm⟩, h4⟩, h5⟩, h6⟩, h7.symm⟩, h8.symm⟩, h9⟩

private lemma resolves_iff {q : Query} (hnodup : q.cols.Nodup) (e : Term) :
    resolves q e = true ↔ e.qualifier = q.binder ∧ e.column ∈ q.cols := by
  unfold resolves Scope.resolve Scope.hits
  by_cases hq : e.qualifier = q.binder
  · simp only [hq, List.filter_cons, beq_self_eq_true, ↓reduceIte, List.filter_nil,
      Scope.lookupColumn, beq_iff_eq, true_and]
    have hle : q.cols.count e.column ≤ 1 := List.nodup_iff_count_le_one.mp hnodup e.column
    cases hc : q.cols.count e.column with
    | zero =>
      simp only [reduceCtorEq, false_iff]
      intro hmem
      have hpos : 0 < q.cols.count e.column := List.count_pos_iff.mpr hmem
      omega
    | succ n =>
      cases n with
      | zero =>
        simp only [true_iff]
        exact List.count_pos_iff.mp (by omega)
      | succ m =>
        omega
  · have hne : (q.binder == e.qualifier) = false := beq_false_of_ne (Ne.symm hq)
    simp [hne, Scope.resolve, hq]

private lemma mem_faults (q : Query) (i : Nat) :
    i ∈ faults q ↔ ∃ e, q.terms[i]? = some e ∧ resolves q e = false := by
  simp only [faults, Finset.mem_filter, List.mem_toFinset, List.mem_range]
  constructor
  · rintro ⟨hi, hmap⟩
    rw [List.getElem?_eq_getElem hi] at hmap
    simp only [Option.map_some, Option.some.injEq] at hmap
    exact ⟨q.terms[i], List.getElem?_eq_getElem hi, hmap⟩
  · rintro ⟨e, he, hres⟩
    have hi : i < q.terms.length := (List.getElem?_eq_some_iff.mp he).1
    exact ⟨hi, by simp [he, hres]⟩

theorem detection : Detection := by
  intro q hq i
  have hnodup : q.cols.Nodup := hq.2.2.2.2.2.1
  rw [mem_faults]
  constructor
  · rintro ⟨e, he, hres⟩
    refine ⟨e, he, ?_⟩
    have hnot : ¬ (e.qualifier = q.binder ∧ e.column ∈ q.cols) := by
      intro h
      have ht : resolves q e = true := (resolves_iff hnodup e).mpr h
      rw [ht] at hres
      contradiction
    exact not_and_or.mp hnot
  · rintro ⟨e, he, hor⟩
    refine ⟨e, he, ?_⟩
    cases hres : resolves q e with
    | false => rfl
    | true =>
      have ⟨h1, h2⟩ := (resolves_iff hnodup e).mp hres
      cases hor with
      | inl hne => exact absurd h1 hne
      | inr hnm => exact absurd h2 hnm

private lemma mem_plans {q : Query} (hq : Interface q) (i : Nat) :
    i ∈ plans q ↔ ∃ e, q.terms[i]? = some e ∧ e.qualifier ≠ q.binder ∧ e.column ∈ q.cols := by
  simp only [plans, Finset.mem_filter]
  rw [detection q hq i]
  constructor
  · rintro ⟨⟨e, he, hor⟩, hmap⟩
    rw [he] at hmap
    simp only [Option.map_some, Option.some.injEq, List.contains_iff_mem] at hmap
    refine ⟨e, he, ?_, hmap⟩
    cases hor with
    | inl hne => exact hne
    | inr hnm => exact absurd hmap hnm
  · rintro ⟨e, he, hne, hmem⟩
    refine ⟨⟨e, he, Or.inl hne⟩, ?_⟩
    simp [he, hmem]

private lemma fixAt_of_getElem? {q : Query} {i : Nat} {e : Term} (he : q.terms[i]? = some e) :
    fixAt q i = {q with terms := q.terms.set i {e with qualifier := q.binder}} := by
  simp [fixAt, he]

theorem candidateExact : CandidateExact := by
  intro q hq i t
  constructor
  · rintro ⟨hplan, rfl⟩
    obtain ⟨e, he, hne, hmem⟩ := (mem_plans hq i).mp hplan
    have hi : i < q.terms.length := (List.getElem?_eq_some_iff.mp he).1
    have hfix : fixAt q i = {q with terms := q.terms.set i {e with qualifier := q.binder}} :=
      fixAt_of_getElem? he
    rw [hfix]
    refine ⟨hq, ?_, ⟨e, he, hne, hmem, ?_⟩, ?_⟩
    · refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.length_set⟩
    · exact List.getElem?_set_self hi
    · intro j hji
      exact List.getElem?_set_ne (Ne.symm hji)
  · rintro ⟨_, hframe, ⟨e, he, hne, hmem, hti⟩, hother⟩
    have hi : i < q.terms.length := (List.getElem?_eq_some_iff.mp he).1
    have hplan : i ∈ plans q := (mem_plans hq i).mpr ⟨e, he, hne, hmem⟩
    refine ⟨hplan, ?_⟩
    have hfix : fixAt q i = {q with terms := q.terms.set i {e with qualifier := q.binder}} :=
      fixAt_of_getElem? he
    rw [hfix]
    have hterms : t.terms = q.terms.set i {e with qualifier := q.binder} := by
      apply List.ext_getElem?
      intro j
      by_cases hji : j = i
      · subst hji
        rw [hti, List.getElem?_set_self hi]
      · rw [hother j hji, List.getElem?_set_ne (Ne.symm hji)]
    rcases hframe with ⟨h1, h2, h3, h4, h5, h6, h7, h8, _⟩
    cases t
    cases q
    simp_all

private lemma mem_faults_of_legal {q t : Query} {i : Nat} (hleg : Legal q t i) :
    i ∈ faults q := by
  rcases hleg with ⟨hq, _, ⟨e, he, hne, _, _⟩, _⟩
  exact (detection q hq i).mpr ⟨e, he, Or.inl hne⟩

theorem preservation : Preservation := by
  intro q t i hleg
  rcases hleg with ⟨hq, hframe, ⟨e, he, hne, hmem, hti⟩, hother⟩
  rcases hframe with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  have ht : Interface t := by
    rcases hq with ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9⟩
    exact ⟨by rw [h1]; exact i1, by rw [h6]; exact i2, by rw [h5, h1]; exact i3,
      by rw [h2]; exact i4, by rw [h2]; exact i5, by rw [h2]; exact i6,
      by rw [h2, h3]; exact i7, by rw [h2, h9]; exact i8, by rw [h7, h2]; exact i9⟩
  have hfaults : faults t = (faults q).erase i := by
    ext j
    rw [Finset.mem_erase, detection t ht j, detection q hq j]
    by_cases hji : j = i
    · subst hji
      simp only [ne_eq, not_true_eq_false, false_and, iff_false, not_exists, not_and]
      intro e' he' hor
      rw [hti] at he'
      injection he' with hEq
      subst hEq
      cases hor with
      | inl hqne => exact hqne h6.symm
      | inr hcm => exact hcm (by rw [h2]; exact hmem)
    · simp only [hji, ne_eq, not_false_eq_true, true_and]
      rw [hother j hji, h6, h2]
  have hi_fault : i ∈ faults q := (detection q hq i).mpr ⟨e, he, Or.inl hne⟩
  have hcard : (faults t).card + 1 = (faults q).card := by
    rw [hfaults, Finset.card_erase_of_mem hi_fault]
    have hpos : 0 < (faults q).card := Finset.card_pos.mpr ⟨i, hi_fault⟩
    omega
  have hmap : t.terms.map (fun e => (e.column, e.delta)) =
      q.terms.map (fun e => (e.column, e.delta)) := by
    apply List.ext_getElem?
    intro j
    simp only [List.getElem?_map]
    by_cases hji : j = i
    · subst hji
      rw [hti, he]
      rfl
    · rw [hother j hji]
  exact ⟨ht, hfaults, hcard, hmap⟩

theorem exactCommit : ExactCommit := by
  intro q t i h hleg hdisj
  have hq : Interface q := hleg.1
  have ⟨hplan, hfix⟩ := (candidateExact q hq i t).mpr hleg
  have ⟨ht, hfaults, hcard, _⟩ := preservation q t i hleg
  have hshape : shape t = true := (shapeExact t).mpr ht
  have hi_fault : i ∈ faults q := mem_faults_of_legal hleg
  have hlt : ¬ ((faults t).card ≥ (faults q).card) := by omega
  have hinter : (faults t ∩ h).card = 0 := by
    have hempty : faults t ∩ h = ∅ := by
      rw [hfaults]
      exact Finset.disjoint_iff_inter_eq_empty.mp
        (Finset.disjoint_of_subset_left (Finset.erase_subset i (faults q)) hdisj)
    simp [hempty]
  have hunion : h ∪ (faults q \ (faults q).erase i) = insert i h := by
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]
    by_cases hxi : x = i
    · subst hxi
      simp [hi_fault]
    · simp [hxi]
  simp only [gate, env, hshape, ↓reduceIte, hlt, hinter, ne_eq, not_true_eq_false, List.find?_cons,
    List.find?_nil]
  split
  · rename_i hnone
    split at hnone
    · simp at hnone
    · rename_i hfalse
      simp [hplan, hfix] at hfalse
  · rename_i L hsome
    split at hsome
    · injection hsome with hL
      subst hL
      simp only [hfaults, hunion]
    · simp at hsome

theorem gateExact : GateExact := by
  intro q t i h hq hdisj
  constructor
  · rintro ⟨L, next, hgate⟩
    simp only [gate, env] at hgate
    split at hgate
    · simp at hgate
    · rename_i w hw
      split at hgate
      · simp at hgate
      · split at hgate
        · simp at hgate
        · simp only [List.find?_cons, List.find?_nil] at hgate
          split at hgate
          · simp at hgate
          · rename_i L' hfind
            split at hfind
            · rename_i hpred
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hpred
              rcases hpred with ⟨⟨_, hsub⟩, ⟨j, hj, _, hfix⟩⟩
              have hji : j = i := Finset.mem_singleton.mp hj
              rw [hji] at hfix
              have hplan : i ∈ plans q := Finset.singleton_subset_iff.mp hsub
              exact (candidateExact q hq i t).mp ⟨hplan, hfix⟩
            · simp at hfind
  · intro hleg
    exact ⟨{i}, ⟨t, (faults q).erase i, insert i h⟩, exactCommit q t i h hleg hdisj⟩

theorem pathFrame : PathFrame := by
  intro q t hrep
  induction hrep with
  | refl =>
    exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, Finset.Subset.refl _, fun _ _ => rfl⟩
  | @step t u i _ hleg ih =>
    rcases ih with ⟨hfr_qt, hsub_tq, hterms_qt⟩
    rcases hleg with ⟨ht, hfr_tu, ⟨e, he, hne, hmem, hti⟩, hother⟩
    have hleg' : Legal t u i := ⟨ht, hfr_tu, ⟨e, he, hne, hmem, hti⟩, hother⟩
    have hfr_qu : frame q u := by
      rcases hfr_qt with ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩
      rcases hfr_tu with ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩
      exact ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5,
        b6.trans a6, b7.trans a7, b8.trans a8, b9.trans a9⟩
    have hfaults_u : faults u = (faults t).erase i := (preservation t u i hleg').2.1
    have hsub_uq : faults u ⊆ faults q := by
      rw [hfaults_u]
      exact Finset.Subset.trans (Finset.erase_subset i (faults t)) hsub_tq
    have hi_fault_t : i ∈ faults t := mem_faults_of_legal hleg'
    refine ⟨hfr_qu, hsub_uq, ?_⟩
    intro j hj
    have hji : j ≠ i := by
      intro heq
      subst heq
      exact hj (hsub_tq hi_fault_t)
    rw [hother j hji, hterms_qt j hj]

end PostSQLFix.ScopeCTE.Recursive.Proofs
