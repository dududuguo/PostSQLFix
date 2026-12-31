import Bridge.Targets
set_option autoImplicit false
namespace Bridge.Work.Rep
open PostSQLFix Bridge

theorem across_iff_map {α β γ : Type} (xs : List α) (ys : List β) (f : α → γ) (g : β → γ) :
    xs.map f = ys.map g ↔ Across xs ys (fun _ a b => f a = g b) := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have hlen := congrArg List.length h
      simpa using hlen
    · intro i x y hx hy
      have hi := congrArg (fun l => l[i]?) h
      simp [List.getElem?_map, hx, hy] at hi
      exact hi
  · rintro ⟨hlen, hpt⟩
    apply List.ext_getElem?
    intro i
    rw [List.getElem?_map, List.getElem?_map]
    cases hx : xs[i]? with
    | none =>
      cases hy : ys[i]? with
      | none => rfl
      | some y =>
        have h1 : xs.length ≤ i := List.getElem?_eq_none_iff.mp hx
        obtain ⟨h2, _⟩ := List.getElem?_eq_some_iff.mp hy
        omega
    | some x =>
      cases hy : ys[i]? with
      | none =>
        obtain ⟨h1, _⟩ := List.getElem?_eq_some_iff.mp hx
        have h2 : ys.length ≤ i := List.getElem?_eq_none_iff.mp hy
        omega
      | some y =>
        simp [hpt i x y hx hy]

private theorem eq_of_across_eq {α : Type} {xs ys : List α}
    (h : Across xs ys (fun _ a b => a = b)) : xs = ys := by
  simpa using (across_iff_map xs ys id id).mpr h

private theorem flatMap_pair_length (es : List Edge) :
    (es.flatMap fun e => [e.lhs, e.rhs]).length = 2 * es.length := by
  induction es with
  | nil => rfl
  | cons _ tl ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil, ih]
    omega

private theorem edges_flatMap_inj : ∀ {xs ys : List Edge},
    (xs.flatMap fun e => [e.lhs, e.rhs]) = (ys.flatMap fun e => [e.lhs, e.rhs]) → xs = ys
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | ⟨_, _⟩ :: xs, ⟨_, _⟩ :: ys, h => by
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.cons.injEq] at h
    obtain ⟨rfl, rfl, htail⟩ := h
    rw [edges_flatMap_inj htail]

private theorem joins_eq_of_flatMap : ∀ {xs ys : List Join},
    Across xs ys (fun _ a b => a.src = b.src ∧ a.kind = b.kind ∧ a.terms.length = b.terms.length) →
    xs.flatMap Join.terms = ys.flatMap Join.terms →
    xs = ys
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp [Across] at h
  | _ :: _, [], h, _ => by simp [Across] at h
  | a :: xs, b :: ys, ⟨hlen, hpt⟩, hflat => by
    have ⟨hsrc, hkind, htlen⟩ := hpt 0 a b rfl rfl
    simp only [List.flatMap_cons] at hflat
    obtain ⟨hterms, htail⟩ := List.append_inj hflat htlen
    have hab : a = b := by
      cases a; cases b; simp_all
    have htail_across : Across xs ys (fun _ a b =>
        a.src = b.src ∧ a.kind = b.kind ∧ a.terms.length = b.terms.length) :=
      ⟨Nat.succ.inj hlen, fun i x y hx hy => hpt (i + 1) x y hx hy⟩
    rw [hab, joins_eq_of_flatMap htail_across htail]

theorem visible : ∀ ss a, resolves ss a = true ↔ Visible ss a := by
  intro ss a
  simp [resolves, Visible]

theorem bound : ∀ db ss r, binds db ss r = true ↔ Bound db ss r := by
  intro db ss r
  simp [binds, Bound]

theorem prefixExact : ∀ q, inScope q = true ↔ VisibleAt q := by
  intro q
  simp only [inScope, VisibleAt, List.all_eq_true, Prod.forall, List.mem_zipIdx_iff_getElem?,
    Bool.or_eq_true, Bool.not_eq_true']
  constructor
  · intro h i j hj e he r hr hvis
    have h1 := h j i hj e he r hr
    rcases h1 with hnot | hok
    · have ht := (visible (sources q) r.role).mpr hvis
      rw [ht] at hnot
      cases hnot
    · exact (visible (scopeAt q i) r.role).mp hok
  · intro h j i hj e he r hr
    cases hres : resolves (sources q) r.role with
    | false => exact Or.inl rfl
    | true =>
      exact Or.inr ((visible (scopeAt q i) r.role).mpr
        (h i j hj e he r hr ((visible (sources q) r.role).mp hres)))

theorem shapeExact : ∀ q t, skeleton q = skeleton t ↔ Shape q t := by
  intro q t
  simp only [skeleton, Shape, Prod.mk.injEq, across_iff_map]
  tauto

theorem edges_length : ∀ q t, Shape q t → (edges q).length = (edges t).length := by
  intro q t hsh
  obtain ⟨_, _, hjoins, _, _, _⟩ := hsh
  have hmap : q.joins.map (fun j => j.terms.length) = t.joins.map (fun j => j.terms.length) :=
    (across_iff_map q.joins t.joins (fun j => j.terms.length) (fun j => j.terms.length)).mpr
      ⟨hjoins.1, fun i a b ha hb => (hjoins.2 i a b ha hb).2.2⟩
  simp only [edges, List.length_flatMap]
  exact congrArg List.sum hmap

theorem lengths : ∀ q t, Shape q t → (refs q).length = (refs t).length := by
  intro q t hsh
  have hed := edges_length q t hsh
  obtain ⟨_, _, _, hitems, hfilters, hgroups⟩ := hsh
  simp only [refs, List.length_append, List.length_map, flatMap_pair_length]
  rw [hitems.1, hed, hfilters.1, hgroups]

theorem occurs_lt : ∀ q t, Shape q t → ∀ i, i < (refs q).length →
    ∃ r s, (refs q)[i]? = some r ∧ (refs t)[i]? = some s := by
  intro q t hsh i hi
  have hi' : i < (refs t).length := lengths q t hsh ▸ hi
  exact ⟨(refs q)[i], (refs t)[i], List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi'⟩

theorem positions : ∀ q t r s, (r,s) ∈ pairs q t ↔ Occurs q t r s := by
  intro q t r s
  rw [pairs, Occurs, List.mem_iff_getElem?]
  simp [List.getElem?_zip_eq_some]

theorem reconstruct : ∀ q t, Shape q t → refs q = refs t → q = t := by
  intro q t hsh hrefs
  have hed_len := edges_length q t hsh
  obtain ⟨hroot, hdist, hjoins, hitems, hfilters, _⟩ := hsh
  simp only [refs, List.append_assoc] at hrefs
  have h1 : (q.items.map Item.arg).length = (t.items.map Item.arg).length := by
    simp [hitems.1]
  obtain ⟨hitems_arg, hrefs1⟩ := List.append_inj hrefs h1
  have h2 : ((edges q).flatMap fun e => [e.lhs, e.rhs]).length =
      ((edges t).flatMap fun e => [e.lhs, e.rhs]).length := by
    simp [hed_len]
  obtain ⟨hedges_flat, hrefs2⟩ := List.append_inj hrefs1 h2
  have h3 : (q.filters.map Filter.arg).length = (t.filters.map Filter.arg).length := by
    simp [hfilters.1]
  obtain ⟨hfilters_arg, hgroups_eq⟩ := List.append_inj hrefs2 h3
  have hitems_eq : q.items = t.items := by
    apply eq_of_across_eq
    refine ⟨hitems.1, fun i a b ha hb => ?_⟩
    have harg := ((across_iff_map _ _ _ _).mp hitems_arg).2 i a b ha hb
    have ⟨hop, hlab⟩ := hitems.2 i a b ha hb
    cases a; cases b; simp_all
  have hfilters_eq : q.filters = t.filters := by
    apply eq_of_across_eq
    refine ⟨hfilters.1, fun i a b ha hb => ?_⟩
    have harg := ((across_iff_map _ _ _ _).mp hfilters_arg).2 i a b ha hb
    have ⟨hop, hlit, hq⟩ := hfilters.2 i a b ha hb
    cases a; cases b; simp_all
  have hedges_eq : edges q = edges t := edges_flatMap_inj hedges_flat
  have hjoins_eq : q.joins = t.joins := joins_eq_of_flatMap hjoins hedges_eq
  cases q; cases t; simp_all

theorem roleOrder : ∀ q t, Shape q t → sources q = sources t := by
  intro q t hsh
  obtain ⟨hroot, _, hjoins, _, _, _⟩ := hsh
  have hmap : q.joins.map Join.src = t.joins.map Join.src :=
    (across_iff_map q.joins t.joins Join.src Join.src).mpr
      ⟨hjoins.1, fun i a b ha hb => (hjoins.2 i a b ha hb).1⟩
  simp [sources, hroot, hmap]

theorem prefixStable : ∀ q t, Shape q t → ∀ i, scopeAt q i = scopeAt t i := by
  intro q t hsh i
  simp [scopeAt, roleOrder q t hsh]

theorem keyStable : ∀ q t, Shape q t → ∀ r, key q r = key t r := by
  intro q t hsh r
  simp [key, roleOrder q t hsh]

theorem keyInjective : ∀ db q, wellFormed db q → ∀ r s, key q r = key q s → r = s := by
  intro _db q _hwf r s h
  dsimp only [key] at h
  cases hr : (sources q).zipIdx.find? (fun p => p.1.role == r.role) with
  | none =>
    cases hs : (sources q).zipIdx.find? (fun p => p.1.role == s.role) with
    | none =>
      rw [hr, hs] at h
      simp only [Prod.mk.injEq] at h
      cases r; cases s; simp_all
    | some ps =>
      rw [hr, hs] at h
      cases h
  | some pr =>
    cases hs : (sources q).zipIdx.find? (fun p => p.1.role == s.role) with
    | none =>
      rw [hr, hs] at h
      cases h
    | some ps =>
      rw [hr, hs] at h
      rcases pr with ⟨sr, ir⟩
      rcases ps with ⟨ss, is⟩
      simp only [Prod.mk.injEq, Option.some.injEq] at h
      obtain ⟨⟨_, hir⟩, _, hcol⟩ := h
      subst hir
      have hpr_mem : (sr, ir) ∈ (sources q).zipIdx := List.mem_of_find?_eq_some hr
      have hps_mem : (ss, ir) ∈ (sources q).zipIdx := List.mem_of_find?_eq_some hs
      have hpr_pred := List.find?_some hr
      have hps_pred := List.find?_some hs
      rw [List.mem_zipIdx_iff_getElem?] at hpr_mem hps_mem
      have hsr_eq : sr = ss := Option.some.inj (hpr_mem.symm.trans hps_mem)
      have hr_role : sr.role = r.role := beq_iff_eq.mp hpr_pred
      have hs_role : ss.role = s.role := beq_iff_eq.mp hps_pred
      cases r; cases s
      simp_all

theorem representationProof : Representation :=
  ⟨visible, bound, prefixExact, shapeExact, lengths, positions, reconstruct,
   roleOrder, prefixStable, keyStable, keyInjective⟩

end Bridge.Work.Rep
