import Work.Representation
import Work.Local
set_option autoImplicit false
namespace Bridge.Work.Rw
open PostSQLFix Bridge Bridge.Work

theorem traversal : ∀ q f, refs (rewriteQuery q f) = (refs q).map f := by
  intro q f
  have hedges : edges (rewriteQuery q f) = (edges q).map (rewriteEdge f) := by
    simp [edges, rewriteQuery, List.flatMap_map, List.map_flatMap]
  simp only [refs, hedges, List.map_append]
  simp [rewriteQuery, rewriteEdge, List.map_map, List.flatMap_map, List.map_flatMap,
    Function.comp_def]

theorem shape : ∀ q f, Shape q (rewriteQuery q f) := by
  intro q f
  rw [← Rep.shapeExact]
  simp [skeleton, rewriteQuery, List.map_map, Function.comp_def]

private theorem rewrite_eq_self (q : Query) (f : Ref → Ref)
    (hf : ∀ x ∈ refs q, f x = x) : rewriteQuery q f = q := by
  symm
  apply Rep.reconstruct q (rewriteQuery q f) (shape q f)
  rw [traversal]
  symm
  simpa using List.map_congr_left (g := id) hf

theorem identity : ∀ q, rewriteQuery q id = q :=
  fun q => rewrite_eq_self q id (fun _ _ => rfl)

theorem composition : ∀ q f g, rewriteQuery (rewriteQuery q f) g = rewriteQuery q (g ∘ f) := by
  intro q f g
  apply Rep.reconstruct
  · rw [← Rep.shapeExact]
    have h1 : skeleton q = skeleton (rewriteQuery q f) :=
      (Rep.shapeExact _ _).mpr (shape q f)
    have h2 : skeleton (rewriteQuery q f) = skeleton (rewriteQuery (rewriteQuery q f) g) :=
      (Rep.shapeExact _ _).mpr (shape (rewriteQuery q f) g)
    have h3 : skeleton q = skeleton (rewriteQuery q (g ∘ f)) :=
      (Rep.shapeExact _ _).mpr (shape q (g ∘ f))
    exact h2.symm.trans (h1.symm.trans h3)
  · simp [traversal, List.map_map]

theorem protectedSite : ∀ xs r, (∀ s, (r,s) ∉ xs) → subst xs r = r := by
  intro xs r h
  unfold subst
  have hnone : xs.find? (fun p => p.1 == r) = none := by
    rw [List.find?_eq_none]
    intro p hp hbeq
    have h1 : p.1 = r := beq_iff_eq.mp hbeq
    have hp' : (r, p.2) ∈ xs := by
      rw [← h1]
      exact hp
    exact h p.2 hp'
  rw [hnone]

private theorem mem_script_iff (q t : Query) (p : Ref × Ref) :
    p ∈ script q t ↔ Occurs q t p.1 p.2 ∧ p.1 ≠ p.2 := by
  simp only [script, List.mem_eraseDups, List.mem_filter, bne_iff_ne]
  rw [← Rep.positions q t p.1 p.2]

private theorem find?_fst_eq {xs : Script} {r : Ref} {p : Ref × Ref}
    (h : xs.find? (fun x => x.1 == r) = some p) : p.1 = r := by
  have hp := List.find?_some h
  exact beq_iff_eq.mp hp

theorem matchScript : ∀ q t r s, Uniform q t → Occurs q t r s → subst (script q t) r = s := by
  intro q t r s huni hocc
  unfold subst
  cases hfind : (script q t).find? (fun p => p.1 == r) with
  | none =>
    by_cases hrs : r = s
    · exact hrs
    · exfalso
      have hmem : (r, s) ∈ script q t := (mem_script_iff q t (r, s)).mpr ⟨hocc, hrs⟩
      have hne := List.find?_eq_none.mp hfind (r, s) hmem
      exact hne (beq_self_eq_true r)
  | some p =>
    have hmem : p ∈ script q t := List.mem_of_find?_eq_some hfind
    have hp1 : p.1 = r := find?_fst_eq hfind
    have hocc_p : Occurs q t r p.2 := by
      rw [← hp1]
      exact ((mem_script_iff q t p).mp hmem).1
    exact huni r p.2 s hocc_p hocc

theorem retained : ∀ q t r, r ∉ edits q t → subst (script q t) r = r := by
  intro q t r hnot
  apply protectedSite (script q t) r
  intro s hmem
  apply hnot
  rw [edits, List.mem_toFinset, List.mem_map]
  refine ⟨(r, s), ?_, rfl⟩
  exact List.mem_eraseDups.mp hmem

theorem exactImage : ∀ q t, rebuild q t = t ↔ Shape q t ∧ Uniform q t := by
  intro q t
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · rw [← h]
      exact shape q (subst (script q t))
    · intro a b c ⟨i, hiq, hib⟩ ⟨j, hjq, hjc⟩
      have hrefs : refs t = (refs q).map (subst (script q t)) :=
        (congrArg refs h).symm.trans (traversal q (subst (script q t)))
      rw [hrefs, List.getElem?_map, hiq] at hib
      rw [hrefs, List.getElem?_map, hjq] at hjc
      simp only [Option.map_some, Option.some.injEq] at hib hjc
      exact hib.symm.trans hjc
  · rintro ⟨hsh, huni⟩
    apply Rep.reconstruct (rebuild q t) t
    · rw [← Rep.shapeExact]
      have h1 : skeleton q = skeleton (rebuild q t) :=
        (Rep.shapeExact _ _).mpr (shape q (subst (script q t)))
      have h2 : skeleton q = skeleton t := (Rep.shapeExact _ _).mpr hsh
      exact h1.symm.trans h2
    · rw [rebuild, traversal]
      apply List.ext_getElem?
      intro i
      rw [List.getElem?_map]
      have hlen : (refs q).length = (refs t).length := Rep.lengths q t hsh
      cases hq : (refs q)[i]? with
      | none =>
        cases ht : (refs t)[i]? with
        | none => rfl
        | some _ =>
          have h1 : (refs q).length ≤ i := List.getElem?_eq_none_iff.mp hq
          obtain ⟨h2, _⟩ := List.getElem?_eq_some_iff.mp ht
          omega
      | some r =>
        cases ht : (refs t)[i]? with
        | none =>
          obtain ⟨h1, _⟩ := List.getElem?_eq_some_iff.mp hq
          have h2 : (refs t).length ≤ i := List.getElem?_eq_none_iff.mp ht
          omega
        | some s =>
          simp only [Option.map_some, Option.some.injEq]
          exact matchScript q t r s huni ⟨i, hq, ht⟩

private theorem current_shape_uniform (gs : Grants) (q t : Query)
    (hcur : current gs q t = true) : Shape q t ∧ Uniform q t := by
  unfold current at hcur
  simp only [Bool.and_eq_true, beq_iff_eq] at hcur
  obtain ⟨⟨⟨hskel, _⟩, _⟩, hunib⟩ := hcur
  refine ⟨(Rep.shapeExact q t).mp hskel, ?_⟩
  have hu := (Loc.uniformIff (pairs q t)).mp hunib
  intro a b c hab hac
  exact hu (a, b) ((Rep.positions q t a b).mpr hab) (a, c) ((Rep.positions q t a c).mpr hac) rfl

theorem noSplice : ∀ gs q t, current gs q t = true → rebuild q t = t := by
  intro gs q t hcur
  exact (exactImage q t).mpr (current_shape_uniform gs q t hcur)

theorem required : ∀ q t f, rewriteQuery q f = t → ∀ r ∈ edits q t, f r ≠ r := by
  intro q t f hf r hr
  rw [edits, List.mem_toFinset, List.mem_map] at hr
  obtain ⟨p, hp_filt, hp_fst⟩ := hr
  rw [List.mem_filter, bne_iff_ne] at hp_filt
  obtain ⟨hp_pair, hp_ne⟩ := hp_filt
  have hocc : Occurs q t r p.2 := by
    rw [← hp_fst]
    exact (Rep.positions q t p.1 p.2).mp hp_pair
  obtain ⟨i, hiq, hit⟩ := hocc
  have hrefs : refs t = (refs q).map f := by
    rw [← hf, traversal]
  rw [hrefs, List.getElem?_map, hiq] at hit
  simp only [Option.map_some, Option.some.injEq] at hit
  rw [hit]
  intro hfr
  exact hp_ne (hp_fst.trans hfr.symm)

theorem idempotent : ∀ db gs q t, strict db gs q t = true →
    rewriteQuery t (subst (script q t)) = t := by
  intro db gs q t hstr
  unfold strict at hstr
  simp only [Bool.and_eq_true] at hstr
  obtain ⟨⟨⟨⟨⟨hcur, _⟩, _⟩, _⟩, hpairs⟩, _⟩ := hstr
  obtain ⟨hsh, huni⟩ := current_shape_uniform gs q t hcur
  rw [List.all_eq_true] at hpairs
  apply rewrite_eq_self t (subst (script q t))
  intro s hs
  unfold subst
  cases hfind : (script q t).find? (fun p => p.1 == s) with
  | none => rfl
  | some p =>
    exfalso
    have hmem : p ∈ script q t := List.mem_of_find?_eq_some hfind
    have hp1 : p.1 = s := find?_fst_eq hfind
    obtain ⟨hocc_p, hne_p⟩ := (mem_script_iff q t p).mp hmem
    rw [hp1] at hocc_p hne_p
    have hpair_p := hpairs (s, p.2) ((Rep.positions q t s p.2).mpr hocc_p)
    simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, Bool.not_eq_true'] at hpair_p
    have hunb_s : binds db (sources q) s = false := by
      rcases hpair_p with heq | ⟨hunb, _⟩
      · exact absurd heq hne_p
      · exact hunb
    obtain ⟨i, hti⟩ := List.mem_iff_getElem?.mp hs
    obtain ⟨hi_lt, _⟩ := List.getElem?_eq_some_iff.mp hti
    have hi_q : i < (refs q).length := (Rep.lengths q t hsh).symm ▸ hi_lt
    obtain ⟨r_i, _, hqi, _⟩ := Rep.occurs_lt q t hsh i hi_q
    have hocc_i : Occurs q t r_i s := ⟨i, hqi, hti⟩
    have hpair_i := hpairs (r_i, s) ((Rep.positions q t r_i s).mpr hocc_i)
    simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, Bool.not_eq_true'] at hpair_i
    rcases hpair_i with heq | ⟨_, hbd_s⟩
    · rw [heq] at hocc_i
      exact hne_p (huni s s p.2 hocc_i hocc_p)
    · rw [hunb_s] at hbd_s
      cases hbd_s

theorem orderIndependent : ∀ q t xs, Uniform q t → xs.Perm (script q t) →
    rewriteQuery q (subst xs) = rebuild q t := by
  intro q t xs huni hperm
  unfold rebuild
  apply congrArg (rewriteQuery q)
  funext r
  unfold subst
  cases h1 : xs.find? (fun p => p.1 == r) with
  | none =>
    cases h2 : (script q t).find? (fun p => p.1 == r) with
    | none => rfl
    | some p =>
      exfalso
      have hp_mem : p ∈ xs := hperm.mem_iff.mpr (List.mem_of_find?_eq_some h2)
      have hp_pred := List.find?_some h2
      exact List.find?_eq_none.mp h1 p hp_mem hp_pred
  | some p1 =>
    cases h2 : (script q t).find? (fun p => p.1 == r) with
    | none =>
      exfalso
      have hp_mem : p1 ∈ script q t := hperm.mem_iff.mp (List.mem_of_find?_eq_some h1)
      have hp_pred := List.find?_some h1
      exact List.find?_eq_none.mp h2 p1 hp_mem hp_pred
    | some p2 =>
      have hp1_mem : p1 ∈ script q t := hperm.mem_iff.mp (List.mem_of_find?_eq_some h1)
      have hp2_mem : p2 ∈ script q t := List.mem_of_find?_eq_some h2
      have hp1_eq : p1.1 = r := find?_fst_eq h1
      have hp2_eq : p2.1 = r := find?_fst_eq h2
      have hocc1 : Occurs q t r p1.2 := by
        rw [← hp1_eq]
        exact ((mem_script_iff q t p1).mp hp1_mem).1
      have hocc2 : Occurs q t r p2.2 := by
        rw [← hp2_eq]
        exact ((mem_script_iff q t p2).mp hp2_mem).1
      exact huni r p1.2 p2.2 hocc1 hocc2

theorem rewriteProof : RewriteTargets :=
  ⟨traversal, shape, identity, composition, protectedSite, matchScript, retained,
   exactImage, noSplice, required, idempotent, orderIndependent⟩

end Bridge.Work.Rw
