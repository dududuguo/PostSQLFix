import Suite.Search
import ProofLab.Integration
import ProofLab.Projection
import ProofLab.Bundle
import ProofLab.Codec
set_option autoImplicit false
namespace Suite.Lab.Search

open PostSQLFix.Transport

private theorem coversRoute_perm {bs cs : Bundle} (hperm : cs.Perm bs) (l : Link) :
    coversRoute bs l = true → coversRoute cs l = true := by
  unfold coversRoute
  simp only [List.any_eq_true]
  rintro ⟨op, hop, hcond⟩
  exact ⟨op, hperm.mem_iff.mpr hop, hcond⟩

private theorem structural_perm {E : Environment} {q t : Tree} {a b : Analysis} {ev : Evidence}
    {bs cs : Bundle} (hperm : cs.Perm bs) (h : Structural E q t a b ev bs) :
    Structural E q t a b ev cs := by
  rcases h with ⟨hauth, hblocks, htrans⟩
  refine ⟨?_, ?_, htrans⟩
  · have hasm : assemble (image q) a.menu bs = some (image t) :=
      (Lab.Bundle.exact (image q) (image t) a.menu bs).mpr hauth
    rw [Lab.Bundle.permutation (image q) a.menu bs cs hperm.symm] at hasm
    exact (Lab.Bundle.exact (image q) (image t) a.menu cs).mp hasm
  · intro r hr
    rcases hblocks r hr with ⟨hedits, hlinks⟩
    refine ⟨hedits, fun l hl => ?_⟩
    rcases hlinks l hl with hok | ⟨hroute, hcov⟩
    · exact Or.inl hok
    · exact Or.inr ⟨hroute, coversRoute_perm hperm l hcov⟩

theorem candidateIff : ∀ E s t ch bs, bs ∈ feasiblePlans E s t ch ↔
    bs.Sublist (menuOf E s) ∧ ∃ u, Checked E s (proposed s t ch bs) u := by
  intro E s t ch bs
  unfold feasiblePlans
  simp only [List.mem_filter, Lab.Bundle.enumerate, Option.isSome_iff_exists,
    Lab.Integration.exact]

theorem commitIff : ∀ E s t ch r bs, bs ∈ canCommit E s t ch r ↔ FromSource E s t ch r bs := by
  intro E s t ch r bs
  unfold canCommit FromSource
  rw [List.mem_filter, candidateIff, Option.isSome_iff_exists]
  constructor
  · rintro ⟨⟨hsub, _⟩, v, hacc⟩
    rcases (Lab.Integration.accept_some E s (proposed s t ch bs) r v).mp hacc with
      ⟨u, hsp, ⟨hne, _⟩ | ⟨_, a, hr, hus, _⟩⟩
    · exact ⟨hsub, u, (Lab.Integration.exact E s (proposed s t ch bs) u).mp hsp, Or.inl hne⟩
    · exact ⟨hsub, u, (Lab.Integration.exact E s (proposed s t ch bs) u).mp hsp,
        Or.inr ⟨a, hr, hus⟩⟩
  · rintro ⟨hsub, u, hchk, hor⟩
    have hsp : stagePlan E s (proposed s t ch bs) = some u :=
      (Lab.Integration.exact E s (proposed s t ch bs) u).mpr hchk
    rcases Lab.Integration.atomic E s (proposed s t ch bs) u r hsp hor with ⟨v, hv, _⟩
    exact ⟨⟨hsub, u, hchk⟩, v, hv⟩

theorem soundComplete : ∀ E s t ch r, (ready E s t ch r).isSome ↔ ∃ bs, FromSource E s t ch r bs := by
  intro E s t ch r
  unfold ready
  cases hc : canCommit E s t ch r with
  | nil =>
    simp only [List.head?_nil, bind, Option.bind_none, Option.isSome_none,
      Bool.false_eq_true, false_iff]
    rintro ⟨bs, hbs⟩
    have hmem : bs ∈ canCommit E s t ch r := (commitIff E s t ch r bs).mpr hbs
    rw [hc] at hmem
    cases hmem
  | cons bs rest =>
    simp only [List.head?_cons, bind, Option.bind_some]
    have hmem : bs ∈ canCommit E s t ch r := by
      rw [hc]
      exact List.mem_cons_self
    have hfrom : FromSource E s t ch r bs := (commitIff E s t ch r bs).mp hmem
    have hisSome : (accept E s (proposed s t ch bs) r).isSome = true := by
      unfold canCommit at hmem
      exact (List.mem_filter.mp hmem).2
    exact ⟨fun _ => ⟨bs, hfrom⟩, fun _ => hisSome⟩

theorem noHiddenChoice : ∀ E s t ch r u, ready E s t ch r = some u →
    ∃ bs, bs.Sublist (menuOf E s) ∧ accept E s (proposed s t ch bs) r = some u := by
  intro E s t ch r u h
  unfold ready at h
  cases hc : canCommit E s t ch r with
  | nil =>
    rw [hc] at h
    cases h
  | cons bs rest =>
    rw [hc] at h
    simp only [List.head?_cons, bind, Option.bind_some] at h
    have hmem : bs ∈ canCommit E s t ch r := by
      rw [hc]
      exact List.mem_cons_self
    exact ⟨bs, ((commitIff E s t ch r bs).mp hmem).1, h⟩

theorem originFree : ∀ E s t a b r, ready E s t a r = ready E s t b r := by
  intro E s t a b r
  have hfeas : feasiblePlans E s t a = feasiblePlans E s t b := by
    unfold feasiblePlans
    refine List.filter_congr ?_
    intro bs _
    rfl
  have hcan : canCommit E s t a r = canCommit E s t b r := by
    unfold canCommit
    rw [hfeas]
    refine List.filter_congr ?_
    intro bs _
    have hpriv : accept E s (proposed s t a bs) r = accept E s (proposed s t b bs) r :=
      Lab.Integration.privilege E s (proposed s t b bs) r a
    rw [hpriv]
  unfold ready
  rw [hcan]
  cases (canCommit E s t b r).head? with
  | none => rfl
  | some bs =>
    exact Lab.Integration.privilege E s (proposed s t b bs) r a

theorem planIndependent : ∀ E s t ch bs cs x y,
    stagePlan E s (proposed s t ch bs) = some x →
    stagePlan E s (proposed s t ch cs) = some y → x = y := by
  intro E s t ch bs cs x y hx hy
  rcases Lab.Integration.stagePlan_commit E s (proposed s t ch bs) x hx with
    ⟨_, b1, ev1, _, _, hb1, hev1, _, hcom1, _⟩
  rcases Lab.Integration.stagePlan_commit E s (proposed s t ch cs) y hy with
    ⟨_, b2, ev2, _, _, hb2, hev2, _, hcom2, _⟩
  have hb : b1 = b2 := Option.some.inj (hb1.symm.trans hb2)
  have hev : ev1 = ev2 := Option.some.inj (hev1.symm.trans hev2)
  subst hb
  subst hev
  exact Option.some.inj (hcom1.symm.trans hcom2)

theorem observable : ∀ E s t ch a b u v r,
    accept E s (proposed s t ch a) r = some u →
    accept E s (proposed s t ch b) r = some v → u = v := by
  intro E s t ch a b u v r ha hb
  rcases (Lab.Integration.accept_some E s (proposed s t ch a) r u).mp ha with ⟨x, hxa, hba⟩
  rcases (Lab.Integration.accept_some E s (proposed s t ch b) r v).mp hb with ⟨y, hyb, hbb⟩
  have hxy : x = y := planIndependent E s t ch a b x y hxa hyb
  subst hxy
  rcases hba with ⟨hne, rfl⟩ | ⟨heq, ra, hra, _, rfl⟩
  · rcases hbb with ⟨_, rfl⟩ | ⟨heq, _, _, _, rfl⟩
    · rfl
    · exact absurd heq hne
  · rcases hbb with ⟨hne, rfl⟩ | ⟨_, rb, hrb, _, rfl⟩
    · exact absurd heq hne
    · have hr : ra = rb := Option.some.inj (hra.symm.trans hrb)
      subst hr
      rfl

theorem completeForUnordered : ∀ E s t ch bs r u,
    bs.Nodup → accept E s (proposed s t ch bs) r = some u →
    ready E s t ch r = some u := by
  intro E s t ch bs r u hnd hacc
  rcases (Lab.Integration.accept_some E s (proposed s t ch bs) r u).mp hacc with ⟨x, hsp, hbranch⟩
  rcases Lab.Integration.stagePlan_commit E s (proposed s t ch bs) x hsp with
    ⟨a, b, ev, ha, hraw, hb, hev, hst, hcom, hsrc⟩
  have hSt : Structural E s.current t a b ev bs :=
    (Lab.Integration.structuralIff E s.current t a b ev bs).mp hst
  have hmenu : menuOf E s = a.menu := by
    unfold menuOf
    rw [ha]
    rfl
  have hsubset : bs ⊆ menuOf E s := by
    rw [hmenu]
    intro op hop
    exact (hSt.1.2.1 op hop).1
  rcases List.subperm_of_subset hnd hsubset with ⟨cs, hperm, hsub⟩
  have hSt_cs : Structural E s.current t a b ev cs := structural_perm hperm hSt
  have hchk_cs : Checked E s (proposed s t ch cs) x :=
    ⟨hsrc, a, b, ev, ha, hraw, hb, hev, hSt_cs, hcom⟩
  have hor : active x ≠ ∅ ∨ ∃ a', r = some a' ∧ usable E s.initial t a' = true := by
    rcases hbranch with ⟨hne, _⟩ | ⟨_, a', hr, hus, _⟩
    · exact Or.inl hne
    · exact Or.inr ⟨a', hr, hus⟩
  have hfrom : FromSource E s t ch r cs := ⟨hsub, x, hchk_cs, hor⟩
  have hisSome : (ready E s t ch r).isSome = true :=
    (soundComplete E s t ch r).mpr ⟨cs, hfrom⟩
  rcases Option.isSome_iff_exists.mp hisSome with ⟨u', hu'⟩
  rcases noHiddenChoice E s t ch r u' hu' with ⟨ds, _, hds⟩
  have heq : u' = u := observable E s t ch ds bs u' u r hds hacc
  rw [hu', heq]

theorem noReplayDrift : ∀ E s t ch r u, ready E s t ch r = some u →
    u.current = t ∧ u.initial = s.initial := by
  intro E s t ch r u h
  rcases noHiddenChoice E s t ch r u h with ⟨bs, _, hacc⟩
  rcases Lab.Integration.sourceIdentity E s (proposed s t ch bs) r u hacc with ⟨_, hinit, hcur⟩
  exact ⟨hcur, hinit⟩

theorem squash : ∀ E s t ch r u mid, ready E s t ch r = some u →
    ∃ bs, FromSource E s t ch r bs ∧
      (writesOf bs).Perm (Suite.squash (image s.current) (diff s.current mid) (diff mid t)) := by
  intro E s t ch r u mid h
  unfold ready at h
  cases hc : canCommit E s t ch r with
  | nil =>
    rw [hc] at h
    cases h
  | cons bs rest =>
    rw [hc] at h
    simp only [List.head?_cons, bind, Option.bind_some] at h
    have hmem : bs ∈ canCommit E s t ch r := by
      rw [hc]
      exact List.mem_cons_self
    have hfrom : FromSource E s t ch r bs := (commitIff E s t ch r bs).mp hmem
    have hcur : u.current = t :=
      (Lab.Integration.sourceIdentity E s (proposed s t ch bs) r u h).2.2
    have hexact : (writesOf bs).Perm (diff s.current t) := by
      have hp := Lab.Integration.exactScript E s (proposed s t ch bs) r u h
      rw [hcur] at hp
      exact hp
    exact ⟨bs, hfrom, hexact.trans (Lab.Codec.net s.current mid t).symm⟩

theorem noIntermediateGrant : ∀ E s t ch r, (∀ b ∈ menuOf E s, b.writes = []) →
    ready E s t ch r = none := by
  intro E s t ch r hempty
  cases h : ready E s t ch r with
  | none => rfl
  | some u =>
    exfalso
    rcases noHiddenChoice E s t ch r u h with ⟨bs, hsub, hacc⟩
    rcases (Lab.Integration.accept_some E s (proposed s t ch bs) r u).mp hacc with ⟨x, hsp, _⟩
    rcases Lab.Integration.stagePlan_commit E s (proposed s t ch bs) x hsp with
      ⟨a, b, ev, _, _, _, _, hst, _, _⟩
    have hauth : Authorized (image s.current) (image t) a.menu bs :=
      ((Lab.Integration.structuralIff E s.current t a b ev bs).mp hst).1
    cases bs with
    | nil => exact hauth.1 rfl
    | cons op rest =>
      have hne : op.writes ≠ [] := (hauth.2.1 op List.mem_cons_self).2.1
      have hmem : op ∈ menuOf E s := hsub.subset List.mem_cons_self
      exact hne (hempty op hmem)

theorem noOffDraft : ∀ E s t ch r u, ready E s t ch r = some u →
    ∀ p, image s.current p ≠ image t p → ∃ op ∈ menuOf E s,
      ∃ w ∈ op.writes, w.pos = p ∧ w.next = image t p := by
  intro E s t ch r u h p hne
  rcases noHiddenChoice E s t ch r u h with ⟨bs, hsub, hacc⟩
  have hcur : u.current = t :=
    (Lab.Integration.sourceIdentity E s (proposed s t ch bs) r u hacc).2.2
  rw [← hcur] at hne
  rcases Lab.Integration.noOffPlan E s (proposed s t ch bs) r u hacc p hne with
    ⟨op, hop, w, hw, hpos, _, hnext⟩
  rw [hcur] at hnext
  exact ⟨op, hsub.subset hop, w, hw, hpos, hnext⟩

theorem exactSeal : ∀ E s t src es ls ch r,
    (sealed E s t src es ls ch r).isSome ↔
      Honest s.current t src es ls ∧ Ordinary (packetOf src es ls) ∧
      ∃ bs, FromSource E s t ch r bs := by
  intro E s t src es ls ch r
  unfold sealed
  cases hsc : screened s.current t src es ls with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Option.isSome_none, false_iff]
    rintro ⟨hHon, hOrd, _⟩
    have ht : screened s.current t src es ls = true :=
      (Lab.Projection.equivalent s.current t src es ls).mpr ⟨hHon, hOrd⟩
    rw [hsc] at ht
    cases ht
  | true =>
    simp only [↓reduceIte, soundComplete]
    have hEq := (Lab.Projection.equivalent s.current t src es ls).mp hsc
    exact ⟨fun h => ⟨hEq.1, hEq.2, h⟩, fun h => h.2.2⟩

theorem finalFrame : ∀ E s t src es ls ch r u, sealed E s t src es ls ch r = some u →
    ∀ p, image s.current p ≠ image u.current p →
      p ∈ src.sites ∧ ∃ op ∈ menuOf E s, p ∈ slots op.writes := by
  intro E s t src es ls ch r u h p hne
  unfold sealed at h
  cases hsc : screened s.current t src es ls with
  | false =>
    rw [hsc] at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    cases h
  | true =>
    rw [hsc] at h
    simp only [↓reduceIte] at h
    have hcur : u.current = t := (noReplayDrift E s t ch r u h).1
    rw [hcur] at hne
    have hatt : attest s.current t src es ls = true := by
      unfold screened at hsc
      exact (Bool.and_eq_true _ _).mp hsc |>.1
    constructor
    · by_contra hnot
      exact hne (Lab.Projection.noForeign s.current t src es ls hatt p hnot)
    · rcases noOffDraft E s t ch r u h p hne with ⟨op, hop, w, hw, hpos, _⟩
      exact ⟨op, hop, List.mem_map.mpr ⟨w, hw, hpos⟩⟩

theorem finalLink : ∀ E s t src es ls ch r u, sealed E s t src es ls ch r = some u →
    ∀ l ∈ ls, l.old ≠ l.next → Located s.current u.current l ∧ Connect l ∧ Fixed l := by
  intro E s t src es ls ch r u h l hl hne
  unfold sealed at h
  cases hsc : screened s.current t src es ls with
  | false =>
    rw [hsc] at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    cases h
  | true =>
    rw [hsc] at h
    simp only [↓reduceIte] at h
    have hcur : u.current = t := (noReplayDrift E s t ch r u h).1
    rcases (Lab.Projection.equivalent s.current t src es ls).mp hsc with ⟨hHon, hOrd⟩
    refine ⟨?_, ?_⟩
    · rw [hcur]
      exact hHon.2.2.2.2 l hl
    · rcases hOrd.1 l hl with heq | hcf
      · exact absurd heq hne
      · exact hcf

theorem finalPublication : ∀ E s t src es ls ch r u, sealed E s t src es ls ch r = some u →
    output E u ≠ s.initial → active u.ledger = ∅ ∧ u.current = t ∧
      ∃ x, r = some x ∧ usable E s.initial t x = true := by
  intro E s t src es ls ch r u h hout
  unfold sealed at h
  cases hsc : screened s.current t src es ls with
  | false =>
    rw [hsc] at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    cases h
  | true =>
    rw [hsc] at h
    simp only [↓reduceIte] at h
    rcases noHiddenChoice E s t ch r u h with ⟨bs, _, hacc⟩
    rcases (Lab.Integration.accept_some E s (proposed s t ch bs) r u).mp hacc with
      ⟨v, _, ⟨_, rfl⟩ | ⟨hact, x, hr, hus, rfl⟩⟩
    · exact absurd rfl hout
    · exact ⟨hact, rfl, x, hr, hus⟩

theorem targets : SearchTargets :=
  ⟨candidateIff, commitIff, soundComplete, noHiddenChoice, originFree, planIndependent,
    observable, completeForUnordered, noReplayDrift, squash, noIntermediateGrant,
    noOffDraft, exactSeal, finalFrame, finalLink, finalPublication⟩

end Suite.Lab.Search
