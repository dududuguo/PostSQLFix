import Suite.Refinement
import ProofLab.Boundary
set_option autoImplicit false
namespace Suite.Lab.Refinement
open V1

private theorem option_or_eq_none {α : Type} (a b : Option α) :
    a.or b = none ↔ a = none ∧ b = none := by
  cases a <;> simp

private theorem edge_eq_iff (e f : Bridge.Edge) : edge e = edge f ↔ e = f := by
  rcases e with ⟨⟨elr, elc⟩, ⟨err, erc⟩⟩
  rcases f with ⟨⟨flr, flc⟩, ⟨frr, frc⟩⟩
  simp [edge, ref]

private theorem named_scopeAt (q : Bridge.Query) (i : Nat) (hn : named (Bridge.sources q)) :
    named (Bridge.scopeAt q i) := by
  intro s hs
  exact hn s (List.mem_of_mem_take hs)

theorem binding : ∀ db ss r, named ss →
    localBound (level db ss) (ref r) = Bridge.binds db ss r := by
  intro db ss r hn
  rw [Bool.eq_iff_iff, Lab.Boundary.valid, Bridge.Work.RunLoc.bindsIff]
  unfold ValidRole level ref Bridge.Bound
  simp only [List.mem_map]
  constructor
  · rintro ⟨_, _, ⟨s, hs, rfl⟩, hrole, hcol⟩
    simp only [List.mem_flatMap, List.mem_filter, beq_iff_eq] at hcol
    rcases hcol with ⟨t, ⟨htdb, htab⟩, htc⟩
    exact ⟨s, hs, hrole, t, htdb, htab, htc⟩
  · rintro ⟨s, hs, hrole, t, htdb, htab, htc⟩
    refine ⟨hrole ▸ hn s hs, ⟨s.role, (db.filter (·.table == s.table)).flatMap Bridge.Relation.columns, s.table⟩,
      ⟨s, hs, rfl⟩, hrole, ?_⟩
    simp only [List.mem_flatMap, List.mem_filter, beq_iff_eq]
    exact ⟨t, ⟨htdb, htab⟩, htc⟩

theorem unchanged : ∀ r s, ref r = ref s ↔ r = s := by
  intro r s
  cases r; cases s
  simp [ref]

theorem visible : ∀ ss name, name ∈ ss.map Bridge.Source.role ↔ Bridge.Visible ss name := by
  intro ss name
  simp [Bridge.Visible]

private theorem single_gen (blk ord : Nat) (la ra : List String)
    (l : List Bridge.Source) (a : String) (e f : Bridge.Edge) (hn : named l) :
    edgeVeto ⟨blk, ord, la, ra, l.map Bridge.Source.role, a, edge e, edge f⟩ = none ↔
      Bridge.EdgeRel l a e f := by
  rw [Lab.Boundary.edge]
  unfold LinkOK Connect Fixed Bridge.EdgeRel
  dsimp only
  rw [edge_eq_iff]
  simp only [edge, ref, visible]
  constructor
  · rintro (heq | ⟨⟨_, _, hne, hfl, hfr, hint⟩, hfixl, hfixr⟩)
    · exact Or.inl heq
    · refine Or.inr ⟨hfl, hfr, hfixl, hfixr, hne, ?_⟩
      rcases hint with hl | hr
      · exact Or.inl hl.symm
      · exact Or.inr hr.symm
  · rintro (heq | ⟨hfl, hfr, hfixl, hfixr, hne, hint⟩)
    · exact Or.inl heq
    · rcases hfl with ⟨sl, hsl, hrl⟩
      rcases hfr with ⟨sr, hsr, hrr⟩
      refine Or.inr ⟨⟨hrl ▸ hn sl hsl, hrr ▸ hn sr hsr, hne, ⟨sl, hsl, hrl⟩, ⟨sr, hsr, hrr⟩, ?_⟩,
        hfixl, hfixr⟩
      rcases hint with hl | hr
      · exact Or.inl hl.symm
      · exact Or.inr hr.symm

theorem single : ∀ l a e f, named l →
    (edgeVeto ⟨0,0,[],[],l.map Bridge.Source.role,a,edge e,edge f⟩ = none ↔
      Bridge.EdgeRel l a e f) :=
  fun l a e f hn => single_gen 0 0 [] [] l a e f hn

theorem pointwise : ∀ db q t, named (Bridge.sources q) →
    (firstVeto (editVeto (level db (Bridge.sources q))) (slots q t) = none ↔
      ∀ r s, Bridge.Occurs q t r s → r ≠ s →
        ¬ Bridge.Bound db (Bridge.sources q) r ∧ Bridge.Bound db (Bridge.sources q) s) := by
  intro db q t hn
  rw [Lab.Boundary.first]
  unfold slots
  simp only [List.mem_map, Prod.exists, forall_exists_index, and_imp,
    Lab.Boundary.edit, Bridge.Work.Rep.positions]
  have hvalid : ∀ x, ValidRole (level db (Bridge.sources q)) (ref x) ↔
      Bridge.Bound db (Bridge.sources q) x := fun x => by
    rw [← Lab.Boundary.valid, binding db (Bridge.sources q) x hn, Bridge.Work.RunLoc.bindsIff]
  constructor
  · intro h r s hocc hne
    rcases h _ r s hocc rfl with heq | hbd
    · exact absurd ((unchanged r s).mp heq) hne
    · exact ⟨fun hb => hbd.1 ((hvalid r).mpr hb), (hvalid s).mp hbd.2⟩
  · rintro h _ r s hocc rfl
    unfold EditOK
    by_cases hrs : r = s
    · exact Or.inl ((unchanged r s).mpr hrs)
    · obtain ⟨hnb, hbs⟩ := h r s hocc hrs
      exact Or.inr ⟨fun hv => hnb ((hvalid r).mp hv), (hvalid s).mpr hbs⟩

theorem graph : ∀ q t, named (Bridge.sources q) → Bridge.Shape q t →
    (firstVeto edgeVeto (links q t) = none ↔ Bridge.JoinRel q t) := by
  intro q t hn hsh
  obtain ⟨_, _, hjoins, _, _, _⟩ := hsh
  rw [Lab.Boundary.first]
  unfold links Bridge.JoinRel Bridge.Across
  simp only [List.mem_flatMap, List.mem_map, List.mem_zipIdx_iff_getElem?,
    List.getElem?_zip_eq_some]
  constructor
  · intro h
    refine ⟨hjoins.1, fun i a b ha hb => ?_⟩
    refine ⟨(hjoins.2 i a b ha hb).2.2, fun j x y hx hy => ?_⟩
    have hv := h _ ⟨((a, b), i), ⟨ha, hb⟩, ((x, y), j), ⟨hx, hy⟩, rfl⟩
    exact (single_gen 0 i [toString i, toString j, "left"] [toString i, toString j, "right"]
      (Bridge.scopeAt q i) a.src.role x y (named_scopeAt q i hn)).mp hv
  · rintro ⟨_, h⟩ _ ⟨⟨⟨a, b⟩, i⟩, ⟨ha, hb⟩, ⟨⟨x, y⟩, j⟩, ⟨hx, hy⟩, rfl⟩
    exact (single_gen 0 i [toString i, toString j, "left"] [toString i, toString j, "right"]
      (Bridge.scopeAt q i) a.src.role x y (named_scopeAt q i hn)).mpr ((h i a b ha hb).2 j x y hx hy)

theorem agreement : ∀ db gs q t, named (Bridge.sources q) →
    checked db gs q t = Bridge.strict db gs q t := by
  intro db gs q t hn
  cases hcur : Bridge.current gs q t with
  | false =>
    simp [checked, Bridge.strict, hcur]
  | true =>
    have hsh : Bridge.Shape q t := Bridge.Work.Leg.current_shape gs q t hcur
    rw [Bool.eq_iff_iff]
    simp only [checked, V1.guard, Bridge.strict, hcur, Bool.true_and, Bool.and_eq_true,
      Option.isNone_iff_eq_none, boundary, packet, option_or_eq_none,
      graph q t hn hsh, ← Bridge.Work.Delta.graphExact q t hsh, pointwise db q t hn]
    have hpairs : (∀ r s, Bridge.Occurs q t r s → r ≠ s →
        ¬ Bridge.Bound db (Bridge.sources q) r ∧ Bridge.Bound db (Bridge.sources q) s) ↔
        ((Bridge.pairs q t).all fun p =>
          p.1 == p.2 || (!Bridge.binds db (Bridge.sources q) p.1 && Bridge.binds db (Bridge.sources q) p.2)) = true := by
      simp only [List.all_eq_true, Prod.forall, Bridge.Work.Rep.positions, Bool.or_eq_true,
        beq_iff_eq, Bool.and_eq_true, Bool.not_eq_true']
      constructor
      · intro h r s hocc
        by_cases hrs : r = s
        · exact Or.inl hrs
        · obtain ⟨hnb, hbs⟩ := h r s hocc hrs
          refine Or.inr ⟨?_, (Bridge.Work.RunLoc.bindsIff db (Bridge.sources q) s).mpr hbs⟩
          cases hbr : Bridge.binds db (Bridge.sources q) r with
          | false => rfl
          | true => exact absurd ((Bridge.Work.RunLoc.bindsIff db (Bridge.sources q) r).mp hbr) hnb
      · intro h r s hocc hne
        rcases h r s hocc with heq | ⟨hrf, hst⟩
        · exact absurd heq hne
        · refine ⟨fun hbr => ?_, (Bridge.Work.RunLoc.bindsIff db (Bridge.sources q) s).mp hst⟩
          have hrt := (Bridge.Work.RunLoc.bindsIff db (Bridge.sources q) r).mpr hbr
          rw [hrf] at hrt
          cases hrt
    rw [hpairs]
    tauto

theorem p2 : ∀ db gs q t, named (Bridge.sources q) → checked db gs q t →
    Bridge.Plan db gs q t (Bridge.edits q t) := by
  intro db gs q t hn h
  rw [agreement db gs q t hn] at h
  exact ⟨(Bridge.Work.Jn.characterization db gs q t).mp h, Bridge.Work.Delta.editExact q t⟩

theorem descent : ∀ db gs q t, named (Bridge.sources q) → checked db gs q t → q ≠ t →
    (Bridge.active db t).card < (Bridge.active db q).card := by
  intro db gs q t hn h hne
  rw [agreement db gs q t hn] at h
  exact Bridge.Work.Delta.noOpOrDecrease db gs q t h hne

theorem noAuthority : ∀ db gs q t, checked db gs q t → Bridge.current gs q t := by
  intro db gs q t h
  simp only [checked, Bool.and_eq_true] at h
  exact h.1.1

theorem emptyExtension : ∀ db gs q t snap, named (Bridge.sources q) →
    (Bridge.current gs q t && guard db q t && extended snap [] (packet db q t)) =
      Bridge.strict db gs q t := by
  intro db gs q t snap hn
  have hext : extended snap [] (packet db q t) = (boundary (packet db q t)).isNone := by
    rw [Bool.eq_iff_iff, Lab.Boundary.empty, Option.isNone_iff_eq_none]
  rw [hext]
  exact agreement db gs q t hn

theorem preservesLegacy : ∀ db gs q t snap ps, named (Bridge.sources q) →
    Bridge.strict db gs q t → extended snap ps (packet db q t) := by
  intro db gs q t snap ps hn h
  rw [← agreement db gs q t hn] at h
  simp only [checked, Bool.and_eq_true, Option.isNone_iff_eq_none] at h
  exact Lab.Boundary.conservative snap ps (packet db q t) h.2

theorem targets : V1.Targets :=
  ⟨binding, unchanged, visible, single, pointwise, graph, agreement, p2, descent, noAuthority,
   emptyExtension, preservesLegacy⟩

end Suite.Lab.Refinement
