import Bridge.Targets
set_option autoImplicit false
namespace Bridge.Work.RunLoc
open PostSQLFix Bridge

private theorem nodup_eraseDups : ∀ (l : List Key), l.eraseDups.Nodup
  | [] => List.nodup_nil
  | a :: as => by
    rw [List.eraseDups_cons, List.nodup_cons]
    refine ⟨?_, nodup_eraseDups (as.filter (· != a))⟩
    intro hmem
    rw [List.mem_eraseDups, List.mem_filter] at hmem
    exact (bne_iff_ne.mp hmem.2) rfl
termination_by l => l.length
decreasing_by
  exact Nat.lt_succ_of_le (List.length_filter_le _ _)

theorem eraseDups_length : ∀ (l : List Key), l.eraseDups.length = l.toFinset.card := by
  intro l
  have hset : l.eraseDups.toFinset = l.toFinset := by
    ext k
    simp only [List.mem_toFinset, List.mem_eraseDups]
  rw [← hset, List.toFinset_card_of_nodup (nodup_eraseDups l)]

theorem executed_iff : ∀ z, executed z = true ↔ (z = .empty ∨ z = .rows) := by
  intro z
  cases z
  · constructor
    · intro h; cases h
    · rintro (h | h) <;> cases h
  · constructor
    · intro h; cases h
    · rintro (h | h) <;> cases h
  · exact ⟨fun _ => Or.inl rfl, fun _ => rfl⟩
  · exact ⟨fun _ => Or.inr rfl, fun _ => rfl⟩

theorem bindsIff : ∀ db ss r, binds db ss r = true ↔ Bound db ss r := by
  intro db ss r
  simp only [binds, Bound, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem]

theorem assess : ∀ v h w, progress v h w = true ↔
    (w.toFinset.card < v.toFinset.card ∧ Disjoint w.toFinset h.toFinset) := by
  intro v h w
  simp only [progress, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, eraseDups_length, Finset.disjoint_left, List.mem_toFinset]
  constructor
  · rintro ⟨hdisj, hcard⟩
    refine ⟨hcard, fun k hkw hkh => ?_⟩
    have hnot : h.contains k = false := hdisj k hkw
    have hmem : h.contains k = true := List.contains_iff_mem.mpr hkh
    rw [hnot] at hmem
    cases hmem
  · rintro ⟨hcard, hdisj⟩
    refine ⟨fun k hkw => ?_, hcard⟩
    cases hc : h.contains k
    · rfl
    · exact absurd (List.contains_iff_mem.mp hc) (hdisj hkw)

theorem rememberExact : ∀ h v w, (remember h v w).toFinset =
    h.toFinset ∪ (v.toFinset \ w.toFinset) := by
  intro h v w
  ext k
  simp only [remember, List.mem_toFinset, List.mem_eraseDups, List.mem_append, List.mem_filter,
    Bool.not_eq_true', Finset.mem_union, Finset.mem_sdiff]
  constructor
  · rintro (hkh | ⟨hkv, hnot⟩)
    · exact Or.inl hkh
    · refine Or.inr ⟨hkv, fun hkw => ?_⟩
      have hmem : w.contains k = true := List.contains_iff_mem.mpr hkw
      rw [hnot] at hmem
      cases hmem
  · rintro (hkh | ⟨hkv, hnot⟩)
    · exact Or.inl hkh
    · refine Or.inr ⟨hkv, ?_⟩
      cases hc : w.contains k
      · rfl
      · exact absurd (List.contains_iff_mem.mp hc) hnot

theorem noDraftPrivilege : ∀ db gs s t o o' z, step db gs s t o z = step db gs s t o' z :=
  fun _ _ _ _ _ _ _ => rfl

theorem step_some : ∀ db gs s t o z u, step db gs s t o z = some u ↔
    (progress (faults db s.sql) s.history (faults db t) = true ∧
     strict db gs s.sql t = true ∧
     ((faults db t).isEmpty = false ∨ executed z = true) ∧
     u = ⟨t, remember s.history (faults db s.sql) (faults db t)⟩) := by
  intro db gs s t o z u
  unfold step
  dsimp only
  split
  · rename_i hc
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hc
    rcases hc with ⟨⟨hp, hs⟩, hne⟩
    constructor
    · intro h
      have hu : ⟨t, remember s.history (faults db s.sql) (faults db t)⟩ = u := Option.some.inj h
      exact ⟨hp, hs, hne, hu.symm⟩
    · rintro ⟨_, _, _, rfl⟩
      rfl
  · rename_i hc
    constructor
    · intro h
      cases h
    · rintro ⟨hp, hs, hne, _⟩
      exfalso
      apply hc
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true']
      exact ⟨⟨hp, hs⟩, hne⟩

theorem noUncheckedClean : ∀ db gs s t o z u, step db gs s t o z = some u →
    active db t = ∅ → z = .empty ∨ z = .rows := by
  intro db gs s t o z u hstep hclean
  rcases (step_some db gs s t o z u).mp hstep with ⟨_, _, hne, _⟩
  cases hf : faults db t with
  | nil =>
    rcases hne with hne | hex
    · rw [hf] at hne
      cases hne
    · exact (executed_iff z).mp hex
  | cons k ks =>
    exfalso
    have hmem : k ∈ active db t := by
      simp only [active, hf, List.mem_toFinset, List.mem_cons, true_or]
    rw [hclean] at hmem
    exact Finset.notMem_empty k hmem

theorem publicationIff : ∀ p r, publish p (some r) ≠ p.original ↔ Public p r := by
  intro p r
  unfold publish
  dsimp only
  split
  · rename_i hc
    simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq, List.isEmpty_iff, executed_iff] at hc
    rcases hc with ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩
    exact ⟨fun _ => ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩, fun _ => h2⟩
  · rename_i hc
    constructor
    · intro hne
      exact absurd rfl hne
    · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
      exfalso
      apply hc
      simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq, List.isEmpty_iff, executed_iff]
      exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩

theorem failClosed : ∀ p r, (¬ ∃ a, r = some a ∧ Public p a) → publish p r = p.original := by
  intro p r hnot
  cases r with
  | none => rfl
  | some a =>
    by_contra hne
    exact hnot ⟨a, rfl, (publicationIff p a).mp hne⟩

theorem noPartial : ∀ p r, p.active ≠ [] → publish p r = p.original := by
  intro p r hne
  apply failClosed
  rintro ⟨a, _, hpub⟩
  exact hne hpub.2.2.2.2.2.2.2.2.1

theorem detection : ∀ db q k, k ∈ active db q ↔
    ∃ r ∈ refs q, ¬ Bound db (sources q) r ∧ key q r = k := by
  intro db q k
  simp only [active, faults, List.mem_toFinset, List.mem_eraseDups, List.mem_map, List.mem_filter,
    Bool.not_eq_true']
  constructor
  · rintro ⟨r, ⟨hr, hnb⟩, hk⟩
    refine ⟨r, hr, ?_, hk⟩
    intro hb
    have ht : binds db (sources q) r = true := (bindsIff db (sources q) r).mpr hb
    rw [hnb] at ht
    cases ht
  · rintro ⟨r, hr, hnb, hk⟩
    refine ⟨r, ⟨hr, ?_⟩, hk⟩
    cases hb : binds db (sources q) r
    · rfl
    · exact absurd ((bindsIff db (sources q) r).mp hb) hnb

theorem originFree : ∀ db g s t a b,
    PostSQLFix.gate (env db g) s (.candidate t a) =
    PostSQLFix.gate (env db g) s (.candidate t b) :=
  fun _ _ _ _ _ _ => rfl

end Bridge.Work.RunLoc
