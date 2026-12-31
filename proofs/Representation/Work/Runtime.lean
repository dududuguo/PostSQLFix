import Work.Delta
import Work.RunLocal
set_option autoImplicit false
namespace Bridge.Work.Rt
open PostSQLFix Bridge Bridge.Work

private theorem faults_isEmpty_iff (db : Catalog) (t : Query) :
    (faults db t).isEmpty = true ↔ active db t = ∅ := by
  simp only [active, List.isEmpty_iff, List.toFinset_eq_empty_iff]

private theorem gate_accept_iff (db : Catalog) (g : Policy) (s : Run) (t : Query) (o : Origin)
    (L : Finset Ref) (u : State Query Key) :
    PostSQLFix.gate (env db g) (embed db s) (.candidate t o) = .accept L u ↔
      (wellFormed db t = true ∧ inScope t = true ∧
       (active db t).card < (active db s.sql).card ∧
       Disjoint (active db t) s.history.toFinset ∧
       0 < (edits s.sql t).card ∧
       edits s.sql t ⊆ available db s.sql ∧
       strict db (g s.sql) s.sql t = true ∧
       L = edits s.sql t ∧
       u = ⟨t, active db t, s.history.toFinset ∪ (active db s.sql \ active db t)⟩) := by
  unfold PostSQLFix.gate env embed Bridge.analyze
  dsimp only
  split_ifs with ha
  · dsimp only
    simp only [Bool.and_eq_true] at ha
    split_ifs with hcard hreg
    · constructor
      · intro h; cases h
      · rintro ⟨_, _, hlt, _⟩
        exact absurd hlt (Nat.not_lt.mpr hcard)
    · constructor
      · intro h; cases h
      · rintro ⟨_, _, _, hdisj, _⟩
        exact hreg (Finset.card_eq_zero.mpr (Finset.disjoint_iff_inter_eq_empty.mp hdisj))
    · have hlt : (active db t).card < (active db s.sql).card := Nat.lt_of_not_ge hcard
      have hdisj : Disjoint (active db t) s.history.toFinset :=
        Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp (Classical.not_not.mp hreg))
      rw [List.find?_cons]
      simp only [decide_true, Bool.true_and]
      cases hp : (decide (0 < (edits s.sql t).card) &&
          decide (edits s.sql t ⊆ available db s.sql) && strict db (g s.sql) s.sql t) with
      | false =>
        rw [List.find?_nil]
        constructor
        · intro h; cases h
        · rintro ⟨_, _, _, _, hpos, helig, hst, _, _⟩
          have ht : (decide (0 < (edits s.sql t).card) &&
              decide (edits s.sql t ⊆ available db s.sql) && strict db (g s.sql) s.sql t) = true := by
            simp only [Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨⟨hpos, helig⟩, hst⟩
          rw [hp] at ht
          cases ht
      | true =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
        rcases hp with ⟨⟨hpos, helig⟩, hst⟩
        constructor
        · intro h
          injection h with hL hu
          exact ⟨ha.1, ha.2, hlt, hdisj, hpos, helig, hst, hL.symm, hu.symm⟩
        · rintro ⟨_, _, _, _, _, _, _, rfl, rfl⟩
          rfl
  · constructor
    · intro h; cases h
    · rintro ⟨hwf, hin, _⟩
      exact absurd (by simp [hwf, hin]) ha

private theorem step_to_gate_parts (db : Catalog) (g : Policy) (s : Run) (t : Query)
    (o : Origin) (z : Status) (u : Run) (hstep : step db (g s.sql) s t o z = some u) :
    wellFormed db t = true ∧ inScope t = true ∧
    (active db t).card < (active db s.sql).card ∧
    Disjoint (active db t) s.history.toFinset ∧
    0 < (edits s.sql t).card ∧
    edits s.sql t ⊆ available db s.sql ∧
    strict db (g s.sql) s.sql t = true ∧
    ((faults db t).isEmpty = false ∨ executed z = true) ∧
    u = ⟨t, remember s.history (faults db s.sql) (faults db t)⟩ := by
  obtain ⟨hp, hs, hne, hu⟩ := (RunLoc.step_some db (g s.sql) s t o z u).mp hstep
  obtain ⟨hcard, hdisj⟩ := (RunLoc.assess (faults db s.sql) s.history (faults db t)).mp hp
  have hneq : s.sql ≠ t := by
    intro heq
    rw [heq] at hcard
    exact Nat.lt_irrefl _ hcard
  have hwf : wellFormed db t = true := (Delta.strict_wellFormed db (g s.sql) s.sql t hs).2
  have hin : inScope t = true := (Delta.strict_inScope db (g s.sql) s.sql t hs).2
  have hpos : 0 < (edits s.sql t).card :=
    Finset.card_pos.mpr (Delta.nonempty db (g s.sql) s.sql t hs hneq)
  have helig : edits s.sql t ⊆ available db s.sql := Delta.eligible db (g s.sql) s.sql t hs
  exact ⟨hwf, hin, hcard, hdisj, hpos, helig, hs, hne, hu⟩

theorem adapter : ∀ db g s t o z,
    (∃ u, step db (g s.sql) s t o z = some u) ↔
    kernelAccept db g s t o ∧ (active db t = ∅ → executed z = true) := by
  intro db g s t o z
  constructor
  · rintro ⟨u, hstep⟩
    obtain ⟨hwf, hin, hcard, hdisj, hpos, helig, hs, hne, _⟩ :=
      step_to_gate_parts db g s t o z u hstep
    refine ⟨⟨edits s.sql t,
      ⟨t, active db t, s.history.toFinset ∪ (active db s.sql \ active db t)⟩, ?_⟩, ?_⟩
    · exact (gate_accept_iff db g s t o _ _).mpr
        ⟨hwf, hin, hcard, hdisj, hpos, helig, hs, rfl, rfl⟩
    · intro hclean
      have hemp : (faults db t).isEmpty = true := (faults_isEmpty_iff db t).mpr hclean
      rcases hne with hfalse | hex
      · rw [hemp] at hfalse
        cases hfalse
      · exact hex
  · rintro ⟨⟨L, u', hgate⟩, hclean⟩
    obtain ⟨_, _, hcard, hdisj, _, _, hs, _, _⟩ :=
      (gate_accept_iff db g s t o L u').mp hgate
    have hp : progress (faults db s.sql) s.history (faults db t) = true :=
      (RunLoc.assess (faults db s.sql) s.history (faults db t)).mpr ⟨hcard, hdisj⟩
    have hne : (faults db t).isEmpty = false ∨ executed z = true := by
      cases hemp : (faults db t).isEmpty with
      | false => exact Or.inl rfl
      | true => exact Or.inr (hclean ((faults_isEmpty_iff db t).mp hemp))
    exact ⟨⟨t, remember s.history (faults db s.sql) (faults db t)⟩,
      (RunLoc.step_some db (g s.sql) s t o z _).mpr ⟨hp, hs, hne, rfl⟩⟩

theorem nextState : ∀ db g s t o z u, step db (g s.sql) s t o z = some u →
    PostSQLFix.gate (env db g) (embed db s) (.candidate t o) =
    .accept (edits s.sql t) (embed db u) := by
  intro db g s t o z u hstep
  obtain ⟨hwf, hin, hcard, hdisj, hpos, helig, hs, _, hu⟩ :=
    step_to_gate_parts db g s t o z u hstep
  refine (gate_accept_iff db g s t o (edits s.sql t) (embed db u)).mpr
    ⟨hwf, hin, hcard, hdisj, hpos, helig, hs, rfl, ?_⟩
  subst hu
  simp only [embed, active, RunLoc.rememberExact]

private theorem trail_props (db : Catalog) (g : Policy) (s t : Run) (htr : Trail db g s t) :
    (active db t.sql).card < (active db s.sql).card ∧
    Disjoint (active db t.sql) s.history.toFinset ∧
    t.history.toFinset = s.history.toFinset ∪ (active db s.sql \ active db t.sql) := by
  obtain ⟨t', o, z, hstep⟩ := htr
  obtain ⟨hp, _, _, hu⟩ := (RunLoc.step_some db (g s.sql) s t' o z t).mp hstep
  obtain ⟨hcard, hdisj⟩ := (RunLoc.assess (faults db s.sql) s.history (faults db t')).mp hp
  subst hu
  refine ⟨hcard, hdisj, ?_⟩
  exact RunLoc.rememberExact s.history (faults db s.sql) (faults db t')

theorem advance : ∀ db g s t, Trail db g s t → (active db t.sql).card < (active db s.sql).card := by
  intro db g s t htr
  exact (trail_props db g s t htr).1

theorem monotoneHistory : ∀ db g s t, Reach db g s t → s.history.toFinset ⊆ t.history.toFinset := by
  intro db g s t h
  induction h with
  | refl => exact Finset.Subset.refl _
  | @push u v _ htr ih =>
    have hhist := (trail_props db g u v htr).2.2
    rw [hhist]
    exact Finset.Subset.trans ih Finset.subset_union_left

theorem neverReturn : ∀ db g s t, Reach db g s t →
    Disjoint s.history.toFinset (active db s.sql) →
    Disjoint s.history.toFinset (active db t.sql) := by
  intro db g s t h hdisj
  cases h with
  | refl => exact hdisj
  | push hsu htr =>
    have hsub := monotoneHistory db g s _ hsu
    have hdisj_u := (trail_props db g _ t htr).2.1
    exact Finset.disjoint_of_subset_left hsub hdisj_u.symm

private theorem active_or_history (db : Catalog) (g : Policy) (s t : Run) (k : Key)
    (h : Reach db g s t) :
    k ∈ active db s.sql → k ∈ active db t.sql ∨ k ∈ t.history.toFinset := by
  induction h with
  | refl => intro hk; exact Or.inl hk
  | @push u v _ htr ih =>
    intro hk
    by_cases hkv : k ∈ active db v.sql
    · exact Or.inl hkv
    · right
      have hhist := (trail_props db g u v htr).2.2
      rw [hhist, Finset.mem_union, Finset.mem_sdiff]
      rcases ih hk with hku | hkh
      · exact Or.inr ⟨hku, hkv⟩
      · exact Or.inl hkh

theorem interval : ∀ db g s t u k, Reach db g s t → Reach db g t u →
    k ∈ active db s.sql → k ∈ active db u.sql → k ∈ active db t.sql := by
  intro db g s t u k hst htu hks hku
  rcases active_or_history db g s t k hst hks with hkt | hkth
  · exact hkt
  · cases htu with
    | refl => exact hku
    | push htx htr =>
      have hkxh := monotoneHistory db g t _ htx hkth
      have hdisj := (trail_props db g _ u htr).2.1
      exact absurd hkxh (Finset.disjoint_left.mp hdisj hku)

theorem runtimeProof : RuntimeTargets :=
  ⟨RunLoc.assess, RunLoc.rememberExact, adapter, nextState, advance, neverReturn, interval,
   monotoneHistory, RunLoc.noDraftPrivilege, RunLoc.noUncheckedClean, RunLoc.publicationIff,
   RunLoc.failClosed, RunLoc.noPartial⟩

end Bridge.Work.Rt
