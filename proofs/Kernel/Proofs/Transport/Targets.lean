import Transport

/-!
# Proofs of `PostSQLFix.Transport.Targets`
-/

namespace PostSQLFix.Transport.Proofs

open PostSQLFix PostSQLFix.Transport

/-! ## Unfolding lemmas -/

theorem stage_cons (s : Snapshot) (w : Finset Nat) (m : Map) (a b : Nat)
    (rest : List (Nat × Nat)) :
    stage s w m ((a, b) :: rest) =
      if (a ∉ s.raw || b ∉ w || b ∈ s.history) = true then none
      else (lock m a (key s.names a)).bind fun m₁ =>
        (lock m₁ b (key s.names a)).bind fun m₂ => stage s w m₂ rest := rfl

theorem prepare_eq (s : Snapshot) (w : Finset Nat) (ps : List (Nat × Nat)) :
    prepare s w ps = (stage s w s.names ps).bind fun m =>
      if ∀ x ∈ s.raw, key m x = key s.names x then some m else none := rfl

/-! ## `lock` and `stage` -/

theorem lock_spec {m m' : Map} {x k : Nat} (h : lock m x k = some m') :
    (∀ y v, m y = some v → m' y = some v) ∧ m' x = some k := by
  unfold lock at h
  cases hx : m x with
  | some v =>
    rw [hx] at h
    by_cases hv : v = k
    · subst hv
      simp only [if_true, Option.some.injEq] at h
      subst h
      exact ⟨fun _ _ h => h, hx⟩
    · simp [hv] at h
  | none =>
    rw [hx] at h
    simp only [Option.some.injEq] at h
    subst h
    refine ⟨fun y v hy => ?_, by simp⟩
    by_cases hyx : y = x
    · subst hyx
      rw [hx] at hy
      cases hy
    · simp [hyx, hy]

theorem stage_spec (s : Snapshot) (w : Finset Nat) :
    ∀ (ps : List (Nat × Nat)) (m m' : Map), stage s w m ps = some m' →
      (∀ y v, m y = some v → m' y = some v) ∧
      ∀ a b, (a, b) ∈ ps → a ∈ s.raw ∧ b ∈ w ∧ b ∉ s.history ∧
        m' a = some (key s.names a) ∧ m' b = some (key s.names a) := by
  intro ps
  induction ps with
  | nil =>
    intro m m' h
    simp only [stage, Option.some.injEq] at h
    subst h
    exact ⟨fun _ _ h => h, fun _ _ h => by cases h⟩
  | cons p rest ih =>
    intro m m' h
    obtain ⟨a, b⟩ := p
    rw [stage_cons] at h
    split at h
    · cases h
    · rename_i hc
      obtain ⟨m₁, h₁, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨m₂, h₂, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨e1, a1⟩ := lock_spec h₁
      obtain ⟨e2, b2⟩ := lock_spec h₂
      obtain ⟨e3, w3⟩ := ih m₂ m' h
      have hc' : a ∈ s.raw ∧ b ∈ w ∧ b ∉ s.history := by simpa [and_assoc] using hc
      refine ⟨fun y v hy => e3 _ _ (e2 _ _ (e1 _ _ hy)), ?_⟩
      intro a' b' hab
      rcases List.mem_cons.mp hab with heq | hmem
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        exact ⟨hc'.1, hc'.2.1, hc'.2.2, e3 _ _ (e2 _ _ a1), e3 _ _ b2⟩
      · exact w3 a' b' hmem

theorem prepare_spec {s : Snapshot} {w : Finset Nat} {ps : List (Nat × Nat)} {m : Map}
    (h : prepare s w ps = some m) :
    stage s w s.names ps = some m ∧ ∀ x ∈ s.raw, key m x = key s.names x := by
  rw [prepare_eq] at h
  obtain ⟨m₁, h₁, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · rename_i hk
    simp only [Option.some.injEq] at h
    subst h
    exact ⟨h₁, hk⟩
  · cases h

/-! ## OldStable and Witnesses -/

theorem oldStable : OldStable := by
  intro s w ps m h
  obtain ⟨hst, hk⟩ := prepare_spec h
  obtain ⟨hmono, _⟩ := stage_spec s w ps _ _ hst
  exact ⟨Finset.image_congr (fun x hx => hk x hx), hk, hmono⟩

theorem witnesses : Witnesses := by
  intro s w ps m h a b hab
  obtain ⟨hst, _⟩ := prepare_spec h
  exact (stage_spec s w ps _ _ hst).2 a b hab

/-! ## OrderIndependent -/

theorem lock_comm {α : Type} (m : Map) (x k y j : Nat) (f : Map → Option α) :
    ((lock m x k).bind fun m₁ => (lock m₁ y j).bind f) =
    ((lock m y j).bind fun m₁ => (lock m₁ x k).bind f) := by
  by_cases hxy : x = y
  · subst hxy
    unfold lock
    cases hx : m x with
    | some v =>
      by_cases hk : v = k
      · subst hk
        by_cases hj : v = j
        · subst hj; simp [hx]
        · simp [hx, hj]
      · by_cases hj : v = j
        · subst hj; simp [hx, hk]
        · simp [hk, hj]
    | none =>
      by_cases hkj : k = j
      · subst hkj; simp
      · simp [hkj, Ne.symm hkj]
  · have hyx : y ≠ x := Ne.symm hxy
    unfold lock
    cases hx : m x with
    | some v =>
      cases hy : m y with
      | some u =>
        by_cases hk : v = k <;> by_cases hj : u = j <;> simp [hx, hy, hk, hj]
      | none =>
        by_cases hk : v = k <;> simp [hx, hy, hk, hxy]
    | none =>
      cases hy : m y with
      | some u =>
        by_cases hj : u = j <;> simp [hx, hy, hj, hyx]
      | none =>
        simp only [hx, hy, hxy, hyx, if_false, Option.bind_some]
        congr 1
        funext z
        by_cases hzx : z = x
        · subst hzx; simp [hxy]
        · simp [hzx]

theorem four_comm {α : Type} (m : Map) (a k1 b c k3 d : Nat) (g : Map → Option α) :
    ((lock m c k3).bind fun m1 => (lock m1 d k3).bind fun m2 =>
      (lock m2 a k1).bind fun m3 => (lock m3 b k1).bind g) =
    ((lock m a k1).bind fun m1 => (lock m1 b k1).bind fun m2 =>
      (lock m2 c k3).bind fun m3 => (lock m3 d k3).bind g) := by
  have s1 : ∀ m1 : Map,
      ((lock m1 d k3).bind fun m2 => (lock m2 a k1).bind fun m3 => (lock m3 b k1).bind g) =
      ((lock m1 a k1).bind fun m2 => (lock m2 d k3).bind fun m3 => (lock m3 b k1).bind g) :=
    fun m1 => lock_comm m1 d k3 a k1 _
  have s2 : ∀ m2 : Map,
      ((lock m2 d k3).bind fun m3 => (lock m3 b k1).bind g) =
      ((lock m2 b k1).bind fun m3 => (lock m3 d k3).bind g) :=
    fun m2 => lock_comm m2 d k3 b k1 _
  have s3 :
      ((lock m c k3).bind fun m1 => (lock m1 a k1).bind fun m2 =>
        (lock m2 b k1).bind fun m3 => (lock m3 d k3).bind g) =
      ((lock m a k1).bind fun m1 => (lock m1 c k3).bind fun m2 =>
        (lock m2 b k1).bind fun m3 => (lock m3 d k3).bind g) :=
    lock_comm m c k3 a k1 _
  have s4 : ∀ m1 : Map,
      ((lock m1 c k3).bind fun m2 => (lock m2 b k1).bind fun m3 => (lock m3 d k3).bind g) =
      ((lock m1 b k1).bind fun m2 => (lock m2 c k3).bind fun m3 => (lock m3 d k3).bind g) :=
    fun m1 => lock_comm m1 c k3 b k1 _
  simp only [s1, s2]
  rw [s3]
  simp only [s4]

theorem bind_const_none {α β : Type} (o : Option α) :
    (o.bind fun _ => (none : Option β)) = none := by
  cases o <;> rfl

theorem stage_perm (s : Snapshot) (w : Finset Nat) {ps qs : List (Nat × Nat)}
    (h : ps.Perm qs) : ∀ m, stage s w m ps = stage s w m qs := by
  induction h with
  | nil => intro m; rfl
  | cons p _ ih =>
    intro m
    obtain ⟨a, b⟩ := p
    simp only [stage_cons, ih]
  | swap p q l =>
    intro m
    obtain ⟨a, b⟩ := p
    obtain ⟨c, d⟩ := q
    simp only [stage_cons]
    by_cases h1 : (a ∉ s.raw || b ∉ w || b ∈ s.history) = true <;>
      by_cases h2 : (c ∉ s.raw || d ∉ w || d ∈ s.history) = true <;>
      simp only [h1, h2, if_true, if_false, bind_const_none, Bool.false_eq_true]
    exact four_comm m a _ b c _ d _
  | trans _ _ ih1 ih2 => intro m; rw [ih1, ih2]

theorem orderIndependent : OrderIndependent := by
  intro s w ps qs h
  rw [prepare_eq, prepare_eq, stage_perm s w h]

/-! ## commit -/

theorem commit_of_prepare {s : Snapshot} {w : Finset Nat} {ps : List (Nat × Nat)} {m : Map}
    (h : prepare s w ps = some m) :
    commit s w ps =
      if (keys m w).card < (active s).card ∧ Disjoint (keys m w) s.history then
        some ⟨w, m, s.history ∪ (active s \ keys m w)⟩
      else none := by
  unfold commit
  rw [h]
  rfl

theorem commit_spec {s : Snapshot} {w : Finset Nat} {ps : List (Nat × Nat)} {t : Snapshot}
    (h : commit s w ps = some t) :
    ∃ m, prepare s w ps = some m ∧ (keys m w).card < (active s).card ∧
      Disjoint (keys m w) s.history ∧ t = ⟨w, m, s.history ∪ (active s \ keys m w)⟩ := by
  cases hp : prepare s w ps with
  | none =>
    unfold commit at h
    rw [hp] at h
    cases h
  | some m =>
    rw [commit_of_prepare hp] at h
    split at h
    · rename_i hc
      simp only [Option.some.injEq] at h
      exact ⟨m, rfl, hc.1, hc.2, h.symm⟩
    · cases h

/-! ## GateAgreement -/

theorem gate_view (s : Snapshot) (w : Finset Nat) (m : Map) :
    gate (view m) (project s) (.candidate w ()) =
      if (keys m w).card ≥ (active s).card then .reject .noProgress
      else if (keys m w ∩ s.history).card ≠ 0 then .reject .regression
      else .accept {()} ⟨w, keys m w, s.history ∪ (active s \ keys m w)⟩ := by
  rfl

theorem gateAgreement : GateAgreement := by
  intro s w ps m h
  rw [commit_of_prepare h, gate_view]
  by_cases h1 : (keys m w).card < (active s).card
  · have h1' : ¬ (keys m w).card ≥ (active s).card := by omega
    rw [if_neg h1']
    by_cases h2 : Disjoint (keys m w) s.history
    · have h2' : ¬ (keys m w ∩ s.history).card ≠ 0 := by
        rw [not_not, Finset.card_eq_zero]
        exact Finset.disjoint_iff_inter_eq_empty.mp h2
      rw [if_neg h2', if_pos ⟨h1, h2⟩]
      rfl
    · have h2' : (keys m w ∩ s.history).card ≠ 0 := by
        rw [Ne, Finset.card_eq_zero, ← Finset.disjoint_iff_inter_eq_empty]
        exact h2
      rw [if_pos h2', if_neg (fun h => h2 h.2)]
      rfl
  · have h1' : (keys m w).card ≥ (active s).card := by omega
    rw [if_pos h1', if_neg (fun h => h1 h.1)]
    rfl

/-! ## ExactRetirement -/

theorem exactRetirement : ExactRetirement := by
  intro s w ps t h
  obtain ⟨m, hp, h1, h2, rfl⟩ := commit_spec h
  show w = w ∧ (keys m w).card < (active s).card ∧
    Disjoint (keys m w) (s.history ∪ (active s \ keys m w)) ∧
    s.history ∪ (active s \ keys m w) = s.history ∪ (active s \ keys m w) ∧
    ∀ a b, (a, b) ∈ ps → key s.names a ∉ s.history ∪ (active s \ keys m w)
  refine ⟨rfl, h1, ?_, rfl, ?_⟩
  · rw [Finset.disjoint_union_right]
    exact ⟨h2, Finset.disjoint_sdiff⟩
  · intro a b hab
    obtain ⟨_, hb, _, _, hmb⟩ := witnesses s w ps m hp a b hab
    have hin : key s.names a ∈ keys m w := by
      unfold keys
      exact Finset.mem_image.mpr ⟨b, hb, by simp [key, hmb]⟩
    simp only [Finset.mem_union, Finset.mem_sdiff, not_or, not_and, not_not]
    exact ⟨fun hH => Finset.disjoint_left.mp h2 hin hH, fun _ => hin⟩

/-! ## NoResurrection -/

theorem reach_ind {P : Snapshot → Prop} {t u : Snapshot} (hr : Reach t u) (h0 : P t)
    (hs : ∀ p q w ps, P p → commit p w ps = some q → P q) : P u := by
  induction hr with
  | refl => exact h0
  | step _ hc ih => exact hs _ _ _ _ ih hc

theorem commit_step {p q : Snapshot} {w : Finset Nat} {ps : List (Nat × Nat)}
    (h : commit p w ps = some q) :
    (∀ x k, p.names x = some k → q.names x = some k) ∧
      q.history = p.history ∪ (active p \ active q) ∧ Disjoint (active q) q.history := by
  obtain ⟨_, _, hdis, hhist, _⟩ := exactRetirement p w ps q h
  obtain ⟨m, hp, _, _, hq⟩ := commit_spec h
  subst hq
  exact ⟨(oldStable p w ps m hp).2.2, hhist, hdis⟩

theorem mem_active_of {p : Snapshot} {x K : Nat} (hx : x ∈ p.raw) (hn : p.names x = some K) :
    K ∈ active p := by
  have : key p.names x ∈ active p := Finset.mem_image_of_mem (key p.names) hx
  simpa [key, hn] using this

theorem noResurrection : NoResurrection := by
  intro s w ps t a b u v hc hab htu hK huv
  obtain ⟨_, _, hdis, _, hwit⟩ := exactRetirement s w ps t hc
  obtain ⟨m, hp, _, _, ht⟩ := commit_spec hc
  obtain ⟨_, hb, _, hma, hmb⟩ := witnesses s w ps m hp a b hab
  have hta : t.names a = some (key s.names a) := by rw [ht]; exact hma
  have htb : t.names b = some (key s.names a) := by rw [ht]; exact hmb
  have hKt : key s.names a ∈ active t := by
    rw [ht]
    exact mem_active_of (p := ⟨w, m, _⟩) hb hmb
  -- invariant from t to u
  have hu := reach_ind (P := fun p => p.names a = some (key s.names a) ∧
      p.names b = some (key s.names a) ∧
      (key s.names a ∈ active p ∨ key s.names a ∈ p.history) ∧
      Disjoint (active p) p.history) htu ⟨hta, htb, Or.inl hKt, hdis⟩ (by
    intro p q w' ps' ⟨hpa, hpb, hor, _⟩ hcq
    obtain ⟨hmono, hhist, hdq⟩ := commit_step hcq
    refine ⟨hmono _ _ hpa, hmono _ _ hpb, ?_, hdq⟩
    rw [hhist]
    by_cases hq : key s.names a ∈ active q
    · exact Or.inl hq
    · right
      rcases hor with h | h
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨h, hq⟩)
      · exact Finset.mem_union_left _ h)
  obtain ⟨hua, hub, hor, hud⟩ := hu
  have hKu : key s.names a ∈ u.history := hor.resolve_left hK
  -- invariant from u to v
  have hv := reach_ind (P := fun p => p.names a = some (key s.names a) ∧
      p.names b = some (key s.names a) ∧ key s.names a ∈ p.history ∧
      Disjoint (active p) p.history) huv ⟨hua, hub, hKu, hud⟩ (by
    intro p q w' ps' ⟨hpa, hpb, hH, _⟩ hcq
    obtain ⟨hmono, hhist, hdq⟩ := commit_step hcq
    refine ⟨hmono _ _ hpa, hmono _ _ hpb, ?_, hdq⟩
    rw [hhist]
    exact Finset.mem_union_left _ hH)
  obtain ⟨hva, hvb, hKv, hvd⟩ := hv
  refine ⟨fun ha => ?_, fun hb' => ?_, hKv⟩
  · exact Finset.disjoint_left.mp hvd (mem_active_of ha hva) hKv
  · exact Finset.disjoint_left.mp hvd (mem_active_of hb' hvb) hKv

/-! ## Examples -/

theorem examples : Examples := by
  unfold Examples
  refine ⟨⟨_, rfl, by decide, by decide⟩, by decide, by decide,
    ⟨_, _, rfl, by decide, by decide, rfl, by decide, by decide, by decide⟩⟩

/-! ## Final target -/

theorem targets : Targets :=
  ⟨oldStable, witnesses, orderIndependent, gateAgreement, exactRetirement, noResurrection,
    examples⟩

end PostSQLFix.Transport.Proofs
