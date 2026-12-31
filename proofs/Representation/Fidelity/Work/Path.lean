import Fidelity.Path
import FrontierLab.Work.Dominance
import FrontierLab.Work.Diamond
set_option autoImplicit false
namespace Fidelity.Path.Proof
open Suite PostSQLFix.Transport FrontierLab Recovery

private lemma step_of_fresh_false {E : Environment} {p : Cursor} {a : Input}
    (hf : fresh p.visited a = false) : step E p a = none := by
  simp [step, hf]

private lemma step_of_fresh_true {E : Environment} {p : Cursor} {a : Input}
    (hf : fresh p.visited a = true) :
    step E p a = (Dominance.applyOne E p.session a.trial).map fun t => ⟨t, push p.visited a⟩ := by
  unfold step
  rw [hf]
  cases Dominance.applyOne E p.session a.trial <;> rfl

private lemma walk_cons (v : List Nat) (a : Input) (xs : List Input) :
    walk v (a :: xs) = if fresh v a then walk (push v a) xs else none := by
  unfold walk
  rw [List.foldlM_cons]
  cases hf : fresh v a <;> rfl

private lemma run_cons (E : Environment) (p : Cursor) (a : Input) (xs : List Input) :
    run E p (a :: xs) = (step E p a).bind (fun q => run E q xs) := by
  unfold run
  rw [List.foldlM_cons]
  rfl

private lemma follow_cons (E : Environment) (s : Session) (x : Attempt) (xs : List Attempt) :
    Dominance.follow E s (x :: xs) = (Dominance.applyOne E s x).bind (fun t => Dominance.follow E t xs) := by
  unfold Dominance.follow
  rw [List.foldlM_cons]
  rfl

theorem exact : ∀ v a, fresh v a = true ↔ a.src ≠ a.dst ∧ a.dst ∉ v := by
  intro v a
  simp [fresh]

theorem joint : ∀ E p xs, run E p xs =
    (walk p.visited xs).bind fun v =>
      (Dominance.follow E p.session (xs.map Input.trial)).map fun t => Cursor.mk t v := by
  intro E p xs
  induction xs generalizing p with
  | nil =>
    simp [run, walk, Dominance.follow]
  | cons a xs ih =>
    rw [run_cons, walk_cons, List.map_cons, follow_cons]
    cases hf : fresh p.visited a with
    | false =>
      rw [step_of_fresh_false hf]
      simp
    | true =>
      rw [step_of_fresh_true hf]
      simp only [↓reduceIte]
      cases ha : Dominance.applyOne E p.session a.trial with
      | none =>
        simp only [Option.map_none, Option.bind_none]
        cases walk (push p.visited a) xs <;> rfl
      | some t =>
        simp only [Option.map_some, Option.bind_some]
        exact ih ⟨t, push p.visited a⟩

theorem split : ∀ E p xs ys, run E p (xs ++ ys) = (run E p xs).bind (fun q => run E q ys) := by
  intro E p xs ys
  exact List.foldlM_append

theorem prefixClosed : ∀ E p xs ys, run E p xs = none → run E p (xs ++ ys) = none := by
  intro E p xs ys h
  rw [split, h]
  rfl

theorem visited : ∀ v xs w, walk v xs = some w → ∀ k,
    k ∈ w ↔ k ∈ v ∨ k ∈ xs.map Input.src ∨ k ∈ xs.map Input.dst := by
  intro v xs w hw
  induction xs generalizing v with
  | nil =>
    cases hw
    intro k
    simp
  | cons a xs ih =>
    rw [walk_cons] at hw
    cases hf : fresh v a with
    | false =>
      simp [hf] at hw
    | true =>
      simp only [hf, ↓reduceIte] at hw
      intro k
      rw [ih (push v a) hw k]
      simp only [push, List.mem_cons, List.map_cons]
      tauto

private lemma walk_dst_not_mem {v : List Nat} {xs : List Input} {w : List Nat}
    (hw : walk v xs = some w) : ∀ a ∈ xs, a.dst ∉ v := by
  induction xs generalizing v with
  | nil =>
    intro a ha
    cases ha
  | cons b ys ih =>
    rw [walk_cons] at hw
    cases hf : fresh v b with
    | false =>
      simp [hf] at hw
    | true =>
      simp only [hf, ↓reduceIte] at hw
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha'
      · exact ((exact v a).mp hf).2
      · intro hmem
        exact ih hw a ha' (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hmem))

theorem simple : ∀ v xs, (walk v xs).isSome → (xs.map Input.dst).Nodup := by
  intro v xs hs
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hs
  induction xs generalizing v with
  | nil =>
    simp
  | cons a xs ih =>
    rw [walk_cons] at hw
    cases hf : fresh v a with
    | false =>
      simp [hf] at hw
    | true =>
      simp only [hf, ↓reduceIte] at hw
      rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, ih (push v a) (Option.isSome_iff_exists.mpr ⟨w, hw⟩) hw⟩
      intro hmem
      rcases List.mem_map.mp hmem with ⟨b, hb, hbdst⟩
      have hnot := walk_dst_not_mem hw b hb
      rw [hbdst] at hnot
      exact hnot List.mem_cons_self

theorem criterion : ∀ k xs v, k ∈ v → chain k xs →
    ((walk v xs).isSome = true ↔ (xs.map Input.dst).Nodup ∧ ∀ i ∈ xs.map Input.dst, i ∉ v) := by
  intro k xs v hkv hch
  constructor
  · intro hs
    refine ⟨simple v xs hs, ?_⟩
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hs
    intro i hi
    rcases List.mem_map.mp hi with ⟨a, ha, rfl⟩
    exact walk_dst_not_mem hw a ha
  · rintro ⟨hnodup, hdisj⟩
    induction xs generalizing k v with
    | nil =>
      rfl
    | cons a xs ih =>
      rcases hch with ⟨hsrc, hch'⟩
      rw [List.map_cons, List.nodup_cons] at hnodup
      have ha_not_v : a.dst ∉ v := hdisj a.dst List.mem_cons_self
      have hne : a.src ≠ a.dst := by
        intro heq
        apply ha_not_v
        rw [← heq, hsrc]
        exact hkv
      have hf : fresh v a = true := (exact v a).mpr ⟨hne, ha_not_v⟩
      rw [walk_cons, if_pos hf]
      apply ih a.dst (push v a) List.mem_cons_self hch' hnodup.2
      intro i hi hmem
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · exact hnodup.1 hi
      · rcases List.mem_cons.mp hmem' with rfl | hmem''
        · exact hdisj a.src (List.mem_cons_of_mem _ hi) (hsrc ▸ hkv)
        · exact hdisj i (List.mem_cons_of_mem _ hi) hmem''

theorem weaken : ∀ v w xs z, v ⊆ w → walk w xs = some z → ∃ u, walk v xs = some u ∧ u ⊆ z := by
  intro v w xs z hsub hw
  induction xs generalizing v w with
  | nil =>
    cases hw
    exact ⟨v, rfl, hsub⟩
  | cons a xs ih =>
    rw [walk_cons] at hw ⊢
    cases hfw : fresh w a with
    | false =>
      simp [hfw] at hw
    | true =>
      simp only [hfw, ↓reduceIte] at hw
      have ⟨hne, hnotw⟩ := (exact w a).mp hfw
      have hfv : fresh v a = true := (exact v a).mpr ⟨hne, fun h => hnotw (hsub h)⟩
      simp only [hfv, ↓reduceIte]
      have hsub' : push v a ⊆ push w a := by
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact List.mem_cons_self
        · rcases List.mem_cons.mp hx' with rfl | hx''
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hsub hx''))
      exact ih (push v a) (push w a) hsub' hw

theorem replay : ∀ E p q xs t, CanReplay p q → run E q xs = some t →
    ∃ u, run E p xs = some u ∧ CanReplay u t := by
  intro E p q xs t hcr hrun
  rw [joint E q xs] at hrun
  obtain ⟨z, hwq, hmap⟩ := Option.bind_eq_some_iff.mp hrun
  obtain ⟨ts, hfq, ht⟩ := Option.map_eq_some_iff.mp hmap
  obtain ⟨v, hwp, hvz⟩ := weaken p.visited q.visited xs z hcr.2 hwq
  obtain ⟨ps, hfp, hsim⟩ :=
    FrontierLab.Dominance.Proof.transport E p.session q.session (xs.map Input.trial) ts hcr.1 hfq
  refine ⟨⟨ps, v⟩, ?_, ?_⟩
  · rw [joint E p xs, hwp, Option.bind_some, hfp, Option.map_some]
  · rw [← ht]
    exact ⟨hsim, hvz⟩

theorem noRepeat : ∀ E p xs t, run E p xs = some t → ∀ a ∈ xs, a.dst ∉ p.visited := by
  intro E p xs t hrun
  rw [joint E p xs] at hrun
  obtain ⟨w, hw, _⟩ := Option.bind_eq_some_iff.mp hrun
  exact walk_dst_not_mem hw

private lemma follow_path_acc (E : Environment) (start : Session) (xs : List Attempt)
    (s t : Session) (hp : Recovery.Path E start s) (hf : Dominance.follow E s xs = some t) :
    Recovery.Path E start t := by
  induction xs generalizing s with
  | nil =>
    cases hf
    exact hp
  | cons x xs ih =>
    unfold Dominance.follow at hf
    rw [List.foldlM_cons] at hf
    obtain ⟨s1, hs1, hrest⟩ := Option.bind_eq_some_iff.mp hf
    exact ih s1 (Recovery.Path.step hp hs1) hrest

theorem projection : ∀ E p xs t, run E p xs = some t → Recovery.Path E p.session t.session := by
  intro E p xs t hrun
  rw [joint E p xs] at hrun
  obtain ⟨_, _, hmap⟩ := Option.bind_eq_some_iff.mp hrun
  obtain ⟨ts, hfol, ht⟩ := Option.map_eq_some_iff.mp hmap
  rw [← ht]
  exact follow_path_acc E p.session (xs.map Input.trial) p.session ts Recovery.Path.root hfol

theorem depth : ∀ E p xs t, run E p xs = some t →
    xs.length + (active t.session.ledger).card ≤ (active p.session.ledger).card := by
  intro E p xs t hrun
  rw [joint E p xs] at hrun
  obtain ⟨_, _, hmap⟩ := Option.bind_eq_some_iff.mp hrun
  obtain ⟨ts, hfol, ht⟩ := Option.map_eq_some_iff.mp hmap
  rw [← ht]
  have hb := FrontierLab.Dominance.Proof.bounded E p.session (xs.map Input.trial) ts hfol
  simpa using hb

theorem fork : ∀ E p a b t, step E p a = some t → b.dst = a.dst →
    step E t b = none := by
  intro E p a b t hst hdst
  cases hf : fresh p.visited a with
  | false =>
    rw [step_of_fresh_false hf] at hst
    cases hst
  | true =>
    rw [step_of_fresh_true hf] at hst
    obtain ⟨s', _, ht⟩ := Option.map_eq_some_iff.mp hst
    have hmem : b.dst ∈ t.visited := by
      rw [← ht, hdst]
      exact List.mem_cons_self
    have hfb : fresh t.visited b = false := by
      cases hb : fresh t.visited b with
      | false => rfl
      | true => exact absurd hmem ((exact t.visited b).mp hb).2
    exact step_of_fresh_false hfb

private lemma applyOne_diamond_a :
    ∃ u, Dominance.applyOne Diamond.world Diamond.root Diamond.a = some u := by
  obtain ⟨_, _, hleft, _⟩ := FrontierLab.Diamond.Proof.reachable
  unfold Diamond.left Dominance.follow at hleft
  rw [List.foldlM_cons] at hleft
  obtain ⟨u, hu, _⟩ := Option.bind_eq_some_iff.mp hleft
  exact ⟨u, hu⟩

theorem sibling : (step Diamond.world ⟨Diamond.root,[0]⟩ (fromA 1)).isSome ∧
    step Diamond.world ⟨Diamond.root,[1,0]⟩ (fromA 1) = none := by
  constructor
  · obtain ⟨u, hu⟩ := applyOne_diamond_a
    have hf : fresh [0] (fromA 1) = true := by decide
    rw [step_of_fresh_true hf]
    change ((Dominance.applyOne Diamond.world Diamond.root Diamond.a).map _).isSome = true
    rw [hu]
    rfl
  · have hf : fresh [1, 0] (fromA 1) = false := by decide
    exact step_of_fresh_false hf

theorem collision : (Dominance.applyOne Diamond.world Diamond.root Diamond.a).isSome ∧
    step Diamond.world ⟨Diamond.root,[0]⟩ (fromA 0) = none := by
  constructor
  · obtain ⟨u, hu⟩ := applyOne_diamond_a
    rw [hu]
    rfl
  · have hf : fresh [0] (fromA 0) = false := by decide
    exact step_of_fresh_false hf

theorem targets : Goals :=
  ⟨Fidelity.Path.Proof.exact,
   Fidelity.Path.Proof.joint,
   Fidelity.Path.Proof.split,
   Fidelity.Path.Proof.prefixClosed,
   Fidelity.Path.Proof.visited,
   Fidelity.Path.Proof.simple,
   Fidelity.Path.Proof.criterion,
   Fidelity.Path.Proof.weaken,
   Fidelity.Path.Proof.replay,
   Fidelity.Path.Proof.noRepeat,
   Fidelity.Path.Proof.projection,
   Fidelity.Path.Proof.depth,
   Fidelity.Path.Proof.fork,
   Fidelity.Path.Proof.sibling,
   Fidelity.Path.Proof.collision⟩

end Fidelity.Path.Proof
