import IdentityWork.Trace
set_option autoImplicit false
namespace P0.Work
open Spec Eval

theorem interval (c : Context) (xs ys zs : List Offer) (f : Fault)
    (h1 : Present c.db (tip c xs) f) (h2 : Present c.db (tip c (xs ++ ys ++ zs)) f) :
    Present c.db (tip c (xs ++ ys)) f := by
  apply Classical.byContradiction
  intro hn
  have h : f ∈ (run c (xs ++ ys)).point.history :=
    (history_iff c _ f).2 ⟨⟨xs,ys,rfl,h1⟩,hn⟩
  exact ((history_iff c _ f).1 ((later_run c (xs ++ ys) zs).1.subset h)).2 h2

theorem not_enabled {c : Context} {s : State} (h : active c.db s.point.tip = []) :
    enabled c s = false := by
  rw [Bool.eq_false_iff, Ne, enabled_iff]
  intro h'; exact h'.2.2.2.2.2 h

theorem spent_step (c : Context) (s : State) (a : Offer) :
    (step c s a).point.spent = s.point.spent + if enabled c s then 1 else 0 := by
  generalize hu : step c s a = u
  have := step_outcome c s a
  rw [hu] at this
  cases this with
  | idle h => simp [h]
  | reject h => simp [h]
  | commit _ hp hi => rw [hi.1, if_pos hp.1]; rfl

theorem clean_stops {c : Context} {s : State} (h : Clean c.db s.point.tip) :
    enabled c s = false := by
  rw [Bool.eq_false_iff, Ne, enabled_iff]
  intro h'; exact h'.2.2.2.2.2 ((clean_iff h'.2.2.2.2.1).2 h)

theorem rejected_scan (c : Context) (s : State) (ys : List Offer)
    (h : ∀ a ∈ ys, ∀ s, attempt c s a = none) :
    (scan c s ys).point.tip = s.point.tip ∧ (scan c s ys).point.history = s.point.history := by
  induction ys generalizing s with
  | nil => exact ⟨rfl,rfl⟩
  | cons a ys ih =>
    rw [scan_cons]
    obtain ⟨h1,h2⟩ := ih (step c s a) fun b hb => h b (by simp [hb])
    obtain ⟨k1,k2,_⟩ := step_none (h a (by simp) s)
    exact ⟨h1.trans k1,h2.trans k2⟩

theorem continuity : ContinuityTargets where
  history := history_iff
  distinct := history_nodup
  monotone := fun c xs ys => (later_run c xs ys).1
  interval := interval
  anyScope := by
    rintro c xs ys zs x z ⟨f,h1,h2⟩
    obtain ⟨y,hy⟩ := interval c xs ys zs f ⟨x,h1⟩ ⟨z,h2⟩
    exact ⟨y,⟨f,h1,hy⟩,⟨f,hy,h2⟩⟩
  thirdName := by
    rintro c xs ys zs a x y f hx hn ⟨g,h1,h2⟩
    cases at_unique hx h1
    have h : f ∈ (run c (xs ++ ys)).point.history :=
      (history_iff c _ f).2 ⟨⟨xs,ys,rfl,⟨x,hx⟩⟩,hn⟩
    have h := (later_run c (xs ++ ys) zs).1.subset h
    rw [attempt_none]
    rintro ⟨u,hu⟩
    exact (attempt_pre hu).1.2.2.2.2.2.2 f h ⟨y,h2⟩
  neverTwice := by
    intro c xs ys h
    rcases (later_run c xs ys).2.2 with ⟨h1,_⟩ | ⟨_,h2⟩
    · exact h1.symm
    · have h : (run c xs).point.tip = (run c (xs ++ ys)).point.tip := h
      rw [h] at h2; exact absurd h2 (Nat.lt_irrefl _)
  supportedTip := fun c xs => (good c xs).supported
  strict := by
    intro c xs ys h
    rw [fewer_iff]
    rcases (later_run c xs ys).2.2 with ⟨h1,_⟩ | ⟨_,h2⟩
    · omega
    · exact h2
  conservation := by
    intro c xs
    have := (later_run c [] xs).2.1
    simpa [run, scan, start, tip] using this
  charge := by
    intro c xs a
    rw [run_snoc]; exact spent_step _ _ _
  retry := by
    intro c xs a he hn
    rw [run_snoc]; simp [step, he, hn]
  account := by
    intro c xs
    have h := good c xs
    exact ⟨h.retries,h.limit,h.length,h.upper,h.lower⟩
  bound := by
    intro c xs
    have h := good c xs
    have h1 := (later_run c [] xs).2.1
    have h2 : (run c xs).point.commits + (active c.db (run c xs).point.tip).length ≤
        (active c.db c.origin).length := by simpa [run, scan, start] using h1
    have h3 := h.upper
    by_cases hr : 0 < (run c xs).point.retries
    · have h4 := List.length_pos_iff.2 (h.busy hr)
      have h5 : c.k * ((run c xs).point.commits + 1) ≤ c.k * (active c.db c.origin).length :=
        Nat.mul_le_mul_left _ (by omega)
      rw [Nat.mul_succ] at h5
      have := h.retries
      omega
    · have h5 : c.k * (run c xs).point.commits ≤ c.k * (active c.db c.origin).length :=
        Nat.mul_le_mul_left _ (by omega)
      omega
  exhausted := by
    intro c xs ys p h
    rw [run_append]
    apply scan_idle
    rw [Bool.eq_false_iff, Ne, enabled_iff]
    rintro ⟨_,_,h1,h2,_⟩
    rcases h with h | h
    · exact absurd h1 (Nat.not_lt.2 h)
    · exact absurd h2 (Nat.not_lt.2 h)
  stopped := by
    intro c xs ys h
    rw [run_append]; exact scan_idle (clean_stops h) ys
  paidRejection := by
    intro c xs ys h
    rw [tip, run_append]; exact rejected_scan c _ ys h
end P0.Work
