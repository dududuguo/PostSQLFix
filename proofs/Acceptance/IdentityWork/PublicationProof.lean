import IdentityWork.ContinuityProof
set_option autoImplicit false
namespace P0.Work
open Spec Eval

theorem ticket_stops {c : Context} {s : State} {r : Receipt} (h : s.ticket = some r) :
    enabled c s = false := by
  rw [Bool.eq_false_iff, Ne, enabled_iff]
  intro h'; rw [h'.2.1] at h; cases h

theorem deliver_spec {c : Context} {s : State} {cache : Option Receipt}
    (h : deliver c s cache ≠ c.origin) : ∃ r, cache = some r ∧ s.ticket = some r ∧
      r.request = request c s.point ∧ deliver c s cache = s.point.tip := by
  unfold deliver at h ⊢
  cases cache with
  | none => exact absurd rfl h
  | some r =>
    simp only at h ⊢
    split at h
    · rename_i hc
      rw [if_pos hc]
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      exact ⟨r,rfl,hc.1.1.1.1,hc.1.1.1.2,rfl⟩
    · exact absurd rfl h

theorem deliver_none {c : Context} {s : State} {cache : Option Receipt}
    (h : ¬∃ r, cache = some r ∧ s.ticket = some r ∧ r.request = request c s.point) :
    deliver c s cache = c.origin := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨r,h1,h2,h3,_⟩ := deliver_spec hn
  exact h ⟨r,h1,h2,h3⟩

theorem deliver_ticket {c : Context} {xs : List Offer} {r : Receipt}
    (h : (run c xs).ticket = some r) :
    deliver c (run c xs) (some r) = tip c xs := by
  obtain ⟨h1,h2,h3,h4⟩ := (good c xs).ticket r h
  have h5 := (supported_iff _ _).2 ((good c xs).supported h1)
  simp [deliver, h, ((fetch_iff _ _ _).1 h3).2, h4, h5, h2, tip]

theorem publish_ticket {c : Context} {xs : List Offer} {r : Receipt}
    (h : (run c xs).ticket = some r) : publish c xs = tip c xs := by
  show deliver c (run c xs) (run c xs).ticket = _
  rw [h]; exact deliver_ticket h

theorem moved_tip {c : Context} {xs : List Offer} (h : 0 < (run c xs).point.commits) :
    tip c xs ≠ c.origin := by
  intro e
  have := (later_run c [] xs).2.2
  simp only [List.nil_append] at this
  rcases this with ⟨h1,_⟩ | ⟨_,h2⟩
  · rw [h1] at h; exact absurd h (Nat.lt_irrefl 0)
  · have e : (run c xs).point.tip = (run c []).point.tip := e
    rw [e] at h2; exact absurd h2 (Nat.lt_irrefl _)

theorem publish_iff (c : Context) (xs : List Offer) : publish c xs ≠ c.origin ↔
    ∃ r, (run c xs).ticket = some r := by
  constructor
  · intro h
    obtain ⟨r,h1,_⟩ := deliver_spec h
    exact ⟨r,h1⟩
  · rintro ⟨r,h⟩
    rw [publish_ticket h]
    exact moved_tip ((good c xs).ticket r h).1

theorem ticket_clean (c : Context) (xs : List Offer) : (∃ r, (run c xs).ticket = some r) ↔
    0 < (run c xs).point.commits ∧ Clean c.db (tip c xs) := by
  constructor
  · rintro ⟨r,h⟩
    obtain ⟨h1,h2,_⟩ := (good c xs).ticket r h
    exact ⟨h1,(clean_iff ((good c xs).supported h1)).1 h2⟩
  · rintro ⟨h1,h2⟩
    exact (good c xs).sealed h1 ((clean_iff ((good c xs).supported h1)).2 h2)

theorem issued (c : Context) (xs : List Offer) :
    ∀ r, (run c xs).ticket = some r → Issued c xs r := by
  refine run_induct c (fun xs s => s = run c xs → ∀ r, s.ticket = some r → Issued c xs r)
    ?_ ?_ xs rfl
  · intro _ r h; simp [start] at h
  · intro xs a ih he r hr
    have ih := ih rfl
    have hrun := run_snoc c xs a
    generalize hu : step c (run c xs) a = u at he hr hrun
    have ho := step_outcome c (run c xs) a
    rw [hu] at ho
    cases ho with
    | idle =>
      obtain ⟨front,b,rest,h1,h2⟩ := ih r hr
      refine ⟨front,b,rest ++ [a],by rw [h1]; simp,?_⟩
      rw [hrun]; exact h2
    | reject h _ =>
      have hr : (run c xs).ticket = some r := hr
      rw [ticket_stops hr] at h; cases h
    | commit _ hp hi =>
      obtain ⟨hi1,hi2⟩ := hi
      rcases hi2 with ⟨_,r',hr',hf,hs⟩ | ⟨_,hn⟩
      · rw [hr'] at hr; cases hr
        obtain ⟨hf1,hf2⟩ := (fetch_iff _ _ _).1 hf
        obtain ⟨_,hsrc,_,hfr,hv,hl,_⟩ := hp
        refine ⟨xs,a,[],rfl,?_⟩
        rw [hrun]
        refine ⟨hsrc,by rw [hi1]; rfl,by rw [hi1]; rfl,by rw [hi1]; rfl,?_,by rw [hi1]; exact hv,
          by rw [hi1]; exact hfr,by rw [hi1]; exact (fewer_iff _ _ _).2 hl,hf2,by rw [hf2]; exact hf1,
          (success_iff _).1 hs⟩
        rw [hi1]; exact history_candidate c _ _
      · rw [hn] at hr; cases hr

theorem publication : PublicationTargets where
  entry := by
    intro c xs h
    have he : enabled c (start c) = false := by
      rw [Bool.eq_false_iff, Ne, enabled_iff]; exact fun h' => h h'.1
    exact scan_idle he xs
  original := by
    intro c xs h
    have he : enabled c (start c) = false := by
      rw [Bool.eq_false_iff, Ne, enabled_iff]
      intro h'
      obtain ⟨r,h1,h2⟩ := (observed_iff _ _ _).1 h'.1
      obtain ⟨r',h3,h4⟩ := (executed_iff _ _).1 h
      rw [h1] at h3; cases h3
      rw [h2] at h4; cases h4
    apply deliver_none
    rintro ⟨r,_,h2,_⟩
    rw [show run c xs = start c from scan_idle he xs] at h2; cases h2
  provenance := issued
  full := by
    intro c xs cache h
    obtain ⟨r,h1,h2,h3,h4⟩ := deliver_spec h
    obtain ⟨h5,h6,_⟩ := (good c xs).ticket r h2
    have h7 := (good c xs).supported h5
    have h8 : r.request.point.tip = (run c xs).point.tip := by rw [h3]; rfl
    refine ⟨r,h1,issued c xs r h2,(good c xs).sql h5,h4.trans h8.symm,?_⟩
    rw [h8]
    exact ⟨(clean_iff h7).1 h6,h7,(active_nil _ _).1 h6⟩
  exact := fun c xs => (publish_iff c xs).trans (ticket_clean c xs)
  converse := by
    intro c xs a h hc
    obtain ⟨u,hu⟩ := (gate_iff _ _ _).2 h
    have he : run c (xs ++ [a]) = u := by
      rw [run_snoc]; simp [step, (attempt_pre hu).1.1, hu]
    have hp := (attempt_pre hu).2
    have ht : tip c (xs ++ [a]) = a.target := by rw [tip, he, hp]; rfl
    have hr := (ticket_clean c (xs ++ [a])).2
      ⟨by rw [he, hp]; exact Nat.succ_pos _,by rw [ht]; exact hc⟩
    refine ⟨?_,(publish_iff _ _).2 hr⟩
    obtain ⟨r,hr⟩ := hr
    rw [publish_ticket hr, ht]
  noPartial := by
    intro c xs f cache h
    apply deliver_none
    rintro ⟨r,_,h2,_⟩
    exact (active_nil _ _).1 ((good c xs).ticket r h2).2.1 f h
  noReceipt := by
    intro c xs cache h
    apply deliver_none
    rintro ⟨r,_,h2,_⟩
    rw [h] at h2; cases h2
  noSwap := by
    intro c xs r h
    apply deliver_none
    rintro ⟨r',h1,_,h3⟩
    cases h1
    exact h (by rw [h3]; rfl)
  noReplay := by
    intro c xs r h
    apply deliver_none
    rintro ⟨r',h1,_,h3⟩
    cases h1
    exact h h3
  authentic := by
    intro c xs r h
    apply deliver_none
    rintro ⟨r',h1,h2,h3⟩
    cases h1
    have := ((fetch_iff _ _ _).1 ((good c xs).ticket r h2).2.2.1).1
    exact h (by rw [h3]; exact this)
  resultBound := by
    intro c xs r z h hz
    apply deliver_none
    rintro ⟨r',h1,h2,_⟩
    cases h1
    rw [h] at h2
    exact hz (congrArg Receipt.result (Option.some.inj h2)).symm
  atomic := by
    intro c xs a hc hx
    have hn : attempt c (run c xs) a = none := by
      rw [attempt_none, gate_iff]
      intro h; exact hx (h.2.2.2.2.2.2.2.2.2.2.2 hc)
    obtain ⟨h1,h2,_,h4⟩ := step_none hn
    rw [tip, run_snoc]; exact ⟨h1,h2,h4⟩
  unique := by
    rintro c xs r z ⟨_,_,_,_,_,_,_,_,_,_,_,_,h1,h2,_⟩ ⟨_,_,_,_,_,_,_,_,_,_,_,_,k1,k2,_⟩
    rw [h1] at h2; rw [k1] at k2
    exact Option.some.inj (h2.symm.trans k2)
  final := by
    intro c xs ys h
    obtain ⟨r,hr⟩ := (publish_iff _ _).1 h
    rw [run_append]; exact scan_idle (ticket_stops hr) ys
  fallback := by
    intro c xs
    by_cases h : publish c xs = c.origin
    · exact Or.inl h
    · obtain ⟨r,hr⟩ := (publish_iff _ _).1 h
      have ht := (good c xs).ticket r hr
      refine Or.inr ⟨publish_ticket hr,(executed_iff _ _).2 ⟨r,ht.2.2⟩,?_⟩
      rw [publish_ticket hr]; exact ((ticket_clean c xs).1 ⟨r,hr⟩).2
end P0.Work
