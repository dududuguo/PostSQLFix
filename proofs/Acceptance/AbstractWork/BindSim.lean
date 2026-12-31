import AbstractWork.BindRun
set_option autoImplicit false

/- Lockstep simulation of the P0 text machine by AC.replay over the SQL services. -/
namespace AbstractWork.Bind
open AbstractWork.Replay P0 P0.Spec

section Monitor
variable {Q A F : Type} [DecidableEq F] (j : AC.Job Q A) (e : AC.Services Q A F) (xs : List A)

theorem mon_false (hf : e.failed = false) : AC.monitor j e xs = none := by
  simp [AC.monitor, hf]

theorem mon_none (hf : e.failed = true) (h : e.analyze j.root = none) : AC.monitor j e xs = none := by
  simp [AC.monitor, hf, h]

theorem mon_nil (hf : e.failed = true) (h : e.analyze j.root = some []) :
    AC.monitor j e xs = none := by
  simp [AC.monitor, hf, h]

theorem mon_run (hf : e.failed = true) (ys : List F) (h : e.analyze j.root = some ys)
    (hne : ys ≠ []) : AC.monitor j e xs = AC.replay j e ⟨j.root,[],0,0,0⟩ ys.eraseDups xs := by
  cases ys with
  | nil => exact absurd rfl hne
  | cons y ys => simp [AC.monitor, hf, h]
end Monitor

variable (d : AC.SQL.Driver)

/-- Text published from a P0 state. -/
def out (s : State) : String := Text.textFor d (deliver (Text.context d) s s.ticket)

theorem out_none (s : State) (h : s.ticket = none) : out d s = d.original := by
  unfold out
  rw [h]
  exact P0.Work.textFor_root d

theorem step_retry {c : Context} {s : State} {a : Offer} (he : enabled c s = true)
    (ha : attempt c s a = none) :
    step c s a = ⟨⟨s.point.tip, s.point.history, s.point.commits, s.point.retries + 1,
      s.point.spent + 1⟩, s.ticket⟩ := by
  unfold step
  rw [if_pos he, ha]
  rfl

theorem attempt_none_of {c : Context} {s : State} {a : Offer} (h : ¬P0.Work.Pre c s a) :
    attempt c s a = none := by
  cases hh : attempt c s a with
  | none => rfl
  | some u => exact absurd ((P0.Work.attempt_iff _ _ _ _).1 hh).1 h

theorem eraseDups_ne {α : Type} [BEq α] [LawfulBEq α] {l : List α} (h : l ≠ []) :
    l.eraseDups ≠ [] := by
  cases l with
  | nil => exact absurd rfl h
  | cons a l =>
    intro e
    have : a ∈ (a :: l).eraseDups := (P0.Work.mem_eraseDups _ a).2 List.mem_cons_self
    rw [e] at this
    cases this

theorem pre_iff (p : AC.Point Query Fault) (old : List Fault) (a : Offer)
    (hold : old = Eval.active d.db p.here) (hsupp : Supported d.db p.here)
    (he : enabled (Text.context d) ⟨AC.SQL.cursor p, none⟩ = true)
    (hc : (AC.SQL.services d).current p a = true) (ht : Supported d.db a.target) :
    P0.Work.Pre (Text.context d) ⟨AC.SQL.cursor p, none⟩ a ↔
      bad (AC.SQL.services d) p old (Eval.active d.db a.target) a = false := by
  have hsrc : a.source = request (Text.context d) (AC.SQL.cursor p) := by
    have : (a.source == request (Text.context d) (AC.SQL.cursor p)) = true := hc
    exact beq_iff_eq.1 this
  have e1 : (AC.SQL.services d).edit p.here a = Eval.frameOK d.db p.here a.target := rfl
  have e2 : (AC.SQL.services d).links p.here a = Eval.verify d.db p.here a.target a.proof := rfl
  unfold bad P0.Work.Pre
  rw [e1, e2]
  simp only [Bool.or_eq_false_iff, Bool.not_eq_false', decide_eq_false_iff_not, Nat.not_le,
    List.any_eq_false, List.contains_iff_mem]
  rw [P0.Work.frame_iff d.db p.here a.target hsupp, P0.Work.verify_iff]
  change (enabled (Text.context d) ⟨AC.SQL.cursor p, none⟩ = true ∧
      a.source = request (Text.context d) (AC.SQL.cursor p) ∧ Supported d.db a.target ∧
      FrameOK d.db p.here a.target ∧ Faithful d.db p.here a.target a.proof ∧
      (Eval.active d.db a.target).length < (Eval.active d.db p.here).length ∧
      ∀ f ∈ p.retired, ¬Present d.db a.target f) ↔ _
  rw [← hold]
  constructor
  · rintro ⟨_, _, _, h4, h5, h6, h7⟩
    refine ⟨⟨⟨h6, ?_⟩, h4⟩, h5⟩
    intro f hf hr
    exact h7 f hr ((P0.Work.mem_active _ _ _).1 hf)
  · rintro ⟨⟨⟨h6, h7⟩, h4⟩, h5⟩
    refine ⟨he, hsrc, ht, h4, h5, h6, ?_⟩
    intro f hr hp
    exact h7 f ((P0.Work.mem_active _ _ _).2 hp) hr

theorem sim (hobs : Observed (Text.context d) (start (Text.context d)).point .sql)
    (hroot : Eval.active d.db (Text.root d) ≠ []) :
    ∀ (rest : List Offer) (p : AC.Point Query Fault) (old : List Fault),
      old = Eval.active d.db p.here → old ≠ [] → Supported d.db p.here →
      out d (scan (Text.context d) ⟨AC.SQL.cursor p, none⟩ rest) =
        (AC.replay (AC.SQL.job d) (AC.SQL.services d) p old rest).getD d.original
  | [], p, old, _, _, _ => out_none d _ rfl
  | a :: rest, p, old, hold, hdirty, hsupp => by
    have ih := sim hobs hroot rest
    rw [P0.Work.scan_cons]
    by_cases hs : d.k ≤ p.retries ∨ d.limit ≤ p.spent
    · rw [stop (AC.SQL.job d) (AC.SQL.services d) p old a rest hs]
      have hen : enabled (Text.context d) ⟨AC.SQL.cursor p, none⟩ = false := by
        rw [Bool.eq_false_iff]
        intro h
        obtain ⟨_, _, h3, h4, _⟩ := (P0.Work.enabled_iff _ _).1 h
        change p.retries < d.k at h3
        change p.spent < d.limit at h4
        omega
      rw [P0.Work.step_idle hen, P0.Work.scan_idle hen]
      exact out_none d _ rfl
    · have hk : p.retries < d.k := by omega
      have hl : p.spent < d.limit := by omega
      have hen : enabled (Text.context d) ⟨AC.SQL.cursor p, none⟩ = true :=
        (P0.Work.enabled_iff _ _).2 ⟨hobs, rfl, hk, hl, hsupp,
          by change Eval.active d.db p.here ≠ []; rw [← hold]; exact hdirty⟩
      have retry : ∀ (h : attempt (Text.context d) ⟨AC.SQL.cursor p, none⟩ a = none),
          out d (scan (Text.context d) (step (Text.context d) ⟨AC.SQL.cursor p, none⟩ a) rest) =
            (AC.replay (AC.SQL.job d) (AC.SQL.services d) (bump p) old rest).getD d.original := by
        intro h
        rw [step_retry hen h]
        exact ih (bump p) old hold hdirty hsupp
      cases hcur : (AC.SQL.services d).current p a with
      | false =>
        rw [not_current (AC.SQL.job d) (AC.SQL.services d) p old a rest hk hl hcur]
        apply retry
        apply attempt_none_of
        intro hp
        have : (AC.SQL.services d).current p a = true := beq_iff_eq.2 hp.2.1
        rw [hcur] at this
        cases this
      | true =>
        cases han : (AC.SQL.services d).analyze a.target with
        | none =>
          rw [no_report (AC.SQL.job d) (AC.SQL.services d) p old a rest hk hl hcur han]
          apply retry
          apply attempt_none_of
          intro hp
          have := analyze_of d hp.2.2.1
          change (AC.SQL.services d).analyze a.target = _ at this
          rw [han] at this
          cases this
        | some reports =>
          obtain ⟨ht, rfl⟩ := analyze_some d han
          have hpre := pre_iff d p old a hold hsupp hen hcur ht
          cases hb : bad (AC.SQL.services d) p old (faults d.db a.target).eraseDups a with
          | true =>
            rw [rejected (AC.SQL.job d) (AC.SQL.services d) p old a rest hk hl hcur _ han hb]
            apply retry
            apply attempt_none_of
            intro hp
            have := hpre.1 hp
            rw [← active_eq] at hb
            rw [hb] at this
            cases this
          | false =>
            have hp : P0.Work.Pre (Text.context d) ⟨AC.SQL.cursor p, none⟩ a := hpre.2 hb
            by_cases hne : faults d.db a.target = []
            · have hact : Eval.active d.db a.target = [] := by rw [active_eq, hne]; rfl
              have han' : (AC.SQL.services d).analyze ((AC.SQL.job d).target a) = some [] := by
                rw [← hne]; exact han
              have hb' : bad (AC.SQL.services d) p old [] a = false := by
                rw [← hact, active_eq]; exact hb
              rw [finishes (AC.SQL.job d) (AC.SQL.services d) p old a rest hk hl hcur han' hb']
              have hcand : AC.SQL.cursor (advance p a.target old []) =
                  candidate (Text.context d) (AC.SQL.cursor p) a.target := by
                rw [hold, ← hact]
                rfl
              have hne_root : a.target ≠ Text.root d := by
                intro e
                rw [e] at hact
                exact hroot hact
              have htext : Text.textFor d a.target = d.printSQL a.target := if_neg hne_root
              cases hfe : fetch (Text.context d) (candidate (Text.context d) (AC.SQL.cursor p) a.target)
                with
              | none =>
                have hx : (AC.SQL.services d).executed (advance p a.target old [])
                    (d.printSQL a.target) = false := by
                  show ((d.printSQL a.target == Text.textFor d a.target) &&
                    match fetch (Text.context d) (AC.SQL.cursor (advance p a.target old [])) with
                    | some r => success r.result
                    | none => false) = false
                  rw [hcand, hfe]
                  simp
                have hif : ((AC.SQL.job d).text ((AC.SQL.job d).target a) != (AC.SQL.job d).original &&
                    (AC.SQL.services d).executed (advance p ((AC.SQL.job d).target a) old [])
                      ((AC.SQL.job d).text ((AC.SQL.job d).target a))) = false := by
                  show (d.printSQL a.target != d.original &&
                    (AC.SQL.services d).executed (advance p a.target old [])
                      (d.printSQL a.target)) = false
                  rw [hx, Bool.and_false]
                rw [hif, if_neg Bool.false_ne_true]
                apply retry
                cases hu : attempt (Text.context d) ⟨AC.SQL.cursor p, none⟩ a with
                | none => rfl
                | some u =>
                  obtain ⟨_, hi, hr⟩ := (P0.Work.attempt_iff _ _ _ _).1 hu
                  rcases hr with ⟨_, r, _, hf, _⟩ | ⟨hn, _⟩
                  · rw [hi] at hf
                    rw [hfe] at hf
                    cases hf
                  · exact absurd hact hn
              | some r =>
                by_cases hsucc : success r.result = true
                · obtain ⟨ho, hrq⟩ := (P0.Work.fetch_iff _ _ _).1 hfe
                  obtain ⟨h1, h2, _⟩ := P0.Work.observe_some ho
                  have hpr : d.parse (d.printSQL a.target) = some a.target := by
                    have := h2
                    change d.parse (Text.textFor d a.target) = some a.target at this
                    rw [htext] at this
                    exact this
                  have hpo : d.parse d.original = some (Text.root d) := h1
                  have hdiff : d.printSQL a.target ≠ d.original := by
                    intro e
                    rw [e, hpo] at hpr
                    exact hne_root (Option.some.inj hpr).symm
                  have hx : (AC.SQL.services d).executed (advance p a.target old [])
                      (d.printSQL a.target) = true := by
                    show ((d.printSQL a.target == Text.textFor d a.target) &&
                      match fetch (Text.context d) (AC.SQL.cursor (advance p a.target old [])) with
                      | some r => success r.result
                      | none => false) = true
                    rw [hcand, hfe, htext]
                    simp [hsucc]
                  have hif : ((AC.SQL.job d).text ((AC.SQL.job d).target a) !=
                      (AC.SQL.job d).original &&
                      (AC.SQL.services d).executed (advance p ((AC.SQL.job d).target a) old [])
                        ((AC.SQL.job d).text ((AC.SQL.job d).target a))) = true := by
                    show (d.printSQL a.target != d.original &&
                      (AC.SQL.services d).executed (advance p a.target old [])
                        (d.printSQL a.target)) = true
                    rw [hx, Bool.and_true, bne_iff_ne]
                    exact hdiff
                  rw [if_pos hif]
                  let u : State := ⟨candidate (Text.context d) (AC.SQL.cursor p) a.target, some r⟩
                  have hu : attempt (Text.context d) ⟨AC.SQL.cursor p, none⟩ a = some u :=
                    (P0.Work.attempt_iff _ _ _ _).2 ⟨hp, rfl, Or.inl ⟨hact, r, rfl, hfe, hsucc⟩⟩
                  have hst : step (Text.context d) ⟨AC.SQL.cursor p, none⟩ a = u := by
                    unfold step
                    rw [if_pos hen, hu]
                    rfl
                  rw [hst, P0.Work.scan_idle (P0.Work.ticket_stops (c := Text.context d)
                    (s := u) (r := r) rfl)]
                  show Text.textFor d (deliver (Text.context d) u (some r)) = d.printSQL a.target
                  have hdel : deliver (Text.context d) u (some r) = a.target := by
                    unfold deliver
                    dsimp only
                    rw [if_pos]
                    · rfl
                    · simp only [Bool.and_eq_true, beq_iff_eq]
                      refine ⟨⟨⟨⟨rfl, hrq⟩, hsucc⟩, (P0.Work.supported_iff _ _).2 ht⟩, ?_⟩
                      show (Eval.active d.db a.target).isEmpty = true
                      rw [hact]
                      rfl
                  rw [hdel, htext]
                · have hx : (AC.SQL.services d).executed (advance p a.target old [])
                      (d.printSQL a.target) = false := by
                    show ((d.printSQL a.target == Text.textFor d a.target) &&
                      match fetch (Text.context d) (AC.SQL.cursor (advance p a.target old [])) with
                      | some r => success r.result
                      | none => false) = false
                    rw [hcand, hfe]
                    simp [hsucc]
                  have hif : ((AC.SQL.job d).text ((AC.SQL.job d).target a) !=
                      (AC.SQL.job d).original &&
                      (AC.SQL.services d).executed (advance p ((AC.SQL.job d).target a) old [])
                        ((AC.SQL.job d).text ((AC.SQL.job d).target a))) = false := by
                    show (d.printSQL a.target != d.original &&
                      (AC.SQL.services d).executed (advance p a.target old [])
                        (d.printSQL a.target)) = false
                    rw [hx, Bool.and_false]
                  rw [hif, if_neg Bool.false_ne_true]
                  apply retry
                  cases hu : attempt (Text.context d) ⟨AC.SQL.cursor p, none⟩ a with
                  | none => rfl
                  | some u =>
                    obtain ⟨_, hi, hr⟩ := (P0.Work.attempt_iff _ _ _ _).1 hu
                    rcases hr with ⟨_, r', _, hf, hs'⟩ | ⟨hn, _⟩
                    · rw [hi, hfe, Option.some.injEq] at hf
                      rw [hf] at hsucc
                      exact absurd hs' hsucc
                    · exact absurd hact hn
            · have hact : Eval.active d.db a.target ≠ [] := by
                rw [active_eq]; exact eraseDups_ne hne
              rw [continues (AC.SQL.job d) (AC.SQL.services d) p old a rest hk hl hcur _ han hb hne]
              have hu : attempt (Text.context d) ⟨AC.SQL.cursor p, none⟩ a =
                  some ⟨candidate (Text.context d) (AC.SQL.cursor p) a.target, none⟩ :=
                (P0.Work.attempt_iff _ _ _ _).2 ⟨hp, rfl, Or.inr ⟨hact, rfl⟩⟩
              have hst : step (Text.context d) ⟨AC.SQL.cursor p, none⟩ a =
                  ⟨AC.SQL.cursor (advance p a.target old (faults d.db a.target).eraseDups), none⟩ := by
                unfold step
                rw [if_pos hen, hu]
                rw [hold]
                rfl
              rw [hst]
              exact ih _ _ rfl (by rw [← active_eq]; exact hact) ht

theorem output_eq (xs : List Offer) :
    Text.output d xs = (AC.SQL.decideSQL d xs).getD d.original := by
  unfold AC.SQL.decideSQL
  have hout : Text.output d xs = out d (P0.run (Text.context d) xs) := rfl
  rw [hout]
  have hobs_iff : Observed (Text.context d) (start (Text.context d)).point .sql ↔
      (AC.SQL.services d).failed = true := by
    rw [P0.Work.observed_iff]
    show _ ↔ ((fetch (Text.context d) (start (Text.context d)).point).map Receipt.result ==
      some Result.sql) = true
    rw [beq_iff_eq, Option.map_eq_some_iff]
  have idle : enabled (Text.context d) (start (Text.context d)) = false →
      out d (P0.run (Text.context d) xs) = d.original := by
    intro h
    unfold P0.run
    rw [P0.Work.scan_idle h]
    exact out_none d _ rfl
  cases hf : (AC.SQL.services d).failed with
  | false =>
    rw [mon_false _ _ _ hf, idle]
    · rfl
    rw [Bool.eq_false_iff]
    intro h
    have := hobs_iff.1 ((P0.Work.enabled_iff _ _).1 h).1
    rw [hf] at this
    cases this
  | true =>
    have hobs := hobs_iff.2 hf
    cases han : (AC.SQL.services d).analyze (AC.SQL.job d).root with
    | none =>
      rw [mon_none _ _ _ hf han, idle]
      · rfl
      rw [Bool.eq_false_iff]
      intro h
      have := analyze_of d ((P0.Work.enabled_iff _ _).1 h).2.2.2.2.1
      change (AC.SQL.services d).analyze (AC.SQL.job d).root = _ at this
      rw [han] at this
      cases this
    | some ys =>
      obtain ⟨hs, rfl⟩ := analyze_some d han
      by_cases hy : faults d.db (Text.root d) = []
      · rw [mon_nil _ _ _ hf (by rw [← hy]; exact han), idle]
        · rfl
        apply P0.Work.not_enabled
        show Eval.active d.db (Text.root d) = []
        rw [active_eq, hy]
        rfl
      · rw [mon_run _ _ _ hf _ han hy]
        have hroot : Eval.active d.db (Text.root d) ≠ [] := by
          rw [active_eq]; exact eraseDups_ne hy
        exact sim d hobs hroot xs ⟨Text.root d, [], 0, 0, 0⟩ _ rfl
          (by rw [← active_eq]; exact hroot) hs

end AbstractWork.Bind
