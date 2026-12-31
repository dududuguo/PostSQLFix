import AbstractWork.Exact
set_option autoImplicit false

namespace AbstractWork.Run
open AC AbstractAC AbstractWork.Replay

variable {Q A F R L V : Type} [DecidableEq Q] [DecidableEq F] {i : Instance Q A F R L V}

section
variable (hr : RuleLaws i.contract i.checks) (ha : AdapterLaws i)
include hr ha

omit hr ha in
theorem run_some : ∀ (rest : List A) (s : Prefix Q) (p : Point Q F) (xs : List A)
    (old : List F) (sql : String), Paid i s p xs → i.analyze p.here = some old → old ≠ [] →
    replay i.job (services i) p old.eraseDups rest = some sql →
    ∃ s' p' used rest', rest = used ++ rest' ∧ Paid i s' p' (xs ++ used) ∧
      i.analyze p'.here = some [] ∧ i.job.text p'.here = sql ∧ i.observed p' sql = true ∧
      i.job.text p'.here ≠ i.job.original
  | [], _, _, _, _, _, _, _, _, h => by simp [replay] at h
  | a :: rest, s, p, xs, old, sql, hp, hold, hne, h => by
    have dirty : ∃ fs, i.analyze p.here = some fs ∧ fs ≠ [] := ⟨old, hold, hne⟩
    by_cases hb : i.job.k ≤ p.retries ∨ i.job.limit ≤ p.spent
    · rw [stop _ _ _ _ _ _ hb] at h
      cases h
    · have hk : p.retries < i.job.k := by omega
      have hl : p.spent < i.job.limit := by omega
      have hopen : openBudget i p := ⟨hk, hl⟩
      have refuse : replay i.job (services i) p old.eraseDups (a :: rest) =
          replay i.job (services i) (bump p) old.eraseDups rest →
          ∃ s' p' used rest', a :: rest = used ++ rest' ∧ Paid i s' p' (xs ++ used) ∧
            i.analyze p'.here = some [] ∧ i.job.text p'.here = sql ∧ i.observed p' sql = true ∧
            i.job.text p'.here ≠ i.job.original := by
        intro e
        rw [e] at h
        obtain ⟨s', p', used, rest', h1, h2, h3, h4, h5, h6⟩ :=
          run_some rest (miss s) (bump p) (xs ++ [a]) old sql (Paid.refuse a hp hopen dirty) hold hne h
        exact ⟨s', p', a :: used, rest', by simp [h1], by simpa using h2, h3, h4, h5, h6⟩
      cases hc : i.current p a with
      | false => exact refuse (not_current _ _ _ _ _ _ hk hl hc)
      | true =>
        cases hrep : i.analyze (i.job.target a) with
        | none => exact refuse (no_report _ _ _ _ _ _ hk hl hc hrep)
        | some reports =>
          cases hbad : bad (services i) p old.eraseDups reports.eraseDups a with
          | true => exact refuse (rejected _ _ _ _ _ _ hk hl hc reports hrep hbad)
          | false =>
            obtain ⟨hdown, hsafe, hedit, hlink⟩ := (bad_false _ _ _ _ _).1 hbad
            by_cases hz : reports = []
            · subst hz
              by_cases hcond : (i.job.text (i.job.target a) != i.job.original &&
                  (services i).executed (advance p (i.job.target a) old.eraseDups [])
                    (i.job.text (i.job.target a))) = true
              · rw [finishes _ _ _ _ _ _ hk hl hc hrep hbad, if_pos hcond] at h
                cases h
                simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hcond
                obtain ⟨h1, h2⟩ := hcond
                exact ⟨takeStep s (i.job.target a), install p (i.job.target a) old [], [a], rest, rfl,
                  Paid.take a old [] hp hopen hc hold hrep hdown (fun f hf => by cases hf) hedit hlink
                    (fun _ => ⟨h1, h2⟩), hrep, rfl, h2, h1⟩
              · exact refuse (by rw [finishes _ _ _ _ _ _ hk hl hc hrep hbad, if_neg hcond])
            · rw [continues _ _ _ _ _ _ hk hl hc reports hrep hbad hz] at h
              obtain ⟨s', p', used, rest', h1, h2, h3, h4, h5, h6⟩ :=
                run_some rest (takeStep s (i.job.target a)) (install p (i.job.target a) old reports)
                  (xs ++ [a]) reports sql
                  (Paid.take a old reports hp hopen hc hold hrep hdown
                    (fun f hf => hsafe f ((mem_dedup _ _).2 hf)) hedit hlink (fun h => absurd h hz))
                  hrep hz h
              exact ⟨s', p', a :: used, rest', by simp [h1], by simpa using h2, h3, h4, h5, h6⟩

end

theorem monitor_failed (xs : List A) (hf : i.failed = false) :
    monitor i.job (services i) xs = none := by
  simp [monitor, services, hf]

theorem monitor_noroot (xs : List A) (hn : i.analyze i.job.root = none) :
    monitor i.job (services i) xs = none := by
  simp [monitor, services, hn]

theorem monitor_clean (xs : List A) (hn : i.analyze i.job.root = some []) :
    monitor i.job (services i) xs = none := by
  simp [monitor, services, hn]

theorem monitor_run (xs : List A) (l : List F) (hf : i.failed = true)
    (hn : i.analyze i.job.root = some l) (hne : l ≠ []) :
    monitor i.job (services i) xs = replay i.job (services i) ⟨i.job.root,[],0,0,0⟩ l.eraseDups xs := by
  cases l with
  | nil => exact absurd rfl hne
  | cons f l => simp [monitor, services, hf, hn]

section
variable (hr : RuleLaws i.contract i.checks) (ha : AdapterLaws i)
include hr ha

theorem exact (xs : List A) (sql : String) :
    monitor i.job (services i) xs = some sql ↔ Accept i.job (meaning i) xs sql := by
  unfold Accept
  cases hf : i.failed with
  | false =>
    rw [monitor_failed xs hf]
    have : ¬(meaning i).originalSqlError := fun h => by
      have := (ha.entry).2 h
      rw [hf] at this
      cases this
    exact ⟨(fun h => by cases h), fun h => absurd h.1 this⟩
  | true =>
    have orig : (meaning i).originalSqlError := (ha.entry).1 hf
    cases hl : i.analyze i.job.root with
    | none =>
      rw [monitor_noroot xs hl]
      have : ¬(meaning i).supported i.job.root := fun h => by
        obtain ⟨_, hx⟩ := (ha.domain _).2 h
        rw [hl] at hx
        cases hx
      exact ⟨(fun h => by cases h), fun h => absurd h.2.1 this⟩
    | some l =>
      have vr : (meaning i).supported i.job.root := (ha.domain _).1 ⟨l, hl⟩
      by_cases hz : l = []
      · subst hz
        rw [monitor_clean xs hl]
        exact ⟨(fun h => by cases h), fun h => absurd ((clean_iff ha hl).2 rfl) h.2.2.1⟩
      · rw [monitor_run xs l hf hl hz,
          suffix_iff hr ha xs _ _ [] l sql (Paid.start l hf hl hz) hl hz]
        have nc : ¬clean (meaning i) i.job.root := fun h => hz ((clean_iff ha hl).1 h)
        exact ⟨fun h => ⟨orig, vr, nc, h⟩, fun h => h.2.2.2⟩

omit hr ha in
theorem monitor_paid (xs : List A) (sql : String) (h : monitor i.job (services i) xs = some sql) :
    ∃ s p used rest, xs = used ++ rest ∧ Paid i s p used ∧ i.analyze p.here = some [] ∧
      i.job.text p.here = sql ∧ i.observed p sql = true ∧ i.job.text p.here ≠ i.job.original := by
  cases hf : i.failed with
  | false =>
    rw [monitor_failed xs hf] at h
    cases h
  | true =>
    cases hl : i.analyze i.job.root with
    | none =>
      rw [monitor_noroot xs hl] at h
      cases h
    | some l =>
      by_cases hz : l = []
      · subst hz
        rw [monitor_clean xs hl] at h
        cases h
      · rw [monitor_run xs l hf hl hz] at h
        obtain ⟨s, p, used, rest, h1, h2, h3, h4, h5, h6⟩ :=
          run_some xs _ _ [] l sql (Paid.start l hf hl hz) hl hz h
        exact ⟨s, p, used, rest, h1, by simpa using h2, h3, h4, h5, h6⟩

theorem no_loop {s : Prefix Q} {p : Point Q F} {xs : List A} (h : Paid i s p xs) :
    (s.here :: s.earlier).Nodup := by
  induction h with
  | start => simp
  | refuse _ _ _ _ ih => exact ih
  | @take s p xs a old next prev _ _ oldReport newReport down _ _ _ _ ih =>
    have I := inv_of_paid hr ha prev
    obtain ⟨e1, _, _, _, _⟩ := I.enc
    have hs : i.analyze s.here = some old := by rw [← e1]; exact oldReport
    refine List.nodup_cons.2 ⟨?_, ih⟩
    intro hm
    simp only [takeStep, List.mem_cons] at hm
    rcases hm with he | hm
    · rw [he, hs] at newReport
      cases newReport
      exact Nat.lt_irrefl _ down
    · obtain ⟨now, hnow, hall⟩ := I.now
      rw [hs] at hnow
      cases hnow
      obtain ⟨l, hl, hlt⟩ := hall _ hm
      rw [newReport] at hl
      cases hl
      omega

theorem targets : RuntimeTargets i where
  history := by
    intro s p xs h
    have I := inv_of_paid hr ha h
    exact ⟨I.enc, I.nodup, I.hist⟩
  continuous := fun _ _ _ h => (inv_of_paid hr ha h).interval
  audit := fun _ _ _ h => (inv_of_paid hr ha h).audit
  noLoop := fun _ _ _ h => no_loop hr ha h
  budget := by
    intro s p xs initial now h hinit hnow
    have I := inv_of_paid hr ha h
    have cm := I.commits initial now hinit hnow
    refine ⟨I.spent, I.retries, I.limit, cm, ?_⟩
    have pace := I.pace
    by_cases hz : now = []
    · subst hz
      have h0 := I.calm hnow
      have : p.commits ≤ initial.eraseDups.length := by simpa using cm
      have := Nat.mul_le_mul_left i.job.k this
      omega
    · have hpos : 0 < now.eraseDups.length := by
        cases now with
        | nil => exact absurd rfl hz
        | cons f l => exact List.length_pos_of_mem ((mem_dedup (f :: l) f).2 (by simp))
      have h1 : p.commits + 1 ≤ initial.eraseDups.length := by omega
      have h2 := Nat.mul_le_mul_left i.job.k h1
      rw [Nat.mul_succ] at h2
      have := I.retries
      omega
  suffix := fun s p xs old rest sql h ho hne => suffix_iff hr ha rest s p xs old sql h ho hne
  realized := by
    intro xs sql h
    obtain ⟨s, p, used, rest, h1, h2, h3, h4, h5, _⟩ := monitor_paid xs sql h
    exact ⟨s, p, used, rest, h1, h2, h3, h4, h5⟩
  safeOutput := by
    intro xs sql h
    obtain ⟨s, p, used, rest, h1, h2, h3, h4, h5, h6⟩ := monitor_paid xs sql h
    have I := inv_of_paid hr ha h2
    obtain ⟨e1, _, _, e4, _⟩ := I.enc
    obtain ⟨init, hinit, hne, hf⟩ := I.root
    have orig : i.originalError := (ha.entry).1 hf
    have hs : i.analyze s.here = some [] := by rw [← e1]; exact h3
    have vs : i.valid s.here := (ha.domain _).1 ⟨_, hs⟩
    have nroot : s.here ≠ i.job.root := by
      intro e
      rw [e, hinit] at hs
      cases hs
      exact hne rfl
    have tx : sql = i.job.text s.here := by rw [← h4, e1]
    refine ⟨orig, by rw [← h4]; exact h6, used, rest, s, h1, I.audit, ?_, by rw [← e4]; exact I.spent,
      by rw [← e4]; exact I.limit, vs, fun f => (clean_iff ha hs).2 rfl f, I.interval, tx, ?_⟩
    · intro h0
      exact nroot (I.first h0)
    · rw [tx]
      have h6' : i.job.text s.here ≠ i.job.original := by rw [← e1]; exact h6
      apply (ha.execution s p orig I.enc vs nroot h6').1
      rw [← tx]
      exact h5

end

end AbstractWork.Run

namespace AbstractWork
theorem exactAcceptance : AbstractAC.ExactAcceptance :=
  fun _ _ _ _ _ _ _ _ _ hr ha xs sql => AbstractWork.Run.exact hr ha xs sql

theorem runtime : AbstractAC.Runtime :=
  fun _ _ _ _ _ _ _ _ _ hr ha => AbstractWork.Run.targets hr ha
end AbstractWork
