import AbstractWork.Paid
import AbstractWork.Replay
set_option autoImplicit false

namespace AbstractWork.Run
open AC AbstractAC AbstractWork.Replay

variable {Q A F R L V : Type} [DecidableEq Q] [DecidableEq F] {i : Instance Q A F R L V}

omit [DecidableEq Q] in
theorem bad_false (e : Services Q A F) (p : Point Q F) (old next : List F) (a : A) :
    bad e p old next a = false ↔ next.length < old.length ∧ (∀ f ∈ next, f ∉ p.retired) ∧
      e.edit p.here a = true ∧ e.links p.here a = true := by
  simp only [bad, Bool.or_eq_false_iff, decide_eq_false_iff_not, Nat.not_le, List.any_eq_false,
    List.contains_eq_mem, decide_eq_true_eq, Bool.not_eq_false', ge_iff_le]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    exact ⟨h1, h2, h3, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩

omit [DecidableEq Q] [DecidableEq F] in
theorem wins_cons (j : Job Q A) (m : Meaning Q A F) (s : Prefix Q) (a : A) (rest : List A)
    (sql : String) : wins j m s (a :: rest) sql ↔ s.retries < j.k ∧ s.spent < j.limit ∧
      ((permitted j m s a ∧ terminal j m s (j.target a) ∧ sql = j.text (j.target a)) ∨
       (permitted j m s a ∧ ¬clean m (j.target a) ∧ wins j m (takeStep s (j.target a)) rest sql) ∨
       (¬(permitted j m s a ∧ (¬clean m (j.target a) ∨ terminal j m s (j.target a))) ∧
         wins j m (miss s) rest sql)) := Iff.rfl

omit [DecidableEq Q] [DecidableEq F] in
theorem wins_refuse {j : Job Q A} {m : Meaning Q A F} {s : Prefix Q} {a : A} {rest : List A}
    {sql : String} (hk : s.retries < j.k) (hl : s.spent < j.limit)
    (h : ¬(permitted j m s a ∧ (¬clean m (j.target a) ∨ terminal j m s (j.target a)))) :
    wins j m s (a :: rest) sql ↔ wins j m (miss s) rest sql := by
  rw [wins_cons]
  constructor
  · rintro ⟨_, _, ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨_, h3⟩⟩
    · exact absurd ⟨h1, Or.inr h2⟩ h
    · exact absurd ⟨h1, Or.inl h2⟩ h
    · exact h3
  · intro hw
    exact ⟨hk, hl, Or.inr (Or.inr ⟨h, hw⟩)⟩

omit [DecidableEq Q] [DecidableEq F] in
theorem wins_continue {j : Job Q A} {m : Meaning Q A F} {s : Prefix Q} {a : A} {rest : List A}
    {sql : String} (hk : s.retries < j.k) (hl : s.spent < j.limit)
    (hp : permitted j m s a) (hc : ¬clean m (j.target a)) :
    wins j m s (a :: rest) sql ↔ wins j m (takeStep s (j.target a)) rest sql := by
  rw [wins_cons]
  constructor
  · rintro ⟨_, _, ⟨_, h2, _⟩ | ⟨_, _, h3⟩ | ⟨h1, _⟩⟩
    · exact absurd h2.1 hc
    · exact h3
    · exact absurd ⟨hp, Or.inl hc⟩ h1
  · intro hw
    exact ⟨hk, hl, Or.inr (Or.inl ⟨hp, hc, hw⟩)⟩

omit [DecidableEq Q] [DecidableEq F] in
theorem wins_done {j : Job Q A} {m : Meaning Q A F} {s : Prefix Q} {a : A} {rest : List A}
    {sql : String} (hk : s.retries < j.k) (hl : s.spent < j.limit)
    (hp : permitted j m s a) (hd : terminal j m s (j.target a)) :
    wins j m s (a :: rest) sql ↔ sql = j.text (j.target a) := by
  rw [wins_cons]
  constructor
  · rintro ⟨_, _, ⟨_, _, h3⟩ | ⟨_, h2, _⟩ | ⟨h1, _⟩⟩
    · exact h3
    · exact absurd hd.1 h2
    · exact absurd ⟨hp, Or.inr hd⟩ h1
  · intro e
    exact ⟨hk, hl, Or.inl ⟨hp, hd, e⟩⟩

variable (hr : RuleLaws i.contract i.checks) (ha : AdapterLaws i)
include hr ha

theorem permitted_iff {s : Prefix Q} {p : Point Q F} {xs : List A} (I : Inv i s p xs) {a : A}
    {old reports : List F} (hold : i.analyze p.here = some old)
    (hrep : i.analyze (i.job.target a) = some reports) :
    permitted i.job (meaning i) s a ↔
      i.current p a = true ∧ bad (services i) p old.eraseDups reports.eraseDups a = false := by
  obtain ⟨e1, _, _, _, _⟩ := I.enc
  have hs : i.analyze s.here = some old := by rw [← e1]; exact hold
  have vq : i.valid s.here := (ha.domain _).1 ⟨_, hs⟩
  have vt : i.valid (i.job.target a) := (ha.domain _).1 ⟨_, hrep⟩
  rw [bad_false]
  have src : (meaning i).source s a ↔ i.current p a = true := (ha.stamp s p a I.enc).symm
  have frm : (meaning i).frame s.here a ↔ (services i).edit p.here a = true := by
    rw [e1]
    exact (edit_iff hr _ a).symm
  have cor : (meaning i).correspondence s.here a ↔ (services i).links p.here a = true := by
    rw [e1]
    exact (ha.migration _ a vq vt).symm
  have few : fewer (meaning i) s.here (i.job.target a) ↔
      reports.eraseDups.length < old.eraseDups.length := fewer_iff ha hs hrep
  have con : continuous (meaning i) s (i.job.target a) ↔ ∀ f ∈ reports.eraseDups, f ∉ p.retired := by
    constructor
    · intro h f hf hr'
      have ht : i.fault (i.job.target a) f := (ha.identity _ _ f hrep).1 ((mem_dedup _ _).1 hf)
      have := (I.hist f).1 hr'
      exact this.2 (h f ht this.1)
    · intro h f ht hq
      apply Classical.byContradiction
      intro hn
      exact h f ((mem_dedup _ _).2 ((ha.identity _ _ f hrep).2 ht)) ((I.hist f).2 ⟨hq, hn⟩)
  have sup : (meaning i).supported (i.job.target a) := vt
  unfold permitted
  rw [src, frm, cor, few, con]
  constructor
  · rintro ⟨h1, _, h3, h4, h5, h6⟩
    exact ⟨h1, h5, h6, h3, h4⟩
  · rintro ⟨h1, h5, h6, h3, h4⟩
    exact ⟨h1, sup, h3, h4, h5, h6⟩

omit [DecidableEq Q] hr in
theorem not_permitted_none {s : Prefix Q} {a : A} (h : i.analyze (i.job.target a) = none) :
    ¬permitted i.job (meaning i) s a := by
  intro hp
  obtain ⟨xs, hx⟩ := (ha.domain _).2 hp.2.1
  rw [h] at hx
  cases hx

omit [DecidableEq Q] hr ha in
theorem enc_take {s : Prefix Q} {p : Point Q F} {t : Q} {old next : List F} (hen : encodes i s p)
    (hold : i.analyze p.here = some old) (hnext : i.analyze t = some next) :
    encodes i (takeStep s t) (install p t old next) := by
  obtain ⟨e1, e2, _, e4, e5⟩ := hen
  have hs : i.analyze s.here = some old := by rw [← e1]; exact hold
  refine ⟨rfl, by simp [install, takeStep, e2], rfl, by simp [install, takeStep, e4], ?_⟩
  simp only [takeStep, install, stampHistory, e5, hs, hnext]
  rfl

omit [DecidableEq Q] hr ha in
theorem target_ne_root {s : Prefix Q} {p : Point Q F} {xs : List A} (I : Inv i s p xs) {t : Q}
    {old next : List F} (hold : i.analyze p.here = some old) (hnext : i.analyze t = some next)
    (down : next.eraseDups.length < old.eraseDups.length) : t ≠ i.job.root := by
  intro e
  obtain ⟨init, hinit, _, _⟩ := I.root
  rw [e, hinit] at hnext
  cases hnext
  have := I.commits _ _ hinit hold
  omega

omit hr in
theorem done_iff {s : Prefix Q} {p : Point Q F} {xs : List A} (I : Inv i s p xs) {a : A}
    {old : List F} (hold : i.analyze p.here = some old)
    (hrep : i.analyze (i.job.target a) = some []) (down : ([] : List F).eraseDups.length < old.eraseDups.length) :
    terminal i.job (meaning i) s (i.job.target a) ↔
      (i.job.text (i.job.target a) != i.job.original &&
        (services i).executed (advance p (i.job.target a) old.eraseDups ([] : List F).eraseDups)
          (i.job.text (i.job.target a))) = true := by
  obtain ⟨init, _, _, hf⟩ := I.root
  have orig : i.originalError := (ha.entry).1 hf
  have hcl : clean (meaning i) (i.job.target a) := (clean_iff ha hrep).2 rfl
  have vt : i.valid (i.job.target a) := (ha.domain _).1 ⟨_, hrep⟩
  have hne := target_ne_root I hold hrep down
  have hen := enc_take I.enc hold hrep
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]
  unfold terminal
  constructor
  · rintro ⟨_, h2, h3⟩
    exact ⟨h2, (ha.execution _ _ orig hen vt hne h2).2 h3⟩
  · rintro ⟨h2, h3⟩
    exact ⟨hcl, h2, (ha.execution _ _ orig hen vt hne h2).1 h3⟩

theorem suffix_iff : ∀ (rest : List A) (s : Prefix Q) (p : Point Q F) (xs : List A)
    (old : List F) (sql : String), Paid i s p xs → i.analyze p.here = some old → old ≠ [] →
    (replay i.job (services i) p old.eraseDups rest = some sql ↔ wins i.job (meaning i) s rest sql)
  | [], _, _, _, _, _, _, _, _ => by simp [replay, wins]
  | a :: rest, s, p, xs, old, sql, hp, hold, hne => by
    have I := inv_of_paid hr ha hp
    obtain ⟨e1, _, e3, e4, _⟩ := I.enc
    have dirty : ∃ fs, i.analyze p.here = some fs ∧ fs ≠ [] := ⟨old, hold, hne⟩
    by_cases hb : i.job.k ≤ p.retries ∨ i.job.limit ≤ p.spent
    · rw [stop _ _ _ _ _ _ hb]
      constructor
      · intro h
        cases h
      · intro h
        rcases hb with hb | hb
        · have := ((wins_cons _ _ _ _ _ _).1 h).1
          omega
        · have := ((wins_cons _ _ _ _ _ _).1 h).2.1
          omega
    · have hk : p.retries < i.job.k := by omega
      have hl : p.spent < i.job.limit := by omega
      have hk' : s.retries < i.job.k := by omega
      have hl' : s.spent < i.job.limit := by omega
      have hopen : openBudget i p := ⟨hk, hl⟩
      have refuse : ¬(permitted i.job (meaning i) s a ∧
          (¬clean (meaning i) (i.job.target a) ∨ terminal i.job (meaning i) s (i.job.target a))) →
          replay i.job (services i) p old.eraseDups (a :: rest) =
            replay i.job (services i) (bump p) old.eraseDups rest →
          (replay i.job (services i) p old.eraseDups (a :: rest) = some sql ↔
            wins i.job (meaning i) s (a :: rest) sql) := by
        intro h e
        rw [e, wins_refuse hk' hl' h]
        exact suffix_iff rest (miss s) (bump p) (xs ++ [a]) old sql
          (Paid.refuse a hp hopen dirty) hold hne
      cases hc : i.current p a with
      | false =>
        apply refuse
        · rintro ⟨hpm, _⟩
          have := (ha.stamp s p a I.enc).2 hpm.1
          rw [hc] at this
          cases this
        · exact not_current _ _ _ _ _ _ hk hl hc
      | true =>
        cases hrep : i.analyze (i.job.target a) with
        | none =>
          apply refuse
          · rintro ⟨hpm, _⟩
            exact not_permitted_none ha hrep hpm
          · exact no_report _ _ _ _ _ _ hk hl hc hrep
        | some reports =>
          have piff := permitted_iff hr ha I hold hrep
          cases hbad : bad (services i) p old.eraseDups reports.eraseDups a with
          | true =>
            apply refuse
            · rintro ⟨hpm, _⟩
              have := (piff.1 hpm).2
              rw [hbad] at this
              cases this
            · exact rejected _ _ _ _ _ _ hk hl hc reports hrep hbad
          | false =>
            have hpm := piff.2 ⟨hc, hbad⟩
            obtain ⟨hdown, hsafe, hedit, hlink⟩ := (bad_false _ _ _ _ _).1 hbad
            by_cases hz : reports = []
            · subst hz
              rw [finishes _ _ _ _ _ _ hk hl hc hrep hbad]
              have hd := done_iff ha I hold hrep hdown
              by_cases hcond : (i.job.text (i.job.target a) != i.job.original &&
                  (services i).executed (advance p (i.job.target a) old.eraseDups [])
                    (i.job.text (i.job.target a))) = true
              · rw [if_pos hcond, wins_done hk' hl' hpm (hd.2 hcond)]
                constructor
                · intro h
                  cases h
                  rfl
                · intro h
                  rw [h]
              · rw [if_neg hcond]
                have hn : ¬(permitted i.job (meaning i) s a ∧
                    (¬clean (meaning i) (i.job.target a) ∨
                      terminal i.job (meaning i) s (i.job.target a))) := by
                  rintro ⟨_, hx | hx⟩
                  · exact hx ((clean_iff ha hrep).2 rfl)
                  · exact hcond (hd.1 hx)
                rw [wins_refuse hk' hl' hn]
                exact suffix_iff rest (miss s) (bump p) (xs ++ [a]) old sql
                  (Paid.refuse a hp hopen dirty) hold hne
            · have hcl : ¬clean (meaning i) (i.job.target a) := fun h => hz ((clean_iff ha hrep).1 h)
              rw [continues _ _ _ _ _ _ hk hl hc reports hrep hbad hz, wins_continue hk' hl' hpm hcl]
              exact suffix_iff rest (takeStep s (i.job.target a)) (install p (i.job.target a) old reports)
                (xs ++ [a]) reports sql
                (Paid.take a old reports hp hopen hc hold hrep hdown
                  (fun f hf => hsafe f ((mem_dedup _ _).2 hf)) hedit hlink (fun h => absurd h hz))
                hrep hz

end AbstractWork.Run
