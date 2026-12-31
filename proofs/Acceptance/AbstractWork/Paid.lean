import Kernel
import AbstractWork.CompTargets
import AbstractWork.Lists
set_option autoImplicit false

namespace AbstractWork.Run
open AC AbstractAC

variable {Q A F R L V : Type} [DecidableEq Q] [DecidableEq F] {i : Instance Q A F R L V}

theorem mem_dedup (l : List F) (f : F) : f ∈ l.eraseDups ↔ f ∈ l := List.mem_eraseDups

omit [DecidableEq Q] in
theorem enum_of (ha : AdapterLaws i) {q : Q} {l : List F} (h : i.analyze q = some l) :
    enumerates (meaning i) q l.eraseDups := by
  refine ⟨AbstractWork.Lists.nodup_eraseDups l, ?_⟩
  intro f
  rw [mem_dedup]
  exact ha.identity q l f h

omit [DecidableEq Q] in
theorem fewer_iff (ha : AdapterLaws i) {q t : Q} {l l' : List F} (hq : i.analyze q = some l)
    (ht : i.analyze t = some l') :
    fewer (meaning i) q t ↔ l'.eraseDups.length < l.eraseDups.length := by
  constructor
  · rintro ⟨xs, ys, ex, ey, hlt⟩
    have e1 := (AbstractWork.Lists.perm_of_nodup_of_mem ex.1 (enum_of ha hq).1
      (fun f => (ex.2 f).trans ((enum_of ha hq).2 f).symm)).length_eq
    have e2 := (AbstractWork.Lists.perm_of_nodup_of_mem ey.1 (enum_of ha ht).1
      (fun f => (ey.2 f).trans ((enum_of ha ht).2 f).symm)).length_eq
    omega
  · intro h
    exact ⟨_, _, enum_of ha hq, enum_of ha ht, h⟩

omit [DecidableEq F] in
theorem edit_iff (hr : RuleLaws i.contract i.checks) (q : Q) (a : A) :
    (services i).edit q a = true ↔ (meaning i).frame q a :=
  AbstractWork.Comp.exact_plan hr q (i.job.target a) (i.plan q a)

omit [DecidableEq Q] in
theorem clean_iff (ha : AdapterLaws i) {q : Q} {l : List F} (h : i.analyze q = some l) :
    clean (meaning i) q ↔ l = [] := by
  constructor
  · intro hc
    cases l with
    | nil => rfl
    | cons f l => exact absurd ((ha.identity q _ f h).1 (by simp)) (hc f)
  · rintro rfl f hf
    have := (ha.identity q [] f h).2 hf
    simp at this

variable (i)

structure Inv (s : Prefix Q) (p : Point Q F) (xs : List A) : Prop where
  root : ∃ init, i.analyze i.job.root = some init ∧ init ≠ [] ∧ i.failed = true
  enc : encodes i s p
  nodup : p.retired.Nodup
  hist : ∀ f, f ∈ p.retired ↔ (∃ q ∈ s.earlier, i.fault q f) ∧ ¬i.fault s.here f
  interval : Interval i s
  audit : Audited i (s.here :: s.earlier) xs
  now : ∃ now, i.analyze s.here = some now ∧
    ∀ q ∈ s.earlier, ∃ l, i.analyze q = some l ∧ now.eraseDups.length < l.eraseDups.length
  spent : p.spent = xs.length
  retries : p.retries ≤ i.job.k
  limit : p.spent ≤ i.job.limit
  commits : ∀ init now, i.analyze i.job.root = some init → i.analyze p.here = some now →
    p.commits + now.eraseDups.length ≤ init.eraseDups.length
  pace : p.spent ≤ i.job.k * p.commits + p.retries
  calm : i.analyze p.here = some [] → p.retries = 0
  first : s.earlier = [] → s.here = i.job.root

variable {i}

omit [DecidableEq Q] [DecidableEq F] in
theorem interval_take (s : Prefix Q) (t : Q) (hI : Interval i s)
    (hstep : ∀ f, i.fault t f → (∃ q ∈ s.earlier, i.fault q f) → i.fault s.here f) :
    Interval i (takeStep s t) := by
  intro newer middle older a b c f e hc ha hcf
  cases newer with
  | nil =>
    simp only [takeStep, List.nil_append, List.cons.injEq] at e
    obtain ⟨rfl, e⟩ := e
    cases middle with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      exact hstep f ha ⟨c, hc, hcf⟩
    | cons m middle =>
      simp only [List.cons_append, List.cons.injEq] at e
      obtain ⟨rfl, e⟩ := e
      have hc' : c ∈ s.earlier := by rw [e]; simp [hc]
      have hm := hstep f ha ⟨c, hc', hcf⟩
      exact hI [] middle older s.here b c f (by simp [e]) hc hm hcf
  | cons n newer =>
    simp only [takeStep, List.cons_append, List.cons.injEq] at e
    exact hI newer middle older a b c f e.2 hc ha hcf

theorem inv_of_paid (hr : RuleLaws i.contract i.checks) (ha : AdapterLaws i)
    {s : Prefix Q} {p : Point Q F} {xs : List A} (h : Paid i s p xs) : Inv i s p xs := by
  induction h with
  | start xs entry ok dirty =>
    refine ⟨⟨xs, ok, dirty, entry⟩, ⟨rfl, rfl, rfl, rfl, rfl⟩, List.nodup_nil, ?_, ?_,
      Audited.start, ⟨xs, ok, by simp⟩, rfl, Nat.zero_le _, Nat.zero_le _, ?_, Nat.le_refl _,
      fun _ => rfl, fun _ => rfl⟩
    · intro f
      simp
    · intro newer middle older a b c f e
      have := congrArg List.length e
      simp at this
      omega
    · intro init now h1 h2
      rw [h1] at h2
      cases h2
      simp
  | refuse a prev openNow dirty ih =>
    obtain ⟨e1, e2, e3, e4, e5⟩ := ih.enc
    refine ⟨ih.root, ⟨e1, e2, by simp [miss, e3], by simp [miss, e4], e5⟩, ih.nodup, ih.hist,
      ih.interval, Audited.skip a ih.audit, ih.now, by simp [ih.spent], ?_, ?_, ih.commits,
      ?_, ?_, ih.first⟩
    · exact openNow.1
    · exact openNow.2
    · have := ih.pace
      simp only
      omega
    · intro hc
      obtain ⟨fs, hfs, hne⟩ := dirty
      rw [hc] at hfs
      cases hfs
      exact absurd rfl hne
  | @take s p xs a old next prev openNow src oldReport newReport down safe planOK linkOK terminal ih =>
    obtain ⟨e1, e2, e3, e4, e5⟩ := ih.enc
    have hs : i.analyze s.here = some old := by rw [← e1]; exact oldReport
    have vq : i.valid s.here := (ha.domain _).1 ⟨_, hs⟩
    have vt : i.valid (i.job.target a) := (ha.domain _).1 ⟨_, newReport⟩
    have fnext : ∀ f, i.fault (i.job.target a) f → f ∉ p.retired := fun f hf =>
      safe f ((ha.identity _ _ f newReport).2 hf)
    have hstep : ∀ f, i.fault (i.job.target a) f → (∃ q ∈ s.earlier, i.fault q f) →
        i.fault s.here f := by
      intro f hf hq
      apply Classical.byContradiction
      intro hn
      exact fnext f hf ((ih.hist f).2 ⟨hq, hn⟩)
    have memNew : ∀ f, f ∈ old.eraseDups.filter (fun f => !next.eraseDups.contains f) ↔
        i.fault s.here f ∧ ¬i.fault (i.job.target a) f := by
      intro f
      simp only [List.mem_filter, mem_dedup, Bool.not_eq_true', List.contains_eq_mem,
        decide_eq_false_iff_not]
      rw [ha.identity _ _ f hs, ha.identity _ _ f newReport]
    refine ⟨ih.root, ⟨rfl, by simp [install, takeStep, e2], rfl, by simp [install, takeStep, e4], ?_⟩,
      ?_, ?_, interval_take s _ ih.interval hstep, ?_, ?_, by simp [install, ih.spent],
      Nat.zero_le _, ?_, ?_, ?_, fun _ => rfl, fun h => by simp [takeStep] at h⟩
    · simp only [takeStep, install, stampHistory, e5, hs, newReport]
      rfl
    · simp only [install]
      refine List.nodup_append.2 ⟨ih.nodup, List.Nodup.sublist List.filter_sublist
        (AbstractWork.Lists.nodup_eraseDups _), ?_⟩
      intro f hf g hg hfg
      subst hfg
      exact ((ih.hist f).1 hf).2 ((memNew f).1 hg).1
    · intro f
      simp only [install, takeStep, List.mem_append, memNew, List.mem_cons]
      rw [ih.hist f]
      constructor
      · rintro (⟨⟨q, hq, hqf⟩, hn⟩ | ⟨h1, h2⟩)
        · refine ⟨⟨q, Or.inr hq, hqf⟩, ?_⟩
          intro ht
          exact fnext f ht ((ih.hist f).2 ⟨⟨q, hq, hqf⟩, hn⟩)
        · exact ⟨⟨s.here, Or.inl rfl, h1⟩, h2⟩
      · rintro ⟨⟨q, hq, hqf⟩, hn⟩
        by_cases hh : i.fault s.here f
        · exact Or.inr ⟨hh, hn⟩
        · rcases hq with rfl | hq
          · exact absurd hqf hh
          · exact Or.inl ⟨⟨q, hq, hqf⟩, hh⟩
    · refine Audited.take a ih.audit ?_ ?_ ?_
      · rw [e1] at planOK
        exact (edit_iff hr _ a).1 planOK
      · rw [e1] at linkOK
        exact (ha.migration _ a vq vt).1 linkOK
      · exact (fewer_iff ha hs newReport).2 down
    · refine ⟨next, newReport, ?_⟩
      intro q hq
      simp only [takeStep, List.mem_cons] at hq
      rcases hq with rfl | hq
      · exact ⟨old, hs, down⟩
      · obtain ⟨now, hnow, hall⟩ := ih.now
        rw [hs] at hnow
        cases hnow
        obtain ⟨l, hl, hlt⟩ := hall q hq
        exact ⟨l, hl, Nat.lt_trans down hlt⟩
    · simp only [install]
      have := openNow.2
      omega
    · intro init now h1 h2
      simp only [install] at h2 ⊢
      rw [newReport] at h2
      cases h2
      have := ih.commits init old h1 oldReport
      omega
    · simp only [install]
      have h1 := ih.pace
      have h2 := openNow.1
      rw [Nat.mul_succ]
      omega

end AbstractWork.Run
