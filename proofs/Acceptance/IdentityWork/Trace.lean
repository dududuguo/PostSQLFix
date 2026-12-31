import IdentityWork.GateProof
set_option autoImplicit false
namespace P0.Work
open Spec Eval

theorem run_append (c : Context) (xs ys : List Offer) :
    run c (xs ++ ys) = scan c (run c xs) ys := by simp [run, scan, List.foldl_append]

theorem run_snoc (c : Context) (xs : List Offer) (a : Offer) :
    run c (xs ++ [a]) = step c (run c xs) a := by rw [run_append]; rfl

theorem scan_cons (c : Context) (s : State) (a : Offer) (ys : List Offer) :
    scan c s (a::ys) = scan c (step c s a) ys := rfl

theorem run_induct (c : Context) (P : List Offer → State → Prop) (h0 : P [] (start c))
    (hs : ∀ xs a, P xs (run c xs) → P (xs ++ [a]) (step c (run c xs) a)) (xs : List Offer) :
    P xs (run c xs) := by
  have : ∀ ys : List Offer, P ys.reverse (run c ys.reverse) := by
    intro ys
    induction ys with
    | nil => exact h0
    | cons a ys ih => rw [List.reverse_cons, run_snoc]; exact hs _ a ih
  simpa using this xs.reverse

inductive Outcome (c : Context) (s : State) (a : Offer) : State → Prop
  | idle : enabled c s = false → Outcome c s a s
  | reject : enabled c s = true → attempt c s a = none →
      Outcome c s a {s with point := {s.point with
        retries := s.point.retries + 1, spent := s.point.spent + 1}}
  | commit (u : State) : Pre c s a → Installed c s a u → Outcome c s a u

theorem step_outcome (c : Context) (s : State) (a : Offer) : Outcome c s a (step c s a) := by
  unfold step
  by_cases he : enabled c s = true
  · rw [if_pos he]
    cases h : attempt c s a with
    | none => exact .reject he h
    | some u =>
      obtain ⟨h1,h2⟩ := (attempt_iff _ _ _ _).1 h
      exact .commit u h1 h2
  · rw [if_neg he]; exact .idle (by simpa using he)

theorem step_idle {c : Context} {s : State} (h : enabled c s = false) (a : Offer) :
    step c s a = s := by simp [step, h]

theorem scan_idle {c : Context} {s : State} (h : enabled c s = false) (ys : List Offer) :
    scan c s ys = s := by
  induction ys with
  | nil => rfl
  | cons a ys ih => rw [scan_cons, step_idle h, ih]

/-- Progress accounting between any two points of one trace. -/
def Later (c : Context) (s u : State) :=
  s.point.history.IsPrefix u.point.history ∧
  u.point.commits + (active c.db u.point.tip).length ≤
    s.point.commits + (active c.db s.point.tip).length ∧
  ((u.point.commits = s.point.commits ∧ u.point.tip = s.point.tip) ∨
    (s.point.commits < u.point.commits ∧
      (active c.db u.point.tip).length < (active c.db s.point.tip).length))

theorem later_refl (c : Context) (s : State) : Later c s s :=
  ⟨List.prefix_refl _,Nat.le_refl _,Or.inl ⟨rfl,rfl⟩⟩

theorem later_trans {c : Context} {s u v : State} (h : Later c s u) (k : Later c u v) :
    Later c s v := by
  obtain ⟨h1,h2,h3⟩ := h
  obtain ⟨k1,k2,k3⟩ := k
  refine ⟨h1.trans k1,by omega,?_⟩
  rcases h3 with ⟨a,b⟩ | ⟨a,b⟩ <;> rcases k3 with ⟨d,e⟩ | ⟨d,e⟩
  · exact Or.inl ⟨d.trans a,e.trans b⟩
  · rw [b] at e; exact Or.inr ⟨by omega,e⟩
  · rw [e]; exact Or.inr ⟨by omega,b⟩
  · exact Or.inr ⟨by omega,by omega⟩

theorem later_step (c : Context) (s : State) (a : Offer) : Later c s (step c s a) := by
  generalize hu : step c s a = u
  have := step_outcome c s a
  rw [hu] at this
  cases this with
  | idle => exact later_refl c s
  | reject => exact ⟨List.prefix_refl _,Nat.le_refl _,Or.inl ⟨rfl,rfl⟩⟩
  | commit _ hp hi =>
    have hl := hp.2.2.2.2.2.1
    refine ⟨?_,?_,Or.inr ⟨?_,?_⟩⟩ <;> rw [hi.1]
    · exact List.prefix_append _ _
    · simp only [candidate]; omega
    · simp only [candidate]; omega
    · exact hl

theorem later_scan (c : Context) (s : State) (ys : List Offer) : Later c s (scan c s ys) := by
  induction ys generalizing s with
  | nil => exact later_refl c s
  | cons a ys ih => exact later_trans (later_step c s a) (ih _)

theorem later_run (c : Context) (xs ys : List Offer) : Later c (run c xs) (run c (xs ++ ys)) := by
  rw [run_append]; exact later_scan _ _ _

theorem seen_snoc (c : Context) (xs : List Offer) (a : Offer) (f : Fault) :
    Seen c (xs ++ [a]) f ↔ Seen c xs f ∨ Present c.db (tip c (xs ++ [a])) f := by
  constructor
  · rintro ⟨front,rest,h,hp⟩
    rcases List.append_eq_append_iff.1 h with ⟨m,h1,h2⟩ | ⟨m,h1,h2⟩
    · cases m with
      | nil => simp at h1 h2; subst h1; exact Or.inl ⟨front,[],by simp,hp⟩
      | cons b m =>
        simp only [List.cons_append, List.cons.injEq] at h2
        obtain ⟨rfl,h2⟩ := h2
        obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.1 h2.symm
        rw [h1] at hp; exact Or.inr hp
    · exact Or.inl ⟨front,m,h1,hp⟩
  · rintro (⟨front,rest,h,hp⟩ | hp)
    · exact ⟨front,rest ++ [a],by rw [h, List.append_assoc],hp⟩
    · exact ⟨xs ++ [a],[],by simp,hp⟩

theorem history_iff (c : Context) (xs : List Offer) :
    ∀ f, f ∈ (run c xs).point.history ↔ Seen c xs f ∧ ¬Present c.db (run c xs).point.tip f := by
  refine run_induct c (fun xs s => ∀ f, f ∈ s.point.history ↔
    Seen c xs f ∧ ¬Present c.db s.point.tip f) ?_ ?_ xs
  · intro f
    constructor
    · intro h; simp [start] at h
    · rintro ⟨⟨front,rest,h,hp⟩,hn⟩
      obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.1 h.symm
      exact absurd hp hn
  · intro xs a ih f
    rw [seen_snoc]
    have ht : tip c (xs ++ [a]) = (step c (run c xs) a).point.tip := by rw [tip, run_snoc]
    rw [ht]
    have self : Present c.db (run c xs).point.tip f → Seen c xs f := fun h => ⟨xs,[],by simp,h⟩
    have ih := ih f
    generalize hu : step c (run c xs) a = u
    have ho := step_outcome c (run c xs) a
    rw [hu] at ho
    cases ho with
    | idle =>
      rw [ih]
      exact ⟨fun h => ⟨Or.inl h.1,h.2⟩,fun h => ⟨h.1.resolve_right h.2,h.2⟩⟩
    | reject =>
      show f ∈ (run c xs).point.history ↔ _ ∧ ¬Present c.db (run c xs).point.tip f
      rw [ih]
      exact ⟨fun h => ⟨Or.inl h.1,h.2⟩,fun h => ⟨h.1.resolve_right h.2,h.2⟩⟩
    | commit _ hp hi =>
      rw [hi.1, history_candidate, ih]
      show _ ↔ (_ ∨ Present c.db a.target f) ∧ ¬Present c.db a.target f
      have hh := hp.2.2.2.2.2.2 f
      rw [ih] at hh
      constructor
      · rintro (h | ⟨h,h'⟩)
        · exact ⟨Or.inl h.1,hh h⟩
        · exact ⟨Or.inl (self h),h'⟩
      · rintro ⟨h,h'⟩
        by_cases hq : Present c.db (run c xs).point.tip f
        · exact Or.inr ⟨hq,h'⟩
        · exact Or.inl ⟨h.resolve_right h',hq⟩

theorem history_nodup (c : Context) (xs : List Offer) : (run c xs).point.history.Nodup := by
  refine run_induct c (fun _ s => s.point.history.Nodup) (by simp [start]) ?_ xs
  intro xs a ih
  generalize hu : step c (run c xs) a = u
  have ho := step_outcome c (run c xs) a
  rw [hu] at ho
  cases ho with
  | idle => exact ih
  | reject => exact ih
  | commit _ hp hi =>
    rw [hi.1]
    simp only [candidate, List.nodup_append]
    refine ⟨ih,(active_nodup _ _).filter _,?_⟩
    rintro f hf g hg rfl
    exact ((history_iff c xs f).1 hf).2 ((mem_active _ _ _).1 (List.mem_filter.1 hg).1)

structure Good (c : Context) (xs : List Offer) (s : State) : Prop where
  supported : 0 < s.point.commits → Supported c.db s.point.tip
  sql : 0 < s.point.commits → Observed c (start c).point .sql
  retries : s.point.retries ≤ c.k
  limit : s.point.spent ≤ c.limit
  length : s.point.spent ≤ xs.length
  upper : s.point.spent ≤ c.k * s.point.commits + s.point.retries
  lower : s.point.commits + s.point.retries ≤ s.point.spent
  busy : 0 < s.point.retries → active c.db s.point.tip ≠ []
  ticket : ∀ r, s.ticket = some r → 0 < s.point.commits ∧ active c.db s.point.tip = [] ∧
    fetch c s.point = some r ∧ success r.result = true
  sealed : 0 < s.point.commits → active c.db s.point.tip = [] → ∃ r, s.ticket = some r

theorem good (c : Context) (xs : List Offer) : Good c xs (run c xs) := by
  refine run_induct c (Good c) ?_ ?_ xs
  · constructor <;> simp [start]
  · intro xs a ih
    generalize hu : step c (run c xs) a = u
    have ho := step_outcome c (run c xs) a
    rw [hu] at ho
    cases ho with
    | idle => exact {ih with length := by have := ih.length; simp; omega}
    | reject he _ =>
      obtain ⟨h1,h2,h3,h4,h5,h6⟩ := (enabled_iff _ _).1 he
      have h7 := ih.length
      have h8 := ih.upper
      have h9 := ih.lower
      exact {
        supported := ih.supported
        sql := ih.sql
        retries := by show _ + 1 ≤ _; omega
        limit := by show _ + 1 ≤ _; omega
        length := by show _ + 1 ≤ _; simp; omega
        upper := by
          show (run c xs).point.spent + 1 ≤
            c.k * (run c xs).point.commits + ((run c xs).point.retries + 1)
          omega
        lower := by
          show (run c xs).point.commits + ((run c xs).point.retries + 1) ≤
            (run c xs).point.spent + 1
          omega
        busy := fun _ => h6
        ticket := fun r hr => by
          have hr : (run c xs).ticket = some r := hr
          rw [h2] at hr; cases hr
        sealed := fun _ h => absurd h h6 }
    | commit _ hp hi =>
      obtain ⟨h1,h2,h3,h4,h5,h6⟩ := (enabled_iff _ _).1 hp.1
      have h7 := ih.length
      have h8 := ih.upper
      have h9 := ih.lower
      obtain ⟨hi1,hi2⟩ := hi
      constructor
      · intro _; rw [hi1]; exact hp.2.2.1
      · intro _; exact h1
      · rw [hi1]; exact Nat.zero_le _
      · rw [hi1]; show _ + 1 ≤ _; omega
      · rw [hi1]; show _ + 1 ≤ _; simp; omega
      · rw [hi1]; show _ + 1 ≤ c.k * (_ + 1) + 0; rw [Nat.mul_succ]; omega
      · rw [hi1]; show _ + 1 + 0 ≤ _ + 1; omega
      · rw [hi1]; intro h; exact absurd h (Nat.lt_irrefl 0)
      · intro r hr
        rcases hi2 with ⟨hn,r',hr',hf,hs⟩ | ⟨_,hn⟩
        · rw [hr'] at hr; cases hr
          refine ⟨by rw [hi1]; exact Nat.succ_pos _,by rw [hi1]; exact hn,hf,hs⟩
        · rw [hn] at hr; cases hr
      · intro _ hn
        rcases hi2 with ⟨_,r',hr',_⟩ | ⟨hn',_⟩
        · exact ⟨r',hr'⟩
        · rw [hi1] at hn; exact absurd hn hn'
end P0.Work
