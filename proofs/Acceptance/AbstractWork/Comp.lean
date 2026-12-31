import Composition
set_option autoImplicit false

namespace AbstractWork.Comp
open AbstractAC AbstractAC.PlanSpec AbstractAC.Check

theorem snoc_ind {α : Type} {P : List α → Prop} (h0 : P []) (hs : ∀ l a, P l → P (l ++ [a])) :
    ∀ l, P l := by
  intro l
  rw [← List.reverse_reverse l]
  induction l.reverse with
  | nil => exact h0
  | cons a t ih =>
    rw [List.reverse_cons]
    exact hs _ _ ih

theorem split_app {α : Type} {L R front rest : List α} {a : α} (h : L ++ R = front ++ a :: rest) :
    (∃ r1, L = front ++ a :: r1 ∧ rest = r1 ++ R) ∨ (∃ f2, front = L ++ f2 ∧ R = f2 ++ a :: rest) := by
  rcases List.append_eq_append_iff.1 h with ⟨as, h1, h2⟩ | ⟨bs, h1, h2⟩
  · exact Or.inr ⟨as, h1, h2⟩
  · cases bs with
    | nil =>
      simp only [List.append_nil, List.nil_append] at h1 h2
      exact Or.inr ⟨[], by simp [h1], by simp [h2]⟩
    | cons b bs =>
      simp only [List.cons_append, List.cons.injEq] at h2
      obtain ⟨rfl, rfl⟩ := h2
      exact Or.inl ⟨bs, h1, rfl⟩

theorem split_snoc {α : Type} {p front rest : List α} {a b : α} (h : p ++ [a] = front ++ b :: rest) :
    (front = p ∧ b = a ∧ rest = []) ∨ (∃ r, rest = r ++ [a] ∧ p = front ++ b :: r) := by
  rcases split_app h with ⟨r1, h1, h2⟩ | ⟨f2, h1, h2⟩
  · exact Or.inr ⟨r1, h2, h1⟩
  · cases f2 with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at h2
      obtain ⟨rfl, rfl⟩ := h2
      exact Or.inl ⟨by simp [h1], rfl, rfl⟩
    | cons c f2 => simp at h2

section
variable {Q R L V : Type}

theorem last_snoc (q : Q) (p : Plan Q R) (a : Atom Q R) : last q (p ++ [a]) = a.after := by
  simp [last]

theorem last_append (q : Q) (l : Plan Q R) : ∀ f, last q (l ++ f) = last (last q l) f := by
  apply snoc_ind
  · simp [last]
  · intro f a _
    rw [← List.append_assoc, last_snoc, last_snoc]

variable (s : Contract Q R L V)

def Step (q x : Q) (a : Atom Q R) : Prop :=
  s.grant q a.op ∧ s.effect x a.op a.after ∧
  (∀ l, s.read x l ≠ s.read a.after l → s.writable q a.op l) ∧ s.keep x a.op a.after

theorem local_iff (q : Q) (p : Plan Q R) :
    Local s q p ↔ ∀ front a rest, p = front ++ a :: rest → Step s q (last q front) a := Iff.rfl

theorem local_snoc (q : Q) (p : Plan Q R) (a : Atom Q R) :
    Local s q (p ++ [a]) ↔ Local s q p ∧ Step s q (last q p) a := by
  rw [local_iff, local_iff]
  constructor
  · intro h
    exact ⟨fun front b rest e => h front b (rest ++ [a]) (by simp [e]), h p a [] rfl⟩
  · rintro ⟨h1, h2⟩ front b rest e
    rcases split_snoc e with ⟨rfl, rfl, rfl⟩ | ⟨r, rfl, e2⟩
    · exact h2
    · exact h1 front b r e2

theorem survives_snoc (q : Q) (p : Plan Q R) (b : Atom Q R) :
    Survives s q (p ++ [b]) ↔ Survives s q p ∧
      ∀ front a middle, p = front ++ a :: middle → s.keep (last q front) a.op b.after := by
  constructor
  · intro h
    refine ⟨fun front a middle c rest e => h front a middle c (rest ++ [b]) (by simp [e]), ?_⟩
    intro front a middle e
    exact h front a middle b [] (by simp [e])
  · rintro ⟨h1, h2⟩ front a middle c rest e
    have e' : p ++ [b] = (front ++ a :: middle) ++ c :: rest := by simp [e]
    rcases split_snoc e' with ⟨e1, rfl, rfl⟩ | ⟨r, rfl, e2⟩
    · exact h2 front a middle e1.symm
    · exact h1 front a middle c r (by simp [e2])

def Pend (q : Q) (p : Plan Q R) (x : Q) (r : R) : Prop :=
  ∃ front a rest, p = front ++ a :: rest ∧ x = last q front ∧ r = a.op

theorem pend_snoc (q : Q) (p : Plan Q R) (a : Atom Q R) (x : Q) (r : R) :
    Pend q (p ++ [a]) x r ↔ (x = last q p ∧ r = a.op) ∨ Pend q p x r := by
  constructor
  · rintro ⟨front, b, rest, e, rfl, rfl⟩
    rcases split_snoc e with ⟨rfl, rfl, rfl⟩ | ⟨r', rfl, e2⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨front, b, r', e2, rfl, rfl⟩
  · rintro (⟨rfl, rfl⟩ | ⟨front, b, rest, e, rfl, rfl⟩)
    · exact ⟨p, a, [], rfl, rfl, rfl⟩
    · exact ⟨front, b, rest ++ [a], by simp [e], rfl, rfl⟩

variable {s} {c : LocalChecks Q R L}

def Good (q : Q) (d : Draft Q R) (a : Atom Q R) : Prop :=
  (s.grant q a.op ∧ s.effect d.tip a.op a.after ∧
    (∀ l, s.read d.tip l ≠ s.read a.after l → s.writable q a.op l)) ∧
  ∀ k ∈ (d.tip,a.op) :: d.pending, s.keep k.1 k.2 a.after

theorem cond_iff (hl : RuleLaws s c) (q : Q) (d : Draft Q R) (a : Atom Q R) :
    (c.granted q a.op && c.applyOK d.tip a.op a.after &&
      (c.changes d.tip a.after).all (c.writes q a.op) &&
      ((d.tip,a.op) :: d.pending).all (fun k => c.holds k.1 k.2 a.after)) = true ↔
    Good (s := s) q d a := by
  simp only [Good, Bool.and_eq_true, List.all_eq_true, hl.menu, hl.action, hl.mask, hl.post, hl.diff]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    exact ⟨⟨h1, h2, h3⟩, h4⟩
  · rintro ⟨⟨h1, h2, h3⟩, h4⟩
    exact ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩

theorem push_cases (hl : RuleLaws s c) (q : Q) (d : Draft Q R) (a : Atom Q R) :
    (Good (s := s) q d a ∧ push c q d a = some ⟨a.after, (d.tip,a.op) :: d.pending⟩) ∨
    (¬Good (s := s) q d a ∧ push c q d a = none) := by
  unfold push
  dsimp only
  split
  · rename_i hb
    exact Or.inl ⟨(cond_iff hl q d a).1 hb, rfl⟩
  · rename_i hb
    exact Or.inr ⟨fun g => hb ((cond_iff hl q d a).2 g), rfl⟩

theorem compile_snoc (q : Q) (p : Plan Q R) (a : Atom Q R) :
    compile c q (p ++ [a]) = (compile c q p).bind (fun d => push c q d a) := by
  unfold compile
  rw [List.foldlM_append]
  cases h : p.foldlM (push c q) (⟨q,[]⟩ : Draft Q R) with
  | none => rfl
  | some d =>
    cases hp : push c q d a <;> simp [hp]

theorem compile_spec (hl : RuleLaws s c) (q : Q) : ∀ p : Plan Q R,
    (compile c q p = none ∧ ¬(Local s q p ∧ Survives s q p)) ∨
    (∃ d, compile c q p = some d ∧ Local s q p ∧ Survives s q p ∧ d.tip = last q p ∧
      d.pending.length = p.length ∧ ∀ x r, (x,r) ∈ d.pending ↔ Pend q p x r) := by
  apply snoc_ind
  · refine Or.inr ⟨⟨q, []⟩, rfl, ?_, ?_, rfl, rfl, ?_⟩
    · intro front a rest e
      simp at e
    · intro front a middle b rest e
      simp at e
    · intro x r
      simp [Pend]
  · intro p a ih
    rcases ih with ⟨h0, hn⟩ | ⟨d, hd, hL, hS, ht, hlen, hm⟩
    · left
      refine ⟨by rw [compile_snoc, h0]; rfl, ?_⟩
      rintro ⟨hL, hS⟩
      exact hn ⟨((local_snoc s q p a).1 hL).1, ((survives_snoc s q p a).1 hS).1⟩
    · rcases push_cases hl q d a with ⟨hg, hp⟩ | ⟨hg, hp⟩
      · right
        refine ⟨_, by rw [compile_snoc, hd]; exact hp, ?_, ?_, ?_, ?_, ?_⟩
        · rw [local_snoc]
          refine ⟨hL, ?_⟩
          rw [← ht]
          exact ⟨hg.1.1, hg.1.2.1, hg.1.2.2, hg.2 _ List.mem_cons_self⟩
        · rw [survives_snoc]
          refine ⟨hS, ?_⟩
          intro front b middle e
          exact hg.2 (last q front, b.op)
            (List.mem_cons_of_mem _ ((hm _ _).2 ⟨front, b, middle, e, rfl, rfl⟩))
        · simp [last_snoc]
        · simp [hlen]
        · intro x r
          rw [pend_snoc, List.mem_cons, Prod.mk.injEq, hm, ht]
      · left
        refine ⟨by rw [compile_snoc, hd]; exact hp, ?_⟩
        rintro ⟨hL', hS'⟩
        apply hg
        obtain ⟨_, h2⟩ := (local_snoc s q p a).1 hL'
        obtain ⟨_, h4⟩ := (survives_snoc s q p a).1 hS'
        rw [← ht] at h2
        refine ⟨⟨h2.1, h2.2.1, h2.2.2.1⟩, ?_⟩
        intro k hk
        rcases List.mem_cons.1 hk with rfl | hk
        · exact h2.2.2.2
        · obtain ⟨front, b, rest, e, h1, h3⟩ := (hm k.1 k.2).1 hk
          rw [h1, h3]
          exact h4 front b rest e

theorem legal_iff (q t : Q) (p : Plan Q R) :
    Legal s q t p ↔ p ≠ [] ∧ last q p = t ∧ Local s q p ∧ Survives s q p := Iff.rfl

variable [DecidableEq Q]

theorem exact_plan (hl : RuleLaws s c) (q t : Q) (p : Plan Q R) :
    plan c q t p = true ↔ Legal s q t p := by
  rw [legal_iff]
  unfold plan
  rcases compile_spec hl q p with ⟨h0, hn⟩ | ⟨d, hd, hL, hS, ht, _, _⟩
  · rw [h0]
    constructor
    · intro h
      simp at h
    · rintro ⟨_, _, hL, hS⟩
      exact absurd ⟨hL, hS⟩ hn
  · rw [hd, ← ht]
    cases p with
    | nil => simp
    | cons a p => simp [hL, hS]

end
end AbstractWork.Comp
