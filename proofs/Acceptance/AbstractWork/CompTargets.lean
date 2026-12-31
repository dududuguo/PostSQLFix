import AbstractWork.Comp
set_option autoImplicit false

namespace AbstractWork.Comp
open AbstractAC AbstractAC.PlanSpec AbstractAC.Check

section
variable {Q R L V : Type} {s : Contract Q R L V} {c : LocalChecks Q R L}

theorem local_at {q : Q} {p : Plan Q R} (h : Local s q p) {front : Plan Q R} {a : Atom Q R}
    {rest : Plan Q R} (e : p = front ++ a :: rest) : Step s q (last q front) a :=
  h front a rest e

theorem compose_legal {q mid t : Q} {left right : Plan Q R}
    (hL : Legal s q mid left) (hR : Legal s mid t right) :
    Legal s q t (left ++ right) ↔ Reauthorized s q mid right ∧ Compatible s q left right := by
  have lastL : ∀ f, last q (left ++ f) = last mid f := by
    intro f
    rw [last_append, hL.2.1]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro front a rest e
      have st := local_at h.2.2.1 (front := left ++ front) (a := a) (rest := rest) (by simp [e])
      rw [lastL] at st
      exact ⟨st.1, st.2.2.1⟩
    · intro front a rest e b hb
      obtain ⟨m, r, hr⟩ := List.append_of_mem hb
      exact h.2.2.2 front a (rest ++ m) b r (by simp [e, hr])
  · rintro ⟨hRe, hC⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro e
      exact hR.1 (List.append_eq_nil_iff.1 e).2
    · rw [lastL]
      exact hR.2.1
    · intro front a rest e
      rcases split_app e with ⟨r1, h1, _⟩ | ⟨f2, h1, h2⟩
      · exact local_at hL.2.2.1 h1
      · subst h1
        rw [lastL]
        have st := local_at hR.2.2.1 h2
        have re := hRe f2 a rest h2
        exact ⟨re.1, st.2.1, re.2, st.2.2.2⟩
    · intro front a middle b rest e
      rcases split_app e with ⟨r1, h1, h2⟩ | ⟨f2, h1, h2⟩
      · rcases split_app h2.symm with ⟨r2, h3, _⟩ | ⟨f3, _, h4⟩
        · exact hL.2.2.2 front a middle b r2 (by rw [h1, h3])
        · exact hC front a r1 h1 b (by rw [h4]; simp)
      · subst h1
        rw [lastL]
        exact hR.2.2.2 f2 a middle b rest h2

theorem readonly_last {q : Q} (hs : RuleLaws s c) : ∀ p : Plan Q R, Local s q p →
    (∀ a ∈ p, ∀ l, ¬s.writable q a.op l) → last q p = q := by
  apply snoc_ind
  · intro _ _
    rfl
  · intro p a ih h hw
    obtain ⟨h1, h2⟩ := (local_snoc s q p a).1 h
    have e := ih h1 (fun b hb => hw b (by simp [hb]))
    rw [last_snoc]
    have : ∀ l, s.read (last q p) l = s.read a.after l := by
      intro l
      by_cases hd : s.read (last q p) l = s.read a.after l
      · exact hd
      · exact absurd (h2.2.2.1 l hd) (hw a (by simp) l)
    rw [← e]
    exact (hs.separates _ _ this).symm

theorem net_frame {q : Q} (l : L) : ∀ p : Plan Q R, Local s q p →
    s.read q l ≠ s.read (last q p) l →
    ∃ front a rest, p = front ++ a :: rest ∧ s.writable q a.op l ∧
      s.read (last q front) l ≠ s.read a.after l ∧ s.read a.after l = s.read (last q p) l := by
  apply snoc_ind
  · intro _ h
    exact absurd rfl h
  · intro p a ih h hd
    obtain ⟨h1, h2⟩ := (local_snoc s q p a).1 h
    rw [last_snoc] at hd ⊢
    by_cases hc : s.read (last q p) l = s.read a.after l
    · obtain ⟨front, b, rest, e, w, d1, d2⟩ := ih h1 (by rw [hc]; exact hd)
      exact ⟨front, b, rest ++ [a], by simp [e], w, d1, d2.trans hc⟩
    · exact ⟨p, a, [], rfl, h2.2.2.1 l hc, hc, rfl⟩

theorem frame_seg {q : Q} {p : Plan Q R} (h : Local s q p) (l : L) : ∀ (seg pre rest : Plan Q R),
    p = pre ++ seg ++ rest → (∀ b ∈ seg, ¬s.writable q b.op l) →
    s.read (last q pre) l = s.read (last q (pre ++ seg)) l
  | [], pre, _, _, _ => by simp
  | b :: seg, pre, rest, e, hw => by
    have st := local_at h (front := pre) (a := b) (rest := seg ++ rest) (by simp [e])
    have e1 : s.read (last q pre) l = s.read b.after l := by
      by_cases hd : s.read (last q pre) l = s.read b.after l
      · exact hd
      · exact absurd (st.2.2.1 l hd) (hw b (by simp))
    have ih := frame_seg h l seg (pre ++ [b]) rest (by simp [e])
      (fun x hx => hw x (by simp [hx]))
    rw [last_snoc] at ih
    rw [e1, ih]
    simp

end

variable {Q R L V : Type} [DecidableEq Q] {s : Contract Q R L V} {c : LocalChecks Q R L}

theorem plan_false {q t : Q} {p : Plan Q R} (hs : RuleLaws s c) (h : ¬Legal s q t p) :
    plan c q t p = false :=
  Bool.eq_false_iff.2 (fun e => h ((exact_plan hs q t p).1 e))

omit [DecidableEq Q] in
theorem witness_of_keep (deps : Q → R → L → Prop) (hsup : Supports s deps)
    {q : Q} {p : Plan Q R} (hL : Local s q p) (front : Plan Q R) (a : Atom Q R)
    (middle : Plan Q R) (b : Atom Q R) (rest : Plan Q R)
    (e : p = front ++ a :: (middle ++ b :: rest))
    (hk : s.keep (last q front) a.op (last q (front ++ a :: middle)))
    (hn : ¬s.keep (last q front) a.op b.after) :
    ∃ front a middle b rest l, p = front ++ a :: (middle ++ b :: rest) ∧
      deps (last q front) a.op l ∧ s.writable q b.op l ∧
      s.read (last q (front ++ a :: middle)) l ≠ s.read b.after l := by
  have : ∃ l, deps (last q front) a.op l ∧
      s.read (last q (front ++ a :: middle)) l ≠ s.read b.after l := by
    apply Classical.byContradiction
    intro hno
    apply hn
    refine (hsup _ _ _ _ ?_).1 hk
    intro l hd
    apply Classical.byContradiction
    intro hne
    exact hno ⟨l, hd, hne⟩
  obtain ⟨l, hd, hne⟩ := this
  have st := local_at hL (front := front ++ a :: middle) (a := b) (rest := rest) (by simp [e])
  exact ⟨front, a, middle, b, rest, l, e, hd, st.2.2.1 l hne, hne⟩

omit [DecidableEq Q] in
theorem conflict (deps : Q → R → L → Prop) (hsup : Supports s deps)
    {q : Q} {p : Plan Q R} (hL : Local s q p) (front : Plan Q R) (a : Atom Q R) :
    ∀ middle : Plan Q R, ∀ (b : Atom Q R) (rest : Plan Q R),
      p = front ++ a :: (middle ++ b :: rest) → ¬s.keep (last q front) a.op b.after →
      ∃ front a middle b rest l, p = front ++ a :: (middle ++ b :: rest) ∧
        deps (last q front) a.op l ∧ s.writable q b.op l ∧
        s.read (last q (front ++ a :: middle)) l ≠ s.read b.after l := by
  apply snoc_ind
  · intro b rest e hn
    have st := local_at hL (front := front) (a := a) (rest := b :: rest) (by simp [e])
    refine witness_of_keep deps hsup hL front a [] b rest e ?_ hn
    have : last q (front ++ [a]) = a.after := last_snoc q front a
    rw [this]
    exact st.2.2.2
  · intro m c ih b rest e hn
    by_cases hk : s.keep (last q front) a.op (last q (front ++ a :: (m ++ [c])))
    · exact witness_of_keep deps hsup hL front a (m ++ [c]) b rest e hk hn
    · have hc : last q (front ++ a :: (m ++ [c])) = c.after := by
        rw [show front ++ a :: (m ++ [c]) = (front ++ a :: m) ++ [c] by simp, last_snoc]
      rw [hc] at hk
      exact ih c (b :: rest) (by simp [e]) hk

theorem targets (hs : RuleLaws s c) : CompositionTargets s c where
  exactPlan := exact_plan hs
  pending := by
    intro q p d hd
    rcases compile_spec hs q p with ⟨h0, _⟩ | ⟨d', hd', _, _, ht, hlen, hm⟩
    · rw [hd] at h0
      cases h0
    · rw [hd] at hd'
      cases hd'
      exact ⟨ht, hlen, fun x r => hm x r⟩
  split := by
    intro q p u
    unfold compile
    rw [List.foldlM_append]
    rfl
  atomic := by
    intro q p u h
    have : compile c q (p ++ u) = (compile c q p).bind (fun d => u.foldlM (push c q) d) := by
      unfold compile
      rw [List.foldlM_append]
      rfl
    rw [this, h]
    rfl
  composeIff := by
    intro q mid t left right h1 h2
    rw [exact_plan hs] at h1 h2
    rw [exact_plan hs]
    exact compose_legal h1 h2
  readonly := by
    intro q t p h hw
    have h' := (exact_plan hs q t p).1 h
    rw [← h'.2.1]
    exact (readonly_last hs p h'.2.2.1 hw).symm
  netFrame := by
    intro q t p h l hd
    have h' := (exact_plan hs q t p).1 h
    rw [← h'.2.1] at hd ⊢
    exact net_frame l p h'.2.2.1 hd
  noBorrow := by
    intro q t front a rest l hw hd
    apply plan_false hs
    intro h
    exact hw ((local_at h.2.2.1 rfl).2.2.1 l hd)
  noMint := by
    intro q t front a rest hg
    apply plan_false hs
    intro h
    exact hg (local_at h.2.2.1 rfl).1
  staleRead := by
    intro q t front a rest he
    apply plan_false hs
    intro h
    exact he (local_at h.2.2.1 rfl).2.1
  finalPost := by
    intro q t front a rest h
    have h' := (exact_plan hs q t _).1 h
    rcases List.eq_nil_or_concat rest with rfl | ⟨r, b, rfl⟩
    · have : last q (front ++ [a]) = a.after := last_snoc q front a
      rw [← h'.2.1, this]
      exact (local_at h'.2.2.1 rfl).2.2.2
    · have : last q (front ++ a :: List.concat r b) = b.after := by
        rw [List.concat_eq_append, show front ++ a :: (r ++ [b]) = (front ++ a :: r) ++ [b] by simp,
          last_snoc]
      rw [← h'.2.1, this]
      exact h'.2.2.2 front a r b [] (by simp)
  noRestore := by
    intro q t front a middle b rest hk
    apply plan_false hs
    intro h
    exact hk (h.2.2.2 front a middle b rest rfl)
  independent := by
    intro deps q p hsup hind hL hne
    rw [exact_plan hs]
    refine ⟨hne, rfl, hL, ?_⟩
    intro front a middle b rest e
    have st := local_at hL (front := front) (a := a) (rest := middle ++ b :: rest) e
    have fr : ∀ l, deps (last q front) a.op l → s.read a.after l = s.read b.after l := by
      intro l hd
      have hw : ∀ x ∈ middle ++ [b], ¬s.writable q x.op l := by
        intro x hx
        rcases List.mem_append.1 hx with hx | hx
        · obtain ⟨m1, m2, hm⟩ := List.append_of_mem hx
          exact hind front a m1 x (m2 ++ b :: rest) (by simp [e, hm]) l hd
        · simp only [List.mem_singleton] at hx
          subst hx
          exact hind front a middle x rest e l hd
      have := frame_seg hL l (middle ++ [b]) (front ++ [a]) rest (by simp [e]) hw
      rw [last_snoc, ← List.append_assoc, last_snoc] at this
      exact this
    exact (hsup _ _ _ _ fr).1 st.2.2.2
  conflictWitness := by
    intro deps q p hsup hL hne hp
    have hS : ¬Survives s q p := by
      intro hS
      rw [(exact_plan hs q _ p).2 ⟨hne, rfl, hL, hS⟩] at hp
      cases hp
    simp only [Survives, Classical.not_forall] at hS
    obtain ⟨front, a, middle, b, rest, e, hk⟩ := hS
    exact conflict deps hsup hL front a middle b rest e hk

end AbstractWork.Comp

namespace AbstractWork
theorem composition : AbstractAC.Composition :=
  fun _ _ _ _ _ _ _ hs => AbstractWork.Comp.targets hs
end AbstractWork
