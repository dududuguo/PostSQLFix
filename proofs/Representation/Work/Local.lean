import Bridge.Targets
set_option autoImplicit false
namespace Bridge.Work.Loc
open PostSQLFix Bridge

theorem grantExact : ∀ gs r t, allowed gs r t = true ↔ Authorized gs r t := by
  intro gs r t
  unfold allowed Authorized
  cases h : grant gs r with
  | none =>
    simp
  | some g =>
    simp only [Option.some.injEq, exists_eq_left']
    cases g.keep with
    | true =>
      simp only [↓reduceIte, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, List.contains_iff_mem,
        true_and, Bool.true_eq_false, false_and, or_false]
      constructor
      · intro h1
        right
        rcases h1 with hr | ⟨ho, hc⟩
        · exact Or.inl hr
        · exact Or.inr ⟨hc, ho⟩
      · intro h1
        rcases h1 with rfl | hr | ⟨hc, ho⟩
        · exact Or.inl rfl
        · exact Or.inl hr
        · exact Or.inr ⟨ho, hc⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true,
        List.isEmpty_iff, beq_iff_eq, List.contains_iff_mem, Bool.not_eq_true', false_and,
        true_and, false_or]
      constructor
      · rintro ⟨h1, h2⟩
        by_cases hrt : r = t
        · exact Or.inl hrt
        · right
          refine ⟨?_, ?_⟩
          · intro hq
            rcases h2 with hqf | hc
            · exact absurd hq (by rw [hqf]; decide)
            · exact hc
          · intro hne
            rcases h1 with (hemp | hrt') | ⟨ho, hc⟩
            · exact absurd hemp hne
            · exact absurd hrt' hrt
            · exact ⟨ho, hc⟩
      · intro h1
        rcases h1 with rfl | ⟨hq, ho⟩
        · exact ⟨Or.inl (Or.inr rfl), Or.inr rfl⟩
        · constructor
          · by_cases hemp : g.owners = []
            · exact Or.inl (Or.inl hemp)
            · exact Or.inr ⟨(ho hemp).1, (ho hemp).2⟩
          · by_cases hqg : g.qualify = true
            · exact Or.inr (hq hqg)
            · exact Or.inl (Bool.eq_false_iff.mpr hqg)

theorem noPermission : ∀ gs r t, grant gs r = none → allowed gs r t = true → r = t := by
  intro gs r t hnone hall
  unfold allowed at hall
  rw [hnone] at hall
  exact beq_iff_eq.mp hall

theorem lastWriter : ∀ gs g, grant (gs ++ [g]) g.site = some g := by
  intro gs g
  unfold grant
  rw [List.reverse_append]
  simp

theorem counterExact : ∀ q t, noExtraLoops q t = true ↔ ∀ r, (loops t).count r ≤ (loops q).count r := by
  intro q t
  unfold noExtraLoops
  rw [List.all_eq_true]
  constructor
  · intro h r
    by_cases hmem : r ∈ loops t
    · exact decide_eq_true_iff.mp (h r hmem)
    · rw [List.count_eq_zero_of_not_mem hmem]
      exact Nat.zero_le _
  · intro h r _
    exact decide_eq_true_iff.mpr (h r)

theorem visibleIff : ∀ ss a, resolves ss a = true ↔ Visible ss a := by
  intro ss a
  unfold resolves Visible
  rw [List.any_eq_true]
  simp only [beq_iff_eq]

private lemma pin_iff (ss : List Source) (old new : Ref) :
    pin ss old new = true ↔
      Visible ss new.role ∧ (Visible ss old.role → old.role = new.role) := by
  unfold pin
  rw [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, visibleIff]
  constructor
  · rintro ⟨hnew, hcond⟩
    refine ⟨hnew, fun hold => ?_⟩
    rcases hcond with hfalse | heq
    · have htrue := (visibleIff ss old.role).mpr hold
      rw [hfalse] at htrue
      exact absurd htrue (by decide)
    · exact heq
  · rintro ⟨hnew, himp⟩
    refine ⟨hnew, ?_⟩
    cases h : resolves ss old.role with
    | false => exact Or.inl rfl
    | true => exact Or.inr (himp ((visibleIff ss old.role).mp h))

theorem edgeExact : ∀ ss a e f, link ss a e f = true ↔ EdgeRel ss a e f := by
  intro ss a e f
  unfold link EdgeRel
  by_cases hef : e = f
  · subst hef
    simp
  · have hbeq : (e == f) = false := beq_false_of_ne hef
    rw [hbeq]
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true,
      bne_iff_ne, beq_iff_eq, pin_iff]
    constructor
    · rintro ⟨⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩, h6⟩
      exact Or.inr ⟨h1, h3, h2, h4, h5, h6⟩
    · rintro (heq | ⟨h1, h3, h2, h4, h5, h6⟩)
      · exact absurd heq hef
      · exact ⟨⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩, h6⟩

theorem unchangedVisible : ∀ ss a e f, link ss a e f = true →
    Visible ss e.lhs.role → Visible ss e.rhs.role →
    f.lhs.role = e.lhs.role ∧ f.rhs.role = e.rhs.role := by
  intro ss a e f hlink hl hr
  rcases (edgeExact ss a e f).mp hlink with rfl | ⟨_, _, hl', hr', _, _⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨(hl' hl).symm, (hr' hr).symm⟩

theorem noCollapse : ∀ ss a e f, link ss a e f = true → e ≠ f → f.lhs.role ≠ f.rhs.role := by
  intro ss a e f hlink hne
  rcases (edgeExact ss a e f).mp hlink with rfl | ⟨_, _, _, _, hcol, _⟩
  · exact absurd rfl hne
  · exact hcol

theorem noFuture : ∀ ss a e f, link ss a e f = true → e ≠ f →
    Visible ss f.lhs.role ∧ Visible ss f.rhs.role := by
  intro ss a e f hlink hne
  rcases (edgeExact ss a e f).mp hlink with rfl | ⟨hl, hr, _, _, _, _⟩
  · exact absurd rfl hne
  · exact ⟨hl, hr⟩

theorem stillJoins : ∀ ss a e f, link ss a e f = true → e ≠ f →
    f.lhs.role = a ∨ f.rhs.role = a := by
  intro ss a e f hlink hne
  rcases (edgeExact ss a e f).mp hlink with rfl | ⟨_, _, _, _, _, hj⟩
  · exact absurd rfl hne
  · exact hj

theorem uniformIff : ∀ (ps : List (Ref × Ref)),
    uniform ps = true ↔ ∀ a ∈ ps, ∀ b ∈ ps, a.1 = b.1 → a.2 = b.2 := by
  intro ps
  unfold uniform
  simp only [List.all_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq]
  constructor
  · intro h a ha b hb h1
    rcases h a ha b hb with hne | h2
    · exact absurd h1 hne
    · exact h2
  · intro h a ha b hb
    by_cases h1 : a.1 = b.1
    · exact Or.inr (h a ha b hb h1)
    · exact Or.inl h1

end Bridge.Work.Loc
