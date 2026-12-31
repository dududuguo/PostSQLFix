import FKBranchTargets
set_option autoImplicit false
namespace PostSQLFix.FKBranch.BareProofs
open PostSQLFix PostSQLFix.FKBranch PostSQLFix.ScopeCTE.Scope

private lemma providers_append (b₁ b₂ : Block) (c : String) :
    providers (b₁ ++ b₂) c = providers b₁ c ++ providers b₂ c := by
  simp only [providers, List.flatMap_append]

private lemma nearest_append_of_ne (c : String) (inner ys : Context) :
    nearest c inner ≠ [] → nearest c (inner ++ ys) = nearest c inner := by
  induction inner with
  | nil =>
    intro h
    exact absurd rfl h
  | cons b bs ih =>
    intro h
    simp only [List.cons_append, nearest] at h ⊢
    cases hp : (providers b c).isEmpty
    · simp only [Bool.false_eq_true, ↓reduceIte]
    · simp only [hp, ↓reduceIte] at h ⊢
      exact ih h

private lemma nearest_append_of_eq (c : String) (inner ys : Context) :
    nearest c inner = [] → nearest c (inner ++ ys) = nearest c ys := by
  induction inner with
  | nil =>
    intro _
    rfl
  | cons b bs ih =>
    intro h
    simp only [List.cons_append, nearest] at h ⊢
    cases hp : (providers b c).isEmpty
    · simp only [hp, Bool.false_eq_true, ↓reduceIte] at h
      simp [h] at hp
    · simp only [hp, ↓reduceIte] at h ⊢
      exact ih h

private lemma nearest_congr_mid (c : String) (inner : Context) (b b' : Block) (outer : Context)
    (h : providers b c = providers b' c) :
    nearest c (inner ++ b :: outer) = nearest c (inner ++ b' :: outer) := by
  induction inner with
  | nil =>
    simp only [List.nil_append, nearest, h]
  | cons x xs ih =>
    simp only [List.cons_append, nearest, ih]

private lemma resolve_append_of_bound (a c : String) (i : Nat) (inner ys : Context) :
    resolve a c inner = .bound i c →
    resolve a c (inner ++ ys) = .bound i c := by
  induction inner with
  | nil =>
    intro h
    simp only [resolve] at h
    cases h
  | cons b bs ih =>
    intro h
    simp only [List.cons_append, resolve] at h ⊢
    cases hhits : hits b a with
    | nil =>
      simp only [hhits] at h ⊢
      exact ih h
    | cons p ps =>
      cases ps with
      | nil =>
        simp only [hhits] at h ⊢
        exact h
      | cons q qs =>
        simp only [hhits] at h ⊢
        exact h

theorem bareLocal : BareLocal := by
  intro inner old added tail outer c h
  rw [nearest_append_of_ne c inner _ h, nearest_append_of_ne c inner _ h]

theorem bareUnaffected : BareUnaffected := by
  intro inner old added tail outer c h
  apply nearest_congr_mid
  simp only [providers_append, h, List.append_nil]

theorem bareCapture : BareCapture := by
  intro inner old added tail outer c i j hinner holdtail hadded houter hne
  have hsplit : providers old c = [] ∧ providers tail c = [] := by
    rw [providers_append, List.append_eq_nil_iff] at holdtail
    exact holdtail
  have h1 : nearest c (inner ++ (old ++ tail) :: outer) = [i] := by
    rw [nearest_append_of_eq c inner _ hinner, nearest, holdtail]
    simp [houter]
  have h2 : nearest c (inner ++ (old ++ added ++ tail) :: outer) = [j] := by
    rw [nearest_append_of_eq c inner _ hinner, nearest]
    simp [providers_append, hsplit.1, hsplit.2, hadded]
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2]
  simp [hne]

theorem innerWins : InnerWins := by
  intro inner b outer a c s i h
  exact resolve_append_of_bound a c i inner (((a, s) :: b) :: outer) h

end PostSQLFix.FKBranch.BareProofs
