import Lean

/-! First-arm UNION output and unqualified ORDER BY names. Labels are
normalized according to the caller's comparison policy. A renamed, protected
slot keeps its old label via AS. A new collision is not repairable here. -/
set_option autoImplicit false
namespace OrderLabel
abbrev Slots := List (String × String)

def preserve (keys : List String) (p : String × String) : String :=
  if p.1 ∈ keys then p.1 else p.2

def admissible (keys : List String) (xs : Slots) : Bool :=
  xs.all (fun p => decide (p.1 ∈ keys ∨ p.2 ∉ keys))

def mask (k : String) (names : List String) := names.map (· == k)

theorem positions (keys : List String) (xs : Slots) :
    admissible keys xs = true ↔
    ∀ k ∈ keys, mask k (xs.map (preserve keys)) = mask k (xs.map Prod.fst) := by
  induction xs with
  | nil => simp [admissible]
  | cons p xs ih =>
    change ((decide (p.1 ∈ keys ∨ p.2 ∉ keys) && admissible keys xs) = true) ↔ _
    simp only [Bool.and_eq_true,decide_eq_true_eq,ih,mask,List.map_cons,List.cons.injEq]
    constructor
    · rintro ⟨h,hs⟩ k hk
      refine ⟨?_,hs k hk⟩
      unfold preserve
      split
      · rfl
      · have h₁ : p.1 ≠ k := by grind
        have h₂ : p.2 ≠ k := by grind
        exact (beq_eq_false_iff_ne.mpr h₂).trans (beq_eq_false_iff_ne.mpr h₁).symm
    · intro h
      refine ⟨?_, fun k hk => (h k hk).2⟩
      by_cases he : p.1 ∈ keys
      · exact Or.inl he
      · right
        intro hf
        have eq := (h p.2 hf).1
        simp [preserve,he] at eq
        grind

theorem count (keys : List String) (xs : Slots) (k : String) (h : k ∈ keys)
    (pass : admissible keys xs = true) :
    (xs.map (preserve keys)).count k = (xs.map Prod.fst).count k := by
  have he := (positions _ _).mp pass k h
  have fact (ys : List String) : ys.count k = (mask k ys).count true := by
    induction ys with
    | nil => simp [mask]
    | cons a b ih =>
      by_cases eq : a = k
      · subst a; simp_all [mask]
      · simp_all [mask]
  rw [fact,he,← fact]

example : admissible ["label"] [("label","x"),("b","label")] = false := by decide
example : mask "label" ([("label","x"),("b","c")].map (preserve ["label"])) = [true,false] := by decide
#print axioms positions
#print axioms count
end OrderLabel
