import Std
namespace FieldBallot

-- A post-resolution model. The catalog maps physical roles to unique
-- positions within each owner. A reader may be a correlated subquery.
structure Slot where
  owner : Nat
  table : Nat
  position : Nat
  column : Nat
  deriving DecidableEq

inductive Site where
  | onKey | rowFilter | groupKey | having | projection | ordering | other
  deriving DecidableEq

structure Use where
  reader : Nat
  origin : Option Slot
  site : Site
  deriving DecidableEq

def picked (s : Slot) (xs : List Use) : List Use :=
  xs.filter fun u => decide (u.origin = some s)

theorem pickedExact (s : Slot) (xs : List Use) (u : Use) :
    u ∈ picked s xs ↔ u ∈ xs ∧ u.origin = some s := by
  simp [picked]

theorem correlated (s : Slot) (r : Nat) (t : Site) (xs : List Use) :
    picked s (⟨r, some s, t⟩ :: xs) = ⟨r, some s, t⟩ :: picked s xs := by
  simp [picked]

theorem noShadow (s t : Slot) (r : Nat) (c : Site) (xs : List Use)
    (diff : t.owner ≠ s.owner ∨ t.position ≠ s.position ∨ t.table ≠ s.table ∨
            t.column ≠ s.column) :
    picked s (⟨r,some t,c⟩ :: xs) = picked s xs := by
  have ne : t ≠ s := by intro h; subst t; simp at diff
  simp [picked,ne]

theorem unresolved (s : Slot) (r : Nat) (c : Site) (xs : List Use) :
    picked s (⟨r,none,c⟩ :: xs) = picked s xs := by simp [picked]

def covered (slots : List Slot) (xs : List Use) (onFlag : Bool) : Prop :=
  (∀ s ∈ slots, picked s xs ≠ []) ∧
  (onFlag = true ↔ ∃ s ∈ slots, ∃ u ∈ picked s xs, u.site = .onKey)

theorem hasWitness (slots : List Slot) (xs : List Use) (b : Bool)
    (ok : covered slots xs b) (s : Slot) (hs : s ∈ slots) :
    ∃ u ∈ xs, u.origin = some s := by
  obtain ⟨u,hu⟩ := List.exists_mem_of_ne_nil _ (ok.1 s hs)
  exact ⟨u,(pickedExact s xs u).mp hu⟩

theorem onWitness (slots : List Slot) (xs : List Use) (b : Bool)
    (ok : covered slots xs b) :
    b = true ↔ ∃ s ∈ slots, ∃ u ∈ xs, u.origin = some s ∧ u.site = .onKey := by
  rw [ok.2]
  simp only [pickedExact, and_assoc]

-- An inverted label in the experiment must be decoded by meaning.
-- Neither a missing label nor a disagreement counts as stable approval.
def decode (inverted : Bool) (vote : Option Bool) :=
  vote.map fun v => xor v inverted

def stable (a b : Option Bool) :=
  decode false a = some true ∧ decode true b = some true

theorem complement (v : Bool) : decode true (some (!v)) = decode false (some v) := by
  cases v <;> rfl

theorem stableExact (a b : Option Bool) :
    stable a b ↔ a = some true ∧ b = some false := by
  cases a with
  | none => simp [stable,decode]
  | some x =>
    cases b with
    | none => simp [stable,decode]
    | some y => cases x <;> cases y <;> simp [stable,decode]

theorem fixedDigit (a : Option Bool) : ¬ stable a a := by
  rintro h
  obtain ⟨h₁,h₂⟩ := (stableExact a a).mp h
  simp [h₁] at h₂

#print axioms pickedExact
#print axioms correlated
#print axioms noShadow
#print axioms unresolved
#print axioms hasWitness
#print axioms onWitness
#print axioms complement
#print axioms stableExact
#print axioms fixedDigit
end FieldBallot
