import Std
namespace ScopedGrouping

-- A grouping key is resolved to a source role inside its owner SELECT.
-- Syntax outside its GROUP BY is protected by the Python AST reconstruction.
abbrev Key := Nat × String
structure Block where
  body : String
  keys : List Key
  deriving DecidableEq

def propose (b : Block) (sites : List Key) :=
  { b with keys := b.keys ++ (sites.filter fun k => !b.keys.contains k).eraseDups }

def applyAt (qs : Nat → Block) (owner : Nat) (sites : List Key) (i : Nat) :=
  if owner = i then propose (qs i) sites else qs i

theorem elsewhere (qs : Nat → Block) (owner i : Nat) (xs : List Key) (h : owner ≠ i) :
    applyAt qs owner xs i = qs i := by simp [applyAt,h]

theorem frame (qs : Nat → Block) (owner i : Nat) (xs : List Key) :
    (applyAt qs owner xs i).body = (qs i).body := by
  unfold applyAt
  split <;> rfl

theorem keepPrefix (b : Block) (xs : List Key) :
    ∃ suffix, (propose b xs).keys = b.keys ++ suffix := by exact ⟨_,rfl⟩

-- Independent of the number and order of the new grouping expressions.
def together {Row Value : Type} (read : Row → Key → Value)
    (keys : List Key) (a b : Row) := ∀ k ∈ keys, read a k = read b k

theorem refinement {Row Value : Type} (read : Row → Key → Value)
    (old : Block) (sites : List Key) (a b : Row)
    (h : together read (propose old sites).keys a b) :
    together read old.keys a b := by
  intro k hk
  exact h k (List.mem_append_left _ hk)

-- Splits are possible: keys may not be appended without choosing the grain.
theorem splitExample :
    together (fun (r : Nat) (_ : Key) => r) [] 0 1 ∧
    ¬ together (fun (r : Nat) (_ : Key) => r)
        (propose ⟨"",[]⟩ [(0,"x")]).keys 0 1 := by
  constructor
  · simp [together]
  · intro h
    exact Nat.zero_ne_one (h (0,"x") (by decide))

structure Evidence where
  ownerKnown : Bool
  codeMatches : Bool
  current : Bool
  chosen : Bool
  hasBudget : Bool
  noPriorPlan : Bool
  exactEdit : Bool
  ledger : Bool
  clean : Bool
  executed : Bool

def allow (e : Evidence) :=
  e.ownerKnown && e.codeMatches && e.current && e.chosen && e.hasBudget &&
  e.noPriorPlan && e.exactEdit && e.ledger && e.clean && e.executed

theorem gate (e : Evidence) :
    allow e ↔ e.ownerKnown ∧ e.codeMatches ∧ e.current ∧ e.chosen ∧ e.hasBudget ∧
    e.noPriorPlan ∧ e.exactEdit ∧ e.ledger ∧ e.clean ∧ e.executed := by
  simp [allow, and_assoc]

#print axioms elsewhere
#print axioms frame
#print axioms keepPrefix
#print axioms refinement
#print axioms splitExample
#print axioms gate

-- New window inputs can appear once an implicit group becomes explicit.
theorem secondPass {Row Value : Type} (read : Row → Key → Value)
    (old : Block) (first second : List Key) (a b : Row)
    (h : together read (propose (propose old first) second).keys a b) :
    together read old.keys a b :=
  refinement read old first a b (refinement read (propose old first) second a b h)

theorem keyAuthority (old : Block) (xs : List Key) (k : Key)
    (h : k ∈ (propose old xs).keys) : k ∈ old.keys ∨ k ∈ xs := by
  rcases List.mem_append.mp h with a | b
  · exact Or.inl a
  · exact Or.inr (List.mem_filter.mp (List.mem_eraseDups.mp b)).1

#print axioms secondPass
#print axioms keyAuthority
end ScopedGrouping

namespace RelatedRead
-- For a positive predicate in WHERE or ON, witnesses restrict the bag of
-- original rows or pairs. Multiple matches cannot multiply an occurrence.
variable {R W : Type}
def keep (link test : R → W → Bool) (ws : List W) (rs : List R) :=
  rs.filter fun r => ws.any fun w => link r w && test r w

theorem noFanout (link test : R → W → Bool) (ws : List W) (rs : List R) :
    (keep link test ws rs).Sublist rs := List.filter_sublist

theorem sameWitness (link test : R → W → Bool) (ws : List W) (rs : List R) (r : R) :
    r ∈ keep link test ws rs ↔ r ∈ rs ∧ ∃ w ∈ ws, link r w ∧ test r w := by
  simp [keep,List.any_eq_true]

theorem moreCopies (link test : R → W → Bool) (ws : List W) (rs : List R) :
    keep link test (ws ++ ws) rs = keep link test ws rs := by
  simp [keep,List.any_append]

theorem positiveContext (link test : R → W → Bool) (ws : List W) (rs : List R)
    (rest : R → Bool) :
    (keep link test ws rs).filter rest =
      rs.filter (fun r => rest r && ws.any fun w => link r w && test r w) := by
  simp [keep, List.filter_filter]

#print axioms noFanout
#print axioms sameWitness
#print axioms moreCopies
#print axioms positiveContext
end RelatedRead
