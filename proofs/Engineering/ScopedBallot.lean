import Std
namespace ScopedBallot

structure Stamp where
  sql : Nat
  history : Nat
  snapshot : Nat
  fields : Nat
  attempt : Nat
  deriving DecidableEq

-- Only a 1054 that names one of the active references can witness the
-- alternative. After a commit the cached error is cleared. Re-observe the
-- current SQL without treating the parent error as an error of the child.
inductive Outcome where
 | unknownColumn (site : Nat)
 | success
 | other
 | unavailable
 deriving DecidableEq

def matchesSite (allowed : List Nat) : Outcome → Bool
  | .unknownColumn i => allowed.contains i
  | _ => false

def witness (sites : List Nat) (cached : Option Outcome) (observe : Outcome) :=
  matchesSite sites (cached.getD observe)

theorem refreshed (sites : List Nat) (fresh : Outcome) :
    witness sites none fresh ↔ ∃ i ∈ sites, fresh = .unknownColumn i := by
  cases fresh <;> simp [witness,matchesSite]

theorem wrongCannotOverride (sites : List Nat) (old now : Outcome)
    (bad : matchesSite sites old = false) :
    witness sites (some old) now = false := by simp [witness,bad]

inductive Selection where
 | decline
 | localPlan (i : Nat)
 | extension
 | invalid
 deriving DecidableEq

-- The existing queue is never mutated for display. The extra label is
-- interpreted separately, so it cannot accidentally become a local edit.
def route (n : Nat) (extra : Bool) (vote : Nat) : Selection :=
  if vote = 0 then .decline
  else if vote ≤ n then .localPlan (vote-1)
  else if extra && vote == n+1 then .extension else .invalid

theorem oldLabels (n v : Nat) (h : v ≤ n) : route n true v = route n false v := by
  simp [route,h]

theorem isolated (n v : Nat) (x : Bool) :
    route n x v = .extension ↔ x = true ∧ v = n+1 := by
  unfold route
  grind

theorem regular (n v i : Nat) (x : Bool) (h : route n x v = .localPlan i) :
    i < n ∧ v = i + 1 := by
  unfold route at h
  grind

def issue (base after : Stamp) (n k : Nat) (confirmed clean : Bool) :=
  base == after && base.attempt == 4 && k == 5 && 0 < n && n < 26 && confirmed && clean

def take (base after now : Stamp) (n k vote : Nat) (confirmed clean again : Bool) :=
  issue base after n k confirmed clean &&
  decide (route n true vote = .extension) && base == now && again

theorem sameRound (a b c : Stamp) (n k i : Nat) (f g r : Bool)
    (h : take a b c n k i f g r) :
    a = b ∧ a = c ∧ 0 < n ∧ i = n+1 ∧ i ≤ 26 ∧ a.attempt+1 = k ∧ f ∧ g ∧ r := by
  simp [take,issue,isolated] at h
  grind

theorem differentHistory (a b c : Stamp) (n k i : Nat) (f g r : Bool)
    (h : a.history ≠ c.history) : take a b c n k i f g r = false := by
  have ne : a ≠ c := fun e => h (congrArg Stamp.history e)
  simp [take,ne]

theorem newFailure (xs : List Nat) :
    witness xs none .unavailable = false ∧ witness xs none .success = false := by
  simp [witness,matchesSite]

#print axioms refreshed
#print axioms wrongCannotOverride
#print axioms oldLabels
#print axioms isolated
#print axioms regular
#print axioms sameRound
#print axioms differentHistory
#print axioms newFailure
end ScopedBallot
