import Std

namespace LastBallot

-- Reply zero denotes refusal. Existing letter positions retain their
-- meaning. The last slot combines alternatives into one model request.
def choose {α : Type} (xs : List α) : Nat → Option α
  | 0 => none
  | i+1 => xs[i]?

theorem unchanged {α : Type} (xs : List α) (a : α) (reply : Nat)
    (h : reply ≤ xs.length) : choose (xs ++ [a]) reply = choose xs reply := by
  cases reply with
  | zero => rfl
  | succ n => exact List.getElem?_append_left (by omega)

theorem added {α : Type} (xs : List α) (a : α) :
    choose (xs ++ [a]) (xs.length+1) = some a := by
  simp [choose]

theorem refusal {α : Type} (xs : List α) (a : α) :
    choose (xs ++ [a]) 0 = none := rfl

theorem outside {α : Type} (xs : List α) (a : α) (i : Nat)
    (h : xs.length+1 < i) : choose (xs ++ [a]) i = none := by
  cases i with
  | zero => omega
  | succ i => exact List.getElem?_eq_none (by simp; omega)

structure Offer where
  used : Nat
  maxState : Nat
  pending : Nat
  confirmed : Bool
  clean : Bool
  snapshot : Nat

def optional (s : Offer) :=
  s.used == 4 && s.maxState == 5 && 0 < s.pending && s.pending < 26 && s.confirmed && s.clean
def permits (s : Offer) (reply now : Nat) :=
  optional s && reply == s.pending+1 && s.snapshot == now

theorem exclusive (s : Offer) (i now : Nat) (h : permits s i now) :
    s.used+1 = s.maxState ∧ i ≤ 26 ∧ i = s.pending+1 ∧ s.snapshot = now ∧ s.confirmed ∧ s.clean := by
  simp [permits,optional] at h
  grind

theorem stale (s : Offer) (i now : Nat) (h : s.snapshot ≠ now) :
    permits s i now = false := by simp [permits,h]

#print axioms unchanged
#print axioms added
#print axioms refusal
#print axioms outside
#print axioms exclusive
#print axioms stale
end LastBallot
