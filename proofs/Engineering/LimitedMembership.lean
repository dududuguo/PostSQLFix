import Std

/- BEAVER MySQL. Model only a one-column, ordered relation evaluated at a
   fixed outer binding and snapshot. The engine supplies the ordered input
   and the comparison (including collation). We do not claim a particular
   tie break, a database semantics for invalid SQL, or correctness of parsing. -/
namespace LimitedMembership

inductive Truth | yes | no | unknown
  deriving DecidableEq, Repr

def Truth.neg : Truth → Truth
  | .yes => .no
  | .no => .yes
  | .unknown => .unknown

variable {α : Type}

/-- Independent witness specification. Missing pairs and unequal pairs
    are distinguished even when the probe is NULL and the input is empty. -/
def positive (eq : α → α → Bool) (x y : Option α) : Prop :=
  ∃ a b, x = some a ∧ y = some b ∧ eq a b = true

def different (eq : α → α → Bool) (x y : Option α) : Prop :=
  ∃ a b, x = some a ∧ y = some b ∧ eq a b = false

def Spec (eq : α → α → Bool) (probe : Option α) (xs : List (Option α))
    (v : Truth) : Prop :=
  (v = .yes ↔ ∃ y ∈ xs, positive eq probe y) ∧
  (v = .no ↔ ∀ y ∈ xs, different eq probe y)

def cmp (eq : α → α → Bool) : Option α → Option α → Truth
  | some a, some b => if eq a b then .yes else .no
  | _, _ => .unknown

def combine : Truth → Truth → Truth
  | .yes, _ | _, .yes => .yes
  | .no, .no => .no
  | _, _ => .unknown

def evalIn (eq : α → α → Bool) (x : Option α) (xs : List (Option α)) : Truth :=
  xs.foldr (fun y z => combine (cmp eq x y) z) .no

theorem cmpLaw (eq : α → α → Bool) (x y : Option α) :
    (cmp eq x y = .yes ↔ positive eq x y) ∧
    (cmp eq x y = .no ↔ different eq x y) := by
  cases x <;> cases y <;> simp [cmp, positive, different]

theorem combineLaw (x y : Truth) :
    (combine x y = .yes ↔ x = .yes ∨ y = .yes) ∧
    (combine x y = .no ↔ x = .no ∧ y = .no) := by
  cases x <;> cases y <;> simp [combine]

theorem witnessLaw (eq : α → α → Bool) (x : Option α) (xs : List (Option α)) :
    Spec eq x xs (evalIn eq x xs) := by
  induction xs with
  | nil => simp [evalIn, Spec]
  | cons y ys ih =>
    have ev : evalIn eq x (y::ys) = combine (cmp eq x y) (evalIn eq x ys) := rfl
    simp only [Spec, ev, (combineLaw _ _).1, (combineLaw _ _).2, (cmpLaw _ _ _).1,
               (cmpLaw _ _ _).2, ih.1, ih.2]
    simp

theorem unique (eq : α → α → Bool) (x : Option α) (xs : List (Option α))
    (v w : Truth) (a : Spec eq x xs v) (b : Spec eq x xs w) : v = w := by
  have h := a.1.trans b.1.symm
  have k := a.2.trans b.2.symm
  cases v <;> cases w <;> simp_all

/-- Materialize OFFSET and LIMIT before the outer SELECT *. -/
structure One (α : Type) where
  value : Option α

def materialize (xs : List (Option α)) : Nat → Nat → List (One α)
  | 0, n => (xs.take n).map One.mk
  | k+1, n =>
    match xs with
    | [] => []
    | _::tail => materialize tail k n

def exposed (xs : List (Option α)) (skip count : Nat) : List (Option α) :=
  (materialize xs skip count).map One.value

theorem orderedSlice (xs : List (Option α)) (skip count : Nat) :
    exposed xs skip count = (xs.drop skip).take count := by
  induction skip generalizing xs with
  | zero => simp [exposed, materialize, Function.comp_def]
  | succ k ih =>
    cases xs with
    | nil => simp [exposed, materialize]
    | cons x xs => exact ih xs

theorem inExact (eq : α → α → Bool) (x : Option α) (xs : List (Option α))
    (skip count : Nat) :
    Spec eq x ((xs.drop skip).take count) (evalIn eq x (exposed xs skip count)) := by
  rw [orderedSlice]
  exact witnessLaw _ _ _

theorem notInExact (eq : α → α → Bool) (x : Option α) (xs : List (Option α))
    (skip count : Nat) :
    ((evalIn eq x (exposed xs skip count)).neg = .yes ↔
      ∀ y ∈ (xs.drop skip).take count, different eq x y) ∧
    ((evalIn eq x (exposed xs skip count)).neg = .no ↔
      ∃ y ∈ (xs.drop skip).take count, positive eq x y) := by
  have t := inExact eq x xs skip count
  rw [← t.2, ← t.1]
  cases evalIn eq x (exposed xs skip count) <;> simp [Truth.neg]

/-- Only read outer bindings are relevant. A fresh spelling must compare
    unequal after the dialect's normalization. -/
def extend (ρ : String → Option α) (alias : String) (r : Option α) (k : String) :=
  if k = alias then r else ρ k

theorem correlation (src : List String) (alias : String) (ρ : String → Option α)
    (r : Option α) (rows : List (Option α) → List (Option α)) (skip count : Nat)
    (fresh : alias ∉ src) :
    exposed (rows (src.map (extend ρ alias r))) skip count =
      ((rows (src.map ρ)).drop skip).take count := by
  have h : src.map (extend ρ alias r) = src.map ρ := by
    apply List.map_congr_left
    intro k hk
    have hne : k ≠ alias := by rintro rfl; exact fresh hk
    simp [extend,hne]
  rw [h,orderedSlice]

#guard evalIn (· == ·) (none : Option Nat) [] == .no
#guard (evalIn (· == ·) (some 0) (exposed [none,some 2,some 2] 0 3)).neg == .unknown
#guard evalIn (· == ·) (some 2) (exposed [none,some 2,some 2] 0 2) == .yes
#guard exposed [some 0,some 2,some 2,none] 1 3 == [some 2,some 2,none]

#print axioms cmpLaw
#print axioms combineLaw
#print axioms witnessLaw
#print axioms unique
#print axioms orderedSlice
#print axioms inExact
#print axioms notInExact
#print axioms correlation
end LimitedMembership
