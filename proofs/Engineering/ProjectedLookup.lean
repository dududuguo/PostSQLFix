import Std
namespace ProjectedLookup

-- Fix a source row. Its matching right rows are projected to the value
-- and any independent label used for corroboration. Codes are equivalence
-- classes under the comparison of the profiled MySQL snapshot.
abbrev Cell := Option Nat
abbrev Projected := Cell × Cell

def agrees (xs : List Projected) : Prop :=
  ∀ a ∈ xs, ∀ b ∈ xs, a = b

theorem distinctKey (xs : List Projected) :
    xs.eraseDups.length ≤ 1 ↔ agrees xs := by
  constructor
  · intro h a ha b hb
    have a' : a ∈ xs.eraseDups := by simpa using ha
    have b' : b ∈ xs.eraseDups := by simpa using hb
    generalize xs.eraseDups = ys at *
    cases ys with
    | nil => contradiction
    | cons x rest =>
      cases rest with
      | nil => simp at a' b'; exact a'.trans b'.symm
      | cons => simp at h
  · intro h
    cases xs with
    | nil => simp
    | cons a tail =>
      have empty : (tail.filter fun b => !(b == a)) = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro x hx
        obtain ⟨hm,ne⟩ := List.mem_filter.mp hx
        have eq := h x (.tail _ hm) a (by simp)
        simp [eq] at ne
      simp [List.eraseDups_cons,empty]

-- NULL is retained by DISTINCT. A NULL and a known value for the same
-- matched key are a conflict, just like two different non-NULL values.
theorem nullConflict (v : Nat) (label : Cell) :
    ¬agrees [(none,label),(some v,label)] := by
  intro h
  have e := h (none,label) (by simp) (some v,label) (by simp)
  simp at e

def sqlEq (a b : Cell) : Bool :=
  match a,b with
  | some x, some y => x == y
  | _,_ => false

def lookup (xs : List Projected) : Cell :=
  match xs.eraseDups with
  | [v] => v.1
  | _ => none

theorem positiveFilter (xs : List Projected) (v : Cell) (ok : agrees xs) :
    sqlEq (lookup xs) v = true ↔ ∃ r ∈ xs, sqlEq r.1 v = true := by
  have bound := (distinctKey xs).mpr ok
  have eq : (∃ r ∈ xs, sqlEq r.1 v = true) ↔
      (∃ r ∈ xs.eraseDups, sqlEq r.1 v = true) := by simp
  rw [eq]
  unfold lookup
  cases e : xs.eraseDups with
  | nil => simp [sqlEq]
  | cons head tail =>
    cases tail with
    | nil => simp
    | cons => simp [e] at bound

theorem exactRead (xs : List Projected) (ok : agrees xs) (r : Projected) (h : r ∈ xs) :
    lookup xs = r.1 := by
  have bound := (distinctKey xs).mpr ok
  have present : r ∈ xs.eraseDups := by simpa using h
  unfold lookup
  generalize xs.eraseDups = ys at *
  cases ys with
  | nil => contradiction
  | cons a tail =>
    cases tail with
    | nil => simp at present; simp [present]
    | cons => simp at bound

theorem duplicateCopies :
    lookup [(some 1,none),(some 1,none)] = some 1 ∧
    lookup [] = none ∧ sqlEq (lookup []) none = false := by decide

#print axioms distinctKey
#print axioms nullConflict
#print axioms positiveFilter
#print axioms exactRead
#print axioms duplicateCopies
end ProjectedLookup
