import Std
/- A fixed snapshot. Each inner list contains the matching target row
   occurrences for one physical source occurrence under BOTH SQL equalities.
   NULL never matches. Repeated source occurrences are not coalesced. -/
namespace CompositeLookup

def width (n : Nat) := max 1 n
def bagWidth (xs : List Nat) := (xs.map width).sum
def matched (xs : List Nat) := (xs.filter (· > 0)).length
def acceptBag (xs : List Nat) (conflicts : Nat) :=
  decide (0 < matched xs ∧ bagWidth xs = xs.length ∧ conflicts = 0)

theorem floor (xs : List Nat) : xs.length ≤ bagWidth xs := by
  induction xs with
  | nil => simp [bagWidth]
  | cons a xs ih =>
    change xs.length + 1 ≤ width a + bagWidth xs
    unfold width
    omega

theorem exact (xs : List Nat) : bagWidth xs = xs.length ↔ ∀ n ∈ xs, n ≤ 1 := by
  induction xs with
  | nil => simp [bagWidth]
  | cons a xs ih =>
    have h := floor xs
    change width a + bagWidth xs = xs.length + 1 ↔ _
    rw [List.forall_mem_cons, ← ih]
    unfold width
    omega

theorem admission (xs : List Nat) (bad : Nat) :
    acceptBag xs bad = true ↔ 0 < matched xs ∧ (∀ n ∈ xs, n ≤ 1) ∧ bad = 0 := by
  simp [acceptBag, exact]

theorem preserved (xs : List Nat) (bad : Nat) (h : acceptBag xs bad = true)
    (selected : List Nat) (sub : ∀ n ∈ selected, n ∈ xs ∨ n = 0) :
    bagWidth selected = selected.length := by
  apply (exact selected).mpr
  intro n hn
  rcases sub n hn with m | m
  · exact ((admission xs bad).mp h).2.1 n m
  · omega

theorem noConflict (xs : List Nat) (n : Nat) : acceptBag xs (n+1) = false := by
  simp [acceptBag]

def same (a b : Option Nat) := a.isSome && a == b
abbrev Row := Option Nat × Option Nat
def count (k : Row) (rs : List Row) :=
  (rs.filter fun r => same k.1 r.1 && same k.2 r.2).length

theorem nullLeft (b : Option Nat) (rs : List Row) :
    count (none,b) rs = 0 := by simp [count,same]
theorem nullRight (a : Option Nat) (rs : List Row) :
    count (a,none) rs = 0 := by simp [count,same]

theorem losingPart :
    let rs : List Row := [(some 1,some 2),(some 1,some 3),(some 4,some 2)]
    count (some 1,some 2) rs = 1 ∧
    (rs.filter (fun r => same (some 1) r.1)).length = 2 ∧
    (rs.filter (fun r => same (some 2) r.2)).length = 2 := by decide

def eligible (rows joined hits conflicts : Nat) :=
  decide (0 < hits ∧ hits ≤ rows ∧ joined = rows ∧ conflicts = 0)

theorem receipt (xs : List Nat) (n : Nat) :
    eligible xs.length (bagWidth xs) (matched xs) n = acceptBag xs n := by
  have h : matched xs ≤ xs.length := List.length_filter_le _ _
  simp [eligible,acceptBag,h]

def table : List String :=
  (List.range 5).flatMap fun r => (List.range 7).flatMap fun j =>
    (List.range 6).flatMap fun m => (List.range 3).map fun b =>
      s!"{r} {j} {m} {b} {eligible r j m b}"

end CompositeLookup
