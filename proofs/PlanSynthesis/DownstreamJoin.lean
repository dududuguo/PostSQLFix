import Std

namespace DownstreamJoin

-- The source projection adds one cell per row. Codes already represent
-- equivalence classes of the engine's ordinary equality on non-NULL values.
abbrev Cell := Option Nat

def matchesFor (source : List Cell) : Cell → Nat
  | none => 0
  | some k => source.count (some k)

def joined (source : List Cell) (outerJoin : Bool) (input : List Cell) : List Cell :=
  input.flatMap fun k =>
    List.replicate (if outerJoin then max 1 (matchesFor source k)
                    else matchesFor source k) k

theorem projection (rows : List α) (f : α → Cell) :
    (rows.map f).length = rows.length := by simp

theorem leftCriterion (source : List Cell) :
    (∀ input, joined source true input = input) ↔
      (∀ k, source.count (some k) ≤ 1) := by
  constructor
  · intro h k
    have n := congrArg List.length (h [some k])
    simp [joined, matchesFor] at n
    omega
  · intro h input
    induction input with
    | nil => simp [joined]
    | cons a rest ih =>
      have one : max 1 (matchesFor source a) = 1 := by
        cases a with
        | none => rfl
        | some k =>
          have le := h k
          simp only [matchesFor]
          omega
      simp [joined] at ih
      simp [joined,one,ih]

-- Ordinary equality rejects an unmatched key, including NULL.
theorem innerSingleton (source : List Cell) (a : Cell) :
    joined source false [a] = [a] ↔ matchesFor source a = 1 := by
  constructor
  · intro h
    simpa [joined] using congrArg List.length h
  · intro h
    simp [joined,h]

theorem nullAndUnmatched (source : List Cell) :
    joined source false [none] = [] ∧ joined source true [none] = [none] := by
  simp [joined,matchesFor]

theorem fullCoverageCanMultiply :
    let base := [1,2]
    let source := base.map (fun _ => some 7)
    source.length = base.length ∧ none ∉ source ∧
      joined source false [some 7] = [some 7,some 7] ∧
      joined source true [some 7] = [some 7,some 7] := by decide

theorem equalLengthCanHideLoss :
    let input := [some 7,some 8]
    let output := joined [some 7,some 7] false input
    output.length = input.length ∧ output ≠ input := by decide

#print axioms projection
#print axioms leftCriterion
#print axioms innerSingleton
#print axioms nullAndUnmatched
#print axioms fullCoverageCanMultiply
#print axioms equalLengthCanHideLoss
end DownstreamJoin
