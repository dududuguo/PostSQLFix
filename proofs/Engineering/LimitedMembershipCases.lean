import LimitedMembership

open LimitedMembership

private def emitTruth : Truth → String
  | .no => "0"
  | .yes => "1"
  | .unknown => "NULL"

def main : IO Unit := do
  let values : List (Option Nat) := [none, some 0, some 1, some 1, some 3]
  for skip in [0:7] do
    for size in [0:7] do
      for probe in [none, some 0, some 1, some 2, some 3] do
        let v := evalIn (· == ·) probe (exposed values skip size)
        let key := (probe.map toString).getD "NULL"
        IO.println s!"{skip} {size} {key} {emitTruth v} {emitTruth v.neg}"
