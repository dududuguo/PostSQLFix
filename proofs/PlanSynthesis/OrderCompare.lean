import Order
open RepairOrder

def main : IO Unit := do
  for names in [:17] do
    for left in [:17] do
      for right in [:17] do
        let s : Shape := ⟨names,left,right⟩
        IO.println s!"{names} {left} {right} {eligible s} {(pad s).left}"
