import CoveredSource

open CoveredSource

-- A count vector represents two distinct fact keys. Repeating a fact row
-- exercises bag semantics. A third, unreachable key can be duplicated.
def main : IO Unit := do
  for a in [0:3] do
    for b in [0:3] do
      for extra in [0:3] do
        for repeatFirst in [0:3] do
          for repeatSecond in [0:3] do
            for nulls in [0:2] do
              let ns := List.replicate repeatFirst a ++ List.replicate repeatSecond b ++
                List.replicate nulls 0
              IO.println s!"{a} {b} {extra} {repeatFirst} {repeatSecond} {nulls} {full ns}"
