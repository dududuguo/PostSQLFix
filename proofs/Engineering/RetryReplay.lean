import Retry
open Lean
structure Input where
  seen : List Nat
  xs : List Nat
  limit : Nat
  deriving FromJson

def main (args : List String) : IO Unit := do
  let [src,dst] := args | throw (IO.userError "expected input and output")
  let input ← IO.FS.Handle.mk src .read
  let output ← IO.FS.Handle.mk dst .write
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let json ← IO.ofExcept (Json.parse line)
    let row ← IO.ofExcept (fromJson? (α := Input) json)
    output.putStrLn (toJson (PromptRetry.menu row.limit row.seen row.xs)).compress
