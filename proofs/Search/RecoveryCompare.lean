import Recovery
open Recovery Lean
structure Row where
  perState : Nat
  hard : Nat
  extra : Nat
  prior : List Nat
  visits : List Nat
  deriving FromJson

def simulate (r : Row) : List Bool :=
  let lim : Limits := ⟨r.perState,r.hard,r.extra⟩
  let start : Bills := ⟨r.prior.length, fun j => r.prior.count j,0⟩
  ((r.visits.foldl (fun state k =>
      match debit lim state.1 k with
      | none => (state.1, false::state.2)
      | some b => (b,true::state.2)) (start,[])).2).reverse

def main (args : List String) : IO Unit := do
  let [src,dst] := args | throw (IO.userError "input and output required")
  let h ← IO.FS.Handle.mk src .read
  let out ← IO.FS.Handle.mk dst .write
  repeat
    let line ← h.getLine
    if line.isEmpty then break
    let json ← IO.ofExcept (Json.parse line)
    let r ← IO.ofExcept (fromJson? (α := Row) json)
    out.putStrLn (toJson (simulate r)).compress
