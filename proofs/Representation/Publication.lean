import Bridge.Checker
import Lean
open Lean Bridge
set_option autoImplicit false

structure Request where
  original : String
  requested : String
  executor : Nat
  loopExecutor : Nat
  firstSql : String
  lastSql : String
  active : List Bridge.Key
  initialFailure : Bool
  receipt : Bool
  origin : String
  verifiedSql : String
  verifiedExecutor : Nat
  status : String
  deriving FromJson

def outcome (q : Request) : String :=
  let p : Publication := ⟨q.original,q.requested,q.executor,q.loopExecutor,
    q.firstSql,q.lastSql,q.active,q.initialFailure⟩
  let s := match q.status with
    | "empty" => Status.empty
    | "rows" => Status.rows
    | _ => Status.error
  let r : Receipt := ⟨q.origin,q.verifiedSql,q.verifiedExecutor,s⟩
  publish p (if q.receipt then some r else none)

def main (args : List String) : IO Unit := do
  let [src,dst] := args | throw (IO.userError "input.jsonl output.jsonl")
  let input ← IO.FS.Handle.mk src .read
  let output ← IO.FS.Handle.mk dst .write
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let x ← IO.ofExcept (Json.parse line >>= fromJson? (α := Request))
    output.putStrLn (outcome x)
