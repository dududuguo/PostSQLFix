import Bridge.Rewrite
import Lean
set_option autoImplicit false
open Lean Bridge PostSQLFix

structure Input where
  db : Catalog
  gs : Grants
  q : Query
  t : Query
  history : List Bridge.Key
  status : String
  deriving FromJson

def runOne (x : Input) : Json :=
  let q := x.q
  let t := x.t
  let s : Run := ⟨q,x.history⟩
  let result := match x.status with
    | "rows" => Status.rows
    | "empty" => Status.empty
    | "error" => Status.error
    | _ => Status.untested
  let decision := gate (env x.db (fun _ => x.gs)) (embed x.db s) (.candidate t .model)
  let accepted := match decision with
    | .accept _ _ => true
    | .reject _ => false
  let old := faults x.db q
  let new := faults x.db t
  let next := step x.db x.gs s t .model result
  Json.mkObj [
    ("wire",toJson (x.q,x.t,x.gs,x.db)),
    ("rebuild",toJson (rebuild q t == t)),
    ("current",toJson (current x.gs q t)), ("strict",toJson (strict x.db x.gs q t)),
    ("old",toJson old), ("new",toJson new), ("kernel",toJson accepted),
    ("progress",toJson (progress old x.history new)),
    ("step",toJson next.isSome), ("history",toJson (next.getD s).history)]

def main (args : List String) : IO Unit := do
  let [src,dst] := args | throw (IO.userError "input.jsonl output.jsonl")
  let input ← IO.FS.Handle.mk src .read
  let output ← IO.FS.Handle.mk dst .write
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let x ← IO.ofExcept (Json.parse line >>= fromJson? (α := Input))
    output.putStrLn (runOne x).compress
