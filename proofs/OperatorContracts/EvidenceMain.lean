import Evidence.Ceiling
open Lean

structure Row where
  label : String
  packet : Suite.Request
  groups : List (List Evidence.Binding.Use)
  deriving FromJson
structure Probe where
  a : List (Option Nat)
  b : List (Option Nat)
  k : List (Option Nat)
  deriving FromJson

def evaluateRow (row : Row) : Json :=
  let q := row.packet
  let bad := q.links.filter fun l => (Suite.edgeVeto l).isSome
  Json.mkObj [
    ("label",toJson row.label),
    ("ordinary",toJson (Suite.extended 0 [] q)),
    ("possible",toJson (Evidence.Ceiling.possible 0 [q])),
    ("edges",toJson (Evidence.Ceiling.possible 0 [{q with edits := []}])),
    ("count",toJson (Evidence.Ceiling.needs 0 [q]).length),
    ("paired",toJson (bad.any fun l => (Evidence.Auth.orient l).isNone)),
    ("owners",toJson (row.groups.map Evidence.Binding.propose))]

def probe (p : Probe) : Json :=
  let ls := p.a.zip p.b
  let h := Evidence.Index.supported p.k id
  let a : Suite.Bag.Pred (Option Nat × Option Nat) (Option Nat) := Evidence.Index.eqOn Prod.fst id
  let b : Suite.Bag.Pred (Option Nat × Option Nat) (Option Nat) := Evidence.Index.eqOn Prod.snd id
  let matched := ls.any fun l => p.k.any fun r => Suite.Bag.keep (a l r)
  Json.arr #[toJson (Evidence.Index.fast ls h Prod.fst Prod.snd),
    toJson (Suite.Bag.same a b ls p.k && matched),
    toJson (Suite.Bag.run true a ls p.k).length, toJson (Suite.Bag.run true b ls p.k).length]

def main (args : List String) : IO Unit := do
  let [src,dst] := args | throw (IO.userError "supply input and output")
  let h ← IO.FS.Handle.mk src .read
  let o ← IO.FS.Handle.mk dst .write
  repeat
    let line ← h.getLine
    if line.isEmpty then break
    let j ← IO.ofExcept (Json.parse line)
    if (j.getObjVal? "packet").isOk then
      o.putStrLn (evaluateRow (← IO.ofExcept (fromJson? j))).compress
    else
      o.putStrLn (probe (← IO.ofExcept (fromJson? j))).compress
