import Suite.Splice
import Lean
set_option autoImplicit false
open Suite Lean

structure CaseRow where
  label : String
  packet : Request
  deriving FromJson

def getTree (xs : List Mark) : Except String Tree := do
  let some (t,[]) := parseTree xs.length xs | throw "invalid binary encoding"
  unless encode t == xs do throw "roundtrip mismatch"
  return t
def verifyTrees (row : CaseRow) (j : Json) : Except String Nat := do
  let xs ← fromJson? (α := List Mark) (← j.getObjVal? "before")
  let ys ← fromJson? (α := List Mark) (← j.getObjVal? "after")
  let a ← getTree xs
  let b ← getTree ys
  for l in row.packet.links do
    unless image a l.leftAddr == refCell l.old.lhs && image a l.rightAddr == refCell l.old.rhs &&
           image b l.leftAddr == refCell l.next.lhs && image b l.rightAddr == refCell l.next.rhs do
      throw "ON site does not address the declared column"
  let script ← fromJson? (α := Script) (← j.getObjVal? "script")
  unless matchesTree a b script do throw "script did not reconstruct candidate"
  let sites ← fromJson? (α := List Addr) (← j.getObjVal? "sites")
  let edits ← fromJson? (α := List EditAt) (← j.getObjVal? "at")
  let old ← fromJson? (α := List Link) (← j.getObjVal? "originalLinks")
  let src : Layout := ⟨row.packet.sources,sites,old⟩
  unless edits.map EditAt.change == row.packet.edits && attest a b src edits row.packet.links do
    throw "incomplete edit coverage or invalid JOIN provenance"
  unless screened a b src edits row.packet.links == (boundary row.packet).isNone do
    throw "mismatched screen"
  return script.length

def traceResult (j : Json) : Except String Json := do
  let label ← fromJson? (α := String) (← j.getObjVal? "label")
  let steps ← fromJson? (α := List (List Mark)) (← j.getObjVal? "trees")
  let some (base::tail) := (steps.mapM getTree).toOption | throw "invalid trace"
  let final := finish base tail
  let edits := net base tail
  unless matchesTree base final edits do throw "net effect does not cover final tree"
  let expected ← fromJson? (α := Script) (← j.getObjVal? "expected")
  unless edits.length == expected.length && edits.all expected.contains do throw "different net script"
  return Json.mkObj [("label",toJson label),("net",toJson edits.length),("steps",toJson tail.length)]

def main (args : List String) : IO Unit := do
  let [src,dst] := args | throw (IO.userError "input.jsonl output.jsonl")
  let h ← IO.FS.Handle.mk src .read
  let o ← IO.FS.Handle.mk dst .write
  repeat
    let line ← h.getLine
    if line.isEmpty then break
    let j ← IO.ofExcept (Json.parse line)
    if (j.getObjVal? "trees").isOk then
      o.putStrLn (← IO.ofExcept (traceResult j)).compress
      continue
    let row ← IO.ofExcept (fromJson? (α := CaseRow) j)
    let verdict := (boundary row.packet).map (fun x => reprStr x) |>.getD "ok"
    let changes ← if (j.getObjVal? "before").isOk then
        IO.ofExcept ((verifyTrees row j).mapError (fun msg => row.label ++ ": " ++ msg))
      else pure 0
    o.putStrLn (Json.mkObj [("label",toJson row.label),("reason",toJson verdict),
      ("writes",toJson changes),("emptyBook",toJson (extended 0 [] row.packet))]).compress
