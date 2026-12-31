import Submission
import Lean
set_option autoImplicit false
open Suite Lean

structure Item where
  family : Nat
  reads : List (Addr × Cell)
  writes : Script
  deriving FromJson

def decodeOp (x : Item) : Op := ⟨.other x.family,x.reads,x.writes⟩
def readImage (xs : List (Addr × Cell)) : Image :=
  fun p => ((xs.find? fun x => x.1 == p).map Prod.snd).getD none

structure Sample where
  source : List (Addr × Cell)
  draft : List (Addr × Cell)
  changes : Script
  book : List Item
  ops : List Item
  deriving FromJson

def evaluate (x : Sample) : Json :=
  let s := readImage x.source
  let t := readImage x.draft
  let b := x.book.map decodeOp
  let ops := x.ops.map decodeOp
  let touched := ((x.source.map Prod.fst) ++ (x.draft.map Prod.fst) ++
      slots x.changes ++ slots (writesOf (b ++ ops))).eraseDups
  let observe := fun (u : Image) => (touched.filter (fun p => (u p).isSome)).map (fun p => (p,u p))
  Json.mkObj [("patch",toJson ((patch s x.changes).map observe)),
    ("net",toJson (delta s t touched)),
    ("assemble",toJson ((assemble s b ops).map observe)),
    ("extract",toJson ((extract s t b).map (fun bs => bs.map (fun op => op.writes))))]

def main (args : List String) : IO Unit := do
  let [src,dst] := args | throw (IO.userError "cases results")
  let input ← IO.FS.Handle.mk src .read
  let output ← IO.FS.Handle.mk dst .write
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let x ← IO.ofExcept (Json.parse line >>= fromJson? (α := Sample))
    output.putStrLn (evaluate x).compress
#print axioms Suite.Solution.all
