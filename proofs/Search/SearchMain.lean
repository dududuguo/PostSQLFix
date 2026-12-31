import FrontierLab.Targets
open Lean FrontierLab

structure Row where
  initial : Nat
  prior : List Nat
  fresh : List Nat
  numbers : List Nat
  hard : Nat
  spent : Nat
  deriving FromJson

def checkRow (r : Row) : Bool :=
  let p : Meter.Policy := ⟨5,r.initial,5,none,none⟩
  let l := Meter.limits p r.initial
  let b := Meter.bills r.prior []
  let cs := r.fresh.zip r.numbers
  l.hard == r.hard && r.fresh.length == r.numbers.length &&
    r.prior.all (fun k => b.used k ≤ l.perState) && b.spent ≤ l.hard &&
    match TraceCheck.inspect l b cs with
    | none => false
    | some final => final.spent == r.spent && final.trials == r.fresh.length &&
        (r.prior ++ r.fresh).all fun k => final.used k == (r.prior ++ r.fresh).count k

def diamond (seen : Bool) (limit : Nat) : Json :=
  let m := Diamond.run (Diamond.cfg limit) (if seen then Diamond.refused else Diamond.decline)
  toJson [m.isSome, (Diamond.publishedSQL m).isSome, (m.map fun x => x.aborted).getD true]

def main (args : List String) : IO Unit := do
  let [src,dst] := args | throw (IO.userError "expected input and output")
  let h ← IO.FS.Handle.mk src .read
  let out ← IO.FS.Handle.mk dst .write
  repeat
    let line ← h.getLine
    if line.isEmpty then break
    let json ← IO.ofExcept (Json.parse line)
    let r ← IO.ofExcept (fromJson? (α := Row) json)
    out.putStrLn (toJson (checkRow r)).compress
  for seen in [false,true] do
    for k in [:9] do
      out.putStrLn (diamond seen k).compress
