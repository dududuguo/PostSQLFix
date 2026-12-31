import Names
open Lean Suite NameOrder

structure Row where
  level : Suite.Level
  old : String
  uses : List Use
  deriving FromJson

def main (args : List String) : IO Unit := do
  let [src,dst] := args | throw (IO.userError "input and output required")
  let h ← IO.FS.Handle.mk src .read
  let out ← IO.FS.Handle.mk dst .write
  repeat
    let line ← h.getLine
    if line.isEmpty then break
    let j ← IO.ofExcept (Json.parse line)
    let r ← IO.ofExcept (fromJson? (α := Row) j)
    out.putStrLn (toJson ((plan r.level r.old r.uses).map Source.role)).compress
