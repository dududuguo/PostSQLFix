import Menu
open Lean

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected packets")
  let input ← IO.FS.Handle.mk path .read
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let json ← IO.ofExcept (Json.parse line)
    let option ← IO.ofExcept (fromJson? (α := PromptMenu.OptionEdit) json)
    IO.println (PromptMenu.passes option)
