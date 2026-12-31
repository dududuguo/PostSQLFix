import Tests
import Compact
set_option autoImplicit false
namespace MC
structure Suite where
  name : String
  search : Nat → Report
  rerun : List String → Except String Replay
  expected : Option (Nat × String)

def pack {S A : Type} [DecidableEq S] (m : Model S A)
    (expected : Option (Nat × String) := none) : Suite :=
  ⟨m.name,explore m,replay m,expected⟩

def base : List Suite := pack (Plans.model .none) :: pack Compact.model ::
  [Binding.Mode.rows,.empty,.failure,.retry,.swapped,.originalOK,.staleSnapshot].map
    (fun mode => pack (Binding.model mode))
def mutants : List Suite :=
  [pack (Plans.model .pool) (some (1,"write outside")),
   pack (Plans.model .forget) (some (3,"earlier postcondition")),
   pack (Plans.model .mint) (some (3,"permission minted")),
   pack (Plans.model .filter) (some (1,"write outside")),
   pack (Binding.model .rows .forget) (some (2,"history /")),
   pack (Binding.model .rows .unmetered) (some (6,"stop /")),
   pack (Binding.model .swapped .echo) (some (1,"receipt /")),
   pack (Binding.model .rows .trust) (some (1,"evidence /"))]

def printPath (s : Suite) (r : Replay) : IO Unit := do
  for line in r.lines do IO.println line
  if let some f := r.failure then
    IO.println s!"  {f.reason}"
    IO.println s!"  ./run.ps1 -Model {s.name} -Replay '{String.intercalate "," f.path}'"

def check (s : Suite) (depth : Nat) (control : Bool) : IO Bool := do
  let r := s.search depth
  IO.println ((if control then "MUTATION " else "") ++ summary s.name r)
  match r.failure with
  | some f =>
    match s.rerun f.path with
    | .error msg => IO.println msg; return false
    | .ok result =>
      printPath s result
      if result.failure != some f then
        IO.println "Counterexample did not replay exactly"
        return false
      if control then
        if let some (length,why) := s.expected then
          return length == f.path.length && f.reason.startsWith why
      return false
  | none =>
    if control && s.expected.isSome then IO.println "Mutation survived"; return false
    return true

def cli (args : List String) : IO UInt32 := do
  let suites := base ++ mutants
  match args with
  | ["list"] =>
    for s in suites do IO.println (s.name ++ if s.expected.isSome then " (mutation)" else "")
    return 0
  | ["replay",name,path] =>
    let some s := suites.find? (·.name == name) | IO.println "Unknown model"; return 2
    match s.rerun (path.splitOn ",") with
    | .error msg => IO.println msg; return 2
    | .ok r => printPath s r; return if r.failure.isSome then 1 else 0
  | ["check",name,limit] =>
    let some depth := limit.toNat? | IO.println "Invalid depth"; return 2
    let selected := if name == "all" then base else if name == "mutations" then mutants
      else suites.filter (·.name == name)
    if selected.isEmpty then IO.println "Unknown model"; return 2
    let mut ok := true
    for s in selected do
      let pass ← check s depth (name == "mutations")
      if !pass then ok := false
    if name == "mutations" && ok then IO.println "All mutations detected at the expected depths and replayed."
    return if ok then 0 else 1
  | _ => IO.println "list | check MODEL DEPTH | replay MODEL ACTION,ACTION,..."; return 2
end MC

def main (args : List String) : IO UInt32 := MC.cli args
