import Std
set_option autoImplicit false
namespace MC

/-- Each alphabet is finite and deterministic. An external outcome is
    either fixed by a model or represented explicitly in its action. -/
structure Edge (S : Type) where
  next : S
  event : String
  error : Option String := none
structure Model (S A : Type) where
  name : String
  initial : S
  actions : S → List A
  label : A → String
  describe : S → String
  bucket : S → String
  step : S → A → Edge S

structure Failure where
  path : List String
  reason : String
  deriving Repr, DecidableEq
structure Report where
  states : Nat := 1
  edges : Nat := 0
  repeats : Nat := 0
  levels : Nat := 0
  frontier : Nat := 1
  events : Std.HashMap String Nat := {}
  failure : Option Failure := none

variable {S A : Type}
/-- The bucket is only a lookup hint. Even a constant function is safe.
    All visited-state merges require exact structural equality. -/
abbrev Seen (S : Type) := Std.HashMap String (List S)
def remember [DecidableEq S] (m : Model S A) (seen : Seen S) (s : S) : Bool × Seen S :=
  let k := m.bucket s
  let old := seen.getD k []
  if old.contains s then (false,seen) else (true,seen.insert k (s :: old))

def checkedLabels (m : Model S A) (xs : List A) : Bool :=
  let keys := xs.map m.label
  keys.all (fun k => !k.isEmpty && !k.contains ',') && keys.eraseDups.length == xs.length

/-- Queue entries carry reversed action names, never just state fingerprints.
    Inspect the edge BEFORE looking up its destination, including self-loops. -/
def explore [DecidableEq S] (m : Model S A) (depth : Nat) : Report := Id.run do
  let mut seen := (remember m {} m.initial).2
  let mut todo : Array (S × List String) := #[(m.initial,[])]
  let mut r : Report := {}
  for i in [:depth] do
    if todo.isEmpty then break
    let mut next := #[]
    for (s,rev) in todo do
      let xs := m.actions s
      if !checkedLabels m xs then
        return {r with failure := some ⟨rev.reverse,"invalid action alphabet"⟩}
      for a in xs do
        let e := m.step s a
        r := {r with edges := r.edges+1, events := r.events.insert e.event (r.events.getD e.event 0 + 1)}
        if let some why := e.error then
          return {r with levels := i+1, failure := some ⟨(m.label a :: rev).reverse,why⟩}
        let (fresh,more) := remember m seen e.next
        seen := more
        if fresh then
          next := next.push (e.next,m.label a :: rev)
          r := {r with states := r.states+1}
        else
          r := {r with repeats := r.repeats+1}
    todo := next
    r := {r with levels := i+1, frontier := todo.size}
  return r

structure Replay where
  lines : List String
  failure : Option Failure

def replay (m : Model S A) (path : List String) : Except String Replay := do
  let mut s := m.initial
  let mut lines := ["0  " ++ m.describe s]
  let mut used : List String := []
  for k in path do
    let xs := m.actions s
    if !checkedLabels m xs then throw "invalid action alphabet"
    let some a := xs.find? (fun a => m.label a == k)
      | throw s!"unknown action '{k}', legal actions: {String.intercalate "," (xs.map m.label)}"
    let e := m.step s a
    used := k :: used
    lines := lines ++ [s!"{used.length}  {k}  [{e.event}]  {m.describe e.next}"]
    if let some why := e.error then return ⟨lines,some ⟨used.reverse,why⟩⟩
    s := e.next
  return ⟨lines,none⟩

def summary (name : String) (r : Report) : String :=
  let status := if r.failure.isSome then "FAIL" else if r.frontier == 0 then "CLOSED" else "BOUNDED"
  let counts := (r.events.toList.map fun (k,n) => s!"{k}={n}").mergeSort
  s!"{status} {name} depth={r.levels} states={r.states} edges={r.edges} repeats={r.repeats}" ++
    (if r.failure.isSome then "" else s!" frontier={r.frontier}") ++
    "  " ++ String.intercalate " " counts
end MC
