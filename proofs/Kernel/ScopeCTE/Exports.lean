import Contracts.Lift

/-! Projection-only CTE chains. Each layer reads the immediately preceding
relation. An export is a direct column reference with a new output name.
Two different aliases may intentionally expose the same input. -/
set_option autoImplicit false
namespace PostSQLFix.ScopeCTE.Exports
open PostSQLFix.Contracts.Lift

abbrev Schema := List (String × Fault)
abbrev Layer := List (String × String) -- output name, input name

def unique {α : Type} (xs : List (String × α)) (a : String) : Option α :=
  match xs.filter (fun p => p.1 == a) with
  | [(_,v)] => some v
  | _ => none

def project (s : Schema) (l : Layer) : Option Schema := do
  if l.isEmpty || (l.map Prod.fst).eraseDups.length != l.length then none
  else l.mapM fun p => do pure (p.1, ← unique s p.2)

def run : Schema → List Layer → Option Schema
  | s, [] => some s
  | s, l :: ls => (project s l).bind fun t => run t ls

/-- Independent backward traversal from the final use site. -/
def trace (name : String) : List Layer → Option String
  | [] => some name
  | l :: ls => (trace name ls).bind (unique l)

def Valid (s : Schema) (l : Layer) : Prop :=
  l ≠ [] ∧ (l.map Prod.fst).Nodup ∧
  ∀ p ∈ l, ∃ f, unique s p.2 = some f

def ExactDomain : Prop := ∀ s l, (project s l).isSome = true ↔ Valid s l

def Interface : Prop := ∀ s l t, project s l = some t →
  t.map Prod.fst = l.map Prod.fst ∧ t.length = l.length ∧
  ∀ name, unique t name = (unique l name).bind (unique s)

def Composition : Prop := ∀ s xs ys,
  run s (xs ++ ys) = (run s xs).bind (fun t => run t ys)

def Lineage : Prop := ∀ s ls t, run s ls = some t →
  ∀ name, unique t name = (trace name ls).bind (unique s)

/-- A reference carried through different layers has the same physical
origin, including the role of a self-join. No injectivity of aliases assumed. -/
def Separation : Prop := ∀ s ls t a b x y,
  run s ls = some t → trace a ls = some x → trace b ls = some y →
  unique s x ≠ unique s y → unique t a ≠ unique t b

def base : Schema := [("src",⟨"orders",.left,"id"⟩),("dst",⟨"orders",.right,"id"⟩)]
def layers : List Layer := [[("a","dst"),("b","src")],[("x","b"),("y","a"),("z","a")]]
def readOut (s : Schema) (ls : List Layer) (name : String) :=
  (run s ls).bind fun t => unique t name

def Examples : Prop :=
  readOut base layers "x" = some ⟨"orders",.left,"id"⟩ ∧
  readOut base layers "y" = some ⟨"orders",.right,"id"⟩ ∧
  readOut base layers "z" = readOut base layers "y" ∧
  readOut base layers "src" = none ∧
  run base [[("x","src"),("x","dst")]] = none ∧
  run base [[("x","src")],[("y","dst")]] = none ∧
  run (base ++ base) [[("x","src")]] = none

def Targets : Prop := ExactDomain ∧ Interface ∧ Composition ∧ Lineage ∧ Separation ∧ Examples
end PostSQLFix.ScopeCTE.Exports
