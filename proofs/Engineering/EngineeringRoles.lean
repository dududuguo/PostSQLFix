import Proofs.ScopeCTE.Scope

/-! Grants that depend on the use site rather than its spelling.
An unbound column at an outer role may be fixed locally to that role,
or rebound to a visible alternative in the same outer block. A local
alias in the inner query cannot supply the second kind of witness. -/
set_option autoImplicit false
namespace EngineeringRoles
open PostSQLFix.ScopeCTE.Scope

def outside : Block := [("x",⟨0,["a","b"]⟩),("y",⟨1,["a","c"]⟩)]
def inside (shadow : Bool) : Block := [(if shadow then "y" else "z",⟨2,["c"]⟩)]

def permitted (shadow : Bool) (name col : String) : Bool :=
  match resolve name col [inside shadow,outside] with
  | .bound 0 _ => name == "x"
  | .bound 1 _ => col == "c"
  | _ => false

theorem cannotCapture (shadow : Bool) (a c : String)
    (h : resolve a c [inside shadow,outside] = .bound 2 c) :
    permitted shadow a c = false := by simp [permitted,h]

theorem alternate :
    permitted false "y" "c" = true ∧ permitted true "y" "c" = false ∧
    permitted true "x" "b" = true := by decide

def correlation (shadow : Bool) (use : String) : String :=
  let localName := if shadow then "y" else "z"
  s!"SELECT x.b FROM t x JOIN u y ON x.a=y.a WHERE EXISTS (SELECT {use} FROM w {localName})"

def emit (old current : Bool) (source proposed : String) : IO Unit :=
  IO.println (String.intercalate "\t" [toString old.toNat,toString current.toNat,source,proposed])

def endpoint (left use : String) := s!"SELECT x.b FROM t x JOIN u y ON {left}=y.c WHERE {use}>0"

/-- Replacing both references to x.c must preserve the two roles of the
original equality. The other endpoint y.c would make the test reflexive. -/
def endpointOK (lhs use : String) : Bool :=
  lhs == use && ["x.a","x.b"].contains lhs

theorem distinctPeer (lhs use : String) (ok : endpointOK lhs use = true) :
    lhs = use ∧ lhs ≠ "y.c" := by
  simp [endpointOK] at ok
  rcases ok with ⟨rfl,h|h⟩ <;> simp [h]

def windowOK (suffix : String) := suffix == " OVER ()"

def dump : IO Unit := do
  for shadow in [false,true] do
    for (a,c) in [("x","a"),("x","b"),("y","a"),("y","c"),("z","c")] do
      emit (a == "x") (permitted shadow a c) (correlation shadow "x.c")
        (correlation shadow (a ++ "." ++ c))
  for lhs in ["x.a","x.b","y.c"] do
    for use in ["x.a","x.b","y.c"] do
      emit false (endpointOK lhs use) (endpoint "x.c" "x.c") (endpoint lhs use)
  for suffix in [" OVER ()"," OVER (ORDER BY t.b)"," OVER (PARTITION BY t.b)"] do
    let wrap := fun s => "SELECT 'all',COUNT(t.b),1+AVG(COUNT(t.a))" ++ s ++ " FROM t"
    emit false (windowOK suffix) (wrap "") (wrap suffix)
  for key in ["YEAR(c)","c"] do
    let query := s!"SELECT YEAR(c) AS c FROM t GROUP BY {key}"
    -- Repeating the producing expression and using its output alias
    -- are different operations. A single textual plan cannot edit both.
    emit false (key == "YEAR(c)") query "lookup"

#guard !permitted false "z" "c"
#guard !permitted true "y" "c"
#guard endpointOK "x.b" "x.b"
#guard !(endpointOK "x.b" "x.a")
#guard !(windowOK " OVER (PARTITION BY t.b)")

end EngineeringRoles
