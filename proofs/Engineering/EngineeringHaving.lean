import Proofs.ScopeCTE.Scope
import PostSQLFix.Kernel

/-! MySQL visibility fragment for HAVING. Aliases are normalized. Qualified
columns first resolve in the frozen row context. Only direct slots of the
SELECT/GROUP lists expose a row column to a nonaggregate HAVING expression.
Unknown binders and subqueries are left to their own diagnostics. -/
set_option autoImplicit false
namespace EngineeringHaving
open PostSQLFix PostSQLFix.ScopeCTE.Scope

structure Site where
  scope : Context
  table : String
  column : String
  exposed : List (Nat × String)
  outputAlias : Bool := false
  aggregate : Bool := false
  wildcard : Bool := false
  nested : Bool := false

def hidden (s : Site) : Bool :=
  if s.outputAlias || s.aggregate || s.wildcard || s.nested then false
  else match resolve s.table s.column s.scope with
    | .bound i n => !(s.exposed.contains (i,n))
    | _ => false

theorem resolved (s : Site) (h : hidden s = true) :
    ∃ i n, resolve s.table s.column s.scope = .bound i n ∧ (i,n) ∉ s.exposed := by
  unfold hidden at h
  split at h
  · contradiction
  · split at h
    · rename_i i n eq
      exact ⟨i,n,eq,by simpa using h⟩
    · contradiction

theorem roleIsLocal (s : Site) (i : Nat)
    (h : resolve s.table s.column s.scope = .bound i s.column) :
    ∃ inner b outer src, s.scope = inner ++ b :: outer ∧ Silent inner s.table ∧
      hits b s.table = [(s.table,src)] ∧ src.role = i ∧ src.columns.count s.column = 1 :=
  (PostSQLFix.ScopeCTE.Scope.Proofs.exactResolution _ _ _ _).mp h

def row : Block := [("x",⟨0,["a","b"]⟩),("y",⟨1,["a","c"]⟩)]
def useA : Site := ⟨[row.take 1],"x","a",[(0,"b")],false,false,false,false⟩

-- 0 denotes the bad SELECT column and 1 the unexposed HAVING input.
-- The lookup only writes the SELECT reference. A second proposal may
-- not remove the HAVING filter merely because the input remains invalid.
def model : Env Nat Nat Unit Unit where
  analyze q := some (if q == 0 then {0,1} else if q == 1 then {1} else ∅)
  candidateOps q := if q == 0 then {()} else ∅
  enumerate _ _ _ := [{()}]
  planCheck q t _ := q == 0 && t == 1

theorem partialOnly :
    gate model ⟨0,{0,1},∅⟩ (.candidate 1 ()) = .accept {()} ⟨1,{1},{0}⟩ ∧
    gate model ⟨1,{1},{0}⟩ (.candidate 2 ()) = .reject .noPlan := by decide

def cases : List (String × Site) :=
  let direct := {useA with exposed := [(0,"a")]}
  let wildcard := {useA with wildcard := true}
  let outName := {useA with outputAlias := true}
  let joined := " FROM t x JOIN u y ON x.a=y.a HAVING "
  [("SELECT x.b FROM t x HAVING x.a>0",useA),
   ("SELECT x.b FROM t x WHERE x.a=3 HAVING x.a>0",useA),
   ("SELECT x.b FROM t x HAVING a>0",useA),
   ("SELECT x.a AS n FROM t x HAVING x.a>0",direct),
   ("SELECT x.a+1 AS n FROM t x HAVING x.a>0",useA),
   ("SELECT x.b AS a FROM t x HAVING a>0",outName),
   ("SELECT x.b AS a FROM t x HAVING x.a>0",useA),
   ("SELECT x.a AS n FROM t x HAVING n>0",{outName with column := "n"}),
   ("SELECT x.b FROM t x GROUP BY x.a,x.b HAVING x.a>0",direct),
   ("SELECT COUNT(*) FROM t x GROUP BY x.b HAVING x.a>0",useA),
   ("SELECT COUNT(*) FROM t x HAVING MAX(x.a)>0",{useA with aggregate := true}),
   ("SELECT SUM(x.a) FROM t x HAVING x.a>0",useA),
   ("SELECT x.b FROM t x HAVING COALESCE(x.a,0)>0",useA),
   ("SELECT x.b FROM t x HAVING ANY_VALUE(x.a)>0",useA),
   ("SELECT x.b FROM t x HAVING (SELECT x.a)>0",{useA with nested := true}),
   ("SELECT x.* FROM t x HAVING x.a>0",wildcard),
   ("SELECT * FROM t x HAVING x.a>0",wildcard),
   ("SELECT x.b FROM t x HAVING x.a>0 ORDER BY x.a",useA),
   ("SELECT x.a" ++ joined ++ "x.a>0",{direct with scope := [row]}),
   ("SELECT x.a" ++ joined ++ "y.a>0",{direct with scope := [row],table := "y"}),
   ("SELECT y.a" ++ joined ++ "x.a>0",{useA with scope := [row],exposed := [(1,"a")]}),
   ("SELECT y.a" ++ joined ++ "y.a>0",{useA with scope := [row],table := "y",exposed := [(1,"a")]}),
   ("SELECT y.c FROM t x LEFT JOIN u y ON x.a=y.a HAVING x.a>0",
    {useA with scope := [row],exposed := [(1,"c")]})]

#guard hidden useA
#guard !(hidden {useA with table := "absent"})
#guard !(hidden {useA with aggregate := true})
#guard hidden {useA with exposed := [(1,"a")]}

def dump : IO Unit := do
  for (sql,s) in cases do IO.println s!"{(hidden s).toNat}\t{sql}"

end EngineeringHaving
