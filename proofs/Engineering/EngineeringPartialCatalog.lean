import PostSQLFix.Kernel

/-!
Engineering baseline: output/beaver/engineering-before-catalog.zip. With missing
tables, gamma.validate skipped _validate_columns even for a qualified
reference to a different, known physical source. Frame permissions require
a separate table repair before any column change. Retain the original gate.

The fixed fragment uses t(a,b), u(a,c), and a missing table bad. Its local
declaration roles x, y, z and d are stable across table edits, irrespective
of the ordinal of a table among other occurrences of the same table.
-/
set_option autoImplicit false
namespace EngineeringPartialCatalog
open PostSQLFix

inductive Layout where
  | plain | cte | nested | twin | leading | derived
  deriving DecidableEq

inductive Ref where
  | xz | xw | zz | yz | bare | dz | xa | xb | za | ya
  deriving DecidableEq
open Ref

def Ref.sql : Ref → String
  | xz => "x.zz" | xw => "x.ww" | zz => "z.zz"
  | yz => "y.zz" | bare => "zz" | dz => "d.zz"
  | xa => "x.a" | xb => "x.b" | za => "z.a" | ya => "y.a"

/-- One key per (physical role, missing attribute) in this block.
The remaining sites are deferred until their interface is known. -/
def Ref.key (defer : Bool) : Ref → Option Nat
  | xz => some 1 | xw => some 2 | zz => some 3
  | yz => if defer then none else some 4
  | bare => if defer then none else some 5
  | dz => if defer then none else some 6
  | _ => none

structure Query where
  layout : Layout
  missing : Bool
  refs : List Ref
  deriving DecidableEq

def analyze (partialInfo : Bool) (q : Query) : Finset Nat :=
  let cols := (q.refs.filterMap (Ref.key q.missing)).toFinset
  if q.missing then if partialInfo then insert 0 cols else {0} else cols

def frame (q t : Query) : Bool :=
  if q.missing then decide (t = {q with missing := false}) else
    !t.missing && decide (q.layout = t.layout) && q.refs.length == t.refs.length &&
    (q.refs.zip t.refs).all fun (x,y) =>
      (decide (x = y) || (x.key false).isSome) &&
      (q.refs.zip t.refs).all (fun p => decide (p.1 ≠ x ∨ p.2 = y))

def env (partialInfo : Bool) : Env Query Nat Unit Unit where
  analyze q := some (analyze partialInfo q)
  candidateOps _ := {()}
  enumerate _ _ _ := [{()}]
  planCheck q t _ := frame q t

def start (mode : Bool) (q : Query) := init q (analyze mode q)

def step (mode : Bool) (c : Cursor Query Nat) (q : Query) :=
  advance (env mode) c (.candidate q ())

def mask (xs : Finset Nat) :=
  (List.range 7).foldl (fun m i => if i ∈ xs then m + 2^i else m) (0 : Nat)

def stamp (tag : String) (c : Cursor Query Nat) :=
  s!"{tag}:{mask c.state.V}:{mask c.state.H}"

def trace (mode : Bool) (q : Query) (ts : List Query) : String := Id.run do
  let mut cur := start mode q
  let mut result := stamp "I" cur
  for t in ts do
    let (e,next) := step mode cur t
    let tag := match e.decision with | .accept _ _ => "A" | .reject _ => "R"
    result := result ++ "," ++ stamp tag next
    cur := next
  return result

def Query.sql (q : Query) :=
  let table := if q.missing then "bad" else if q.layout = .leading then "t" else "u"
  let columns := String.intercalate "," (q.refs.zipIdx.map fun (r,i) => s!"{r.sql} AS v{i}")
  let sel := "SELECT " ++ columns ++ " FROM "
  let body := sel ++ "t x LEFT JOIN " ++ table ++ " y ON x.a=y.a"
  match q.layout with
  | .plain => body
  | .cte => "WITH p AS (" ++ body ++ ") SELECT * FROM p"
  | .nested => "WITH q AS (WITH p AS (" ++ body ++ ") SELECT * FROM p) SELECT * FROM q"
  | .leading => sel ++ table ++ " y JOIN t x ON x.a=y.a"
  | .twin => sel ++ "t x JOIN t z ON x.a=z.a LEFT JOIN " ++ table ++ " y ON x.a=y.a"
  | .derived => "WITH d AS (SELECT a FROM t) " ++ sel ++ "d LEFT JOIN " ++ table ++ " y ON d.a=y.a"

structure Scenario where
  label : String
  initial : Query
  steps : List Query

def trial (label : String) (l : Layout) (refs : List Ref) (next : List (List Ref)) : Scenario :=
  ⟨label,⟨l,true,refs⟩,(refs :: next).map fun rs => ⟨l,false,rs⟩⟩

def corpus : List Scenario :=
  [("plain",Layout.plain),("cte",.cte),("nested",.nested),("leading",.leading)].flatMap
    (fun (label,l) =>
      [trial (label ++ "-clean") l [xa] [],
       trial (label ++ "-known") l [xz] [[xb]],
       trial (label ++ "-duplicate") l [xz,xz] [[xa,xb],[xb,xb]],
       trial (label ++ "-distinct") l [xz,xw] [[xb,xw],[xb,xa]],
       trial (label ++ "-unknown") l [yz] [],
       trial (label ++ "-mixed") l [xz,yz] [],
       trial (label ++ "-unqualified") l [bare] [],
       ⟨label ++ "-combined",⟨l,true,[xz]⟩,[⟨l,false,[xa]⟩,⟨l,false,[xz]⟩,⟨l,false,[xb]⟩]⟩]) ++
  [trial "self-join" .twin [xz,zz] [[xb,zz],[xb,za]],
   trial "regression" .twin [xz,xw,zz] [[xb,xw,zz],[xb,xz,za],[xb,xa,zz],[xb,xa,za]],
   trial "derived" .derived [dz] []]

def dump : IO Unit :=
  for s in corpus do
    IO.println (String.intercalate "\t" ([s.label,trace false s.initial s.steps,
      trace true s.initial s.steps,s.initial.sql] ++ s.steps.map Query.sql))

private theorem no_zero (xs : List Ref) :
    0 ∉ (xs.filterMap (Ref.key true)).toFinset := by
  simp only [List.mem_toFinset, List.mem_filterMap]
  rintro ⟨r,_,h⟩
  cases r <;> simp [Ref.key] at h

/-- A diagnosed column on x is sufficient to stall every old table-only
repair, even when the column is repeated. -/
theorem legacy_stalls (l : Layout) (xs : List Ref) (h : xz ∈ xs) :
    let q : Query := ⟨l,true,xs⟩
    (step false (start false q) {q with missing := false}).1.decision = .reject .noProgress := by
  have mem : 1 ∈ (xs.filterMap (Ref.key false)).toFinset :=
    List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨xz,h,rfl⟩)
  have pos := Finset.card_pos.mpr ⟨1,mem⟩
  simp [step,start,init,advance,gate,env,analyze,show 1 ≤ _ from pos]

/-- When no new key is revealed by the table substitution, that step
commits precisely the old observable columns and retires only bad. -/
theorem table_commit (l : Layout) (xs : List Ref)
    (h : ∀ r ∈ xs, r.key false = r.key true) :
    let q : Query := ⟨l,true,xs⟩
    let t := {q with missing := false}
    (step true (start true q) t).1.decision =
      .accept {()} ⟨t,(xs.filterMap (Ref.key true)).toFinset,{0}⟩ := by
  have same : xs.filterMap (Ref.key false) = xs.filterMap (Ref.key true) :=
    List.filterMap_congr h
  have off := no_zero xs
  simp [step,start,init,advance,gate,env,analyze,frame,same,off]

#guard trace true ⟨.leading,true,[xz]⟩ [⟨.leading,false,[xz]⟩,⟨.leading,false,[xb]⟩]
  == "I:3:0,A:2:1,A:0:3"
#guard trace true ⟨.leading,true,[xz,yz]⟩ [⟨.leading,false,[xz,yz]⟩] == "I:3:0,R:3:0"
#guard mask (analyze true ⟨.twin,true,[xz,xz,zz]⟩) == 11
#guard corpus.length == 35
#guard (corpus.map (fun c => c.steps.length)).sum == 69

end EngineeringPartialCatalog
