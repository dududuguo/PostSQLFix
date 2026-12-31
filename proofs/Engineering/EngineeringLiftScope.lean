import Proofs.Contracts.Lift

/-!
Executable fragment of repair/lift_scope.py for MySQL. The inputs are parsed
roles and projection slots. The SQL text paired with each case is rendered
from these inputs for independent analysis by the Python validator. Tables
t and T expose (a,b), u and U expose (a,c), and the session distinguishes
physical names. The new CTE binder must also be fresh under ASCII folding.

An optional direct GROUP BY key is erased only after checking its role,
multiplicity and distinct label. On the paper fragment the resulting
one-export interface is checked by the frozen Contracts.Lift.check.
MAX(COUNT(...)) is a separate engineering extension. Neither this extension
nor parsing, SQL execution or equivalence of arbitrary aggregate functions
is certified by the paper theorem.
-/
set_option autoImplicit false
namespace EngineeringLiftScope
open PostSQLFix.Contracts.Lift

inductive Outer where
  | paper (op : Agg)
  | max | min
  deriving DecidableEq, Repr

structure Source where
  support : Support
  groupCol : Col := ⟨.right,"a"⟩
  arg : Col := ⟨.left,"b"⟩
  inner : Agg := .sum
  outer : Outer := .paper .avg
  output : String := "total"
  lhs : String := "x"
  rhs : String := "y"
  deriving DecidableEq, Repr

def original : Source :=
  {support := ⟨"t","u",.inner,"a","a",[(⟨.right,"c"⟩,5)]⟩}

def withKey (s : Source) (field : String) : Source :=
  {s with support := {s.support with leftKey := field}}

inductive Extra where
  | none | direct | twice | extraAgg | literal | nonKey | analytic
  | exactDuplicate | foldedDuplicate | keyCollision
  deriving DecidableEq, Repr

structure Target where
  source : Source
  binder : String := "g"
  fromName : String := "g"
  aliasName : String := ""
  exportName : String := "n"
  useName : String := "n"
  qualifier : String := ""
  extra : Extra := .none
  derived : Bool := false
  recursive : Bool := false
  outerFilter : Bool := false
  innerHaving : Bool := false
  header : Bool := false
  unusedCTE : Bool := false
  deriving DecidableEq, Repr

def owner (t : Target) :=
  if t.aliasName.isEmpty then t.fromName else t.aliasName

def forgetKey (s : Source) (op : Agg) : Nested :=
  ⟨s.support,s.groupCol,s.inner,s.arg,op,s.output⟩

def project (t : Target) (op : Agg) : Lifted :=
  ⟨t.binder,t.source.support,t.source.groupCol,t.source.inner,t.source.arg,
    t.exportName,t.fromName,t.useName,op,t.source.output⟩

def validExtra (t : Target) : Bool :=
  match t.extra with
  | .none => true
  | .direct => t.exportName.toLower != "k"
  | _ => false

def shape (s : Source) (t : Target) : Bool :=
  !t.outerFilter && !t.innerHaving && !t.header && !t.unusedCTE &&
  s.support.leftTable.toLower != s.support.rightTable.toLower &&
  t.fromName == t.binder && (t.qualifier.isEmpty || t.qualifier == owner t) &&
  t.exportName == t.useName && t.extra != .exactDuplicate && t.extra != .keyCollision

/-- Removing role aliases must not merge physical names, change JOIN kind,
lose a predicate or switch the aggregate operand. -/
def normalizedEqual (s : Source) (t : Target) : Bool :=
  s.support == t.source.support && s.groupCol == t.source.groupCol &&
  s.arg == t.source.arg && s.inner == t.source.inner &&
  s.outer == t.source.outer && s.output == t.source.output

def needsBinding (s : Source) : Bool := !["a","b"].contains s.support.leftKey

def flatPair (s : Source) : Bool :=
  !s.lhs.toList.contains '.' && !s.support.leftKey.toList.contains '.'

def legacy (s : Source) (t : Target) : Bool :=
  shape s t && normalizedEqual s t &&
  (!needsBinding s || (flatPair s && flatPair t.source))

def knownFrame (s : Source) (t : Target) : Bool :=
  shape s t && !t.recursive && validExtra t && !t.binder.isEmpty &&
  !t.exportName.isEmpty && t.binder.toLower != s.support.leftTable.toLower &&
  t.binder.toLower != s.support.rightTable.toLower

def checked (s : Source) (t : Target) : Bool :=
  knownFrame s t &&
  match s.outer,t.source.outer with
  | .paper a,.paper b => check (forgetKey s a) (project t b)
  | .max,.max | .min,.min => normalizedEqual s t
  | _,_ => false

theorem erasureLegal (s : Source) (t : Target) (a b : Agg)
    (h₁ : s.outer = .paper a) (h₂ : t.source.outer = .paper b)
    (h : checked s t = true) :
    Legal (forgetKey s a) (project t b) := by
  apply (PostSQLFix.Contracts.Lift.Proofs.exactContract _ _).mp
  simp only [checked,h₁,h₂,Bool.and_eq_true] at h
  exact h.2

theorem erasureHistory (db : Catalog) (s : Source) (t : Target) (a b : Agg)
    (h₁ : s.outer = .paper a) (h₂ : t.source.outer = .paper b)
    (h : checked s t = true) :
    after db (project t b) = (before db (forgetKey s a)).erase .nesting :=
  (PostSQLFix.Contracts.Lift.Proofs.transport_legal (db := db) (erasureLegal s t a b h₁ h₂ h)).1

theorem protectedSource (s : Source) (t : Target)
    (h : checked s t = true) :
    validExtra t = true ∧ t.recursive = false ∧ t.binder.toLower ≠ s.support.leftTable.toLower ∧
    t.binder.toLower ≠ s.support.rightTable.toLower := by
  simp only [checked,Bool.and_eq_true] at h
  have g := h.1
  simp only [knownFrame,Bool.and_eq_true,Bool.not_eq_true',bne_iff_ne] at g
  exact ⟨g.1.1.1.1.2,g.1.1.1.1.1.2,g.1.2,g.2⟩

/-- binding_only_edit on the carried, unique left JOIN reference. The
validator grants x.a or x.b as the only replacement for a missing field.
An unchanged tree respects this leaf's frame but the outer gate rejects it. -/
def bindingOnly (old candidate : Target) : Bool :=
  let target := candidate.source.support.leftKey
  let authorized := needsBinding old.source && ["a","b"].contains target
  let patched := if authorized then {old with source := withKey old.source target} else old
  patched == candidate

def ident (name : String) : String :=
  if name.isEmpty || name.contains '.' then "`" ++ name ++ "`" else name

def col (s : Source) (c : Col) : String :=
  ident (if c.side == .left then s.lhs else s.rhs) ++ "." ++ ident c.name

def sources (s : Source) : String :=
  let p := s.support
  let kind := if p.kind == .left then " LEFT JOIN " else " JOIN "
  let filters := p.filters.map (fun (field,n) => col s field ++ ">" ++ toString n)
  s!" FROM {p.leftTable} {ident s.lhs}{kind}{p.rightTable} {ident s.rhs} ON " ++
    col s ⟨.left,p.leftKey⟩ ++ "=" ++ col s ⟨.right,p.rightKey⟩ ++
    (if filters.isEmpty then "" else " WHERE " ++ String.intercalate " AND " filters) ++
    " GROUP BY " ++ col s s.groupCol

def agg : Agg → String
  | .sum => "SUM" | .avg => "AVG" | .count => "COUNT"

def outerName : Outer → String
  | .paper a => agg a | .max => "MAX" | .min => "MIN"

def innerSQL (s : Source) := s!"{agg s.inner}({col s s.arg})"

def originSQL (s : Source) : String :=
  s!"SELECT {outerName s.outer}({innerSQL s}) AS {s.output}" ++ sources s

def extraSQL (t : Target) : String :=
  let s := t.source
  let key := col s s.groupCol
  match t.extra with
  | .none => ""
  | .direct => key ++ " AS k,"
  | .twice => key ++ " AS k," ++ key ++ " AS k2,"
  | .extraAgg => "SUM(" ++ col s ⟨.left,"a"⟩ ++ ") AS hidden,"
  | .literal => "7 AS hidden,"
  | .nonKey => col s ⟨.right,"c"⟩ ++ " AS hidden,"
  | .analytic => "ROW_NUMBER() OVER () AS hidden,"
  | .exactDuplicate => innerSQL s ++ " AS n,"
  | .foldedDuplicate => innerSQL s ++ " AS N,"
  | .keyCollision => key ++ " AS n,"

def targetSQL (t : Target) : String :=
  let s := t.source
  let moved := "SELECT " ++ extraSQL t ++ innerSQL s ++ " AS " ++ ident t.exportName ++
               sources s ++ (if t.innerHaving then " HAVING COUNT(*)>2" else "")
  let useName := (if t.qualifier.isEmpty then "" else ident t.qualifier ++ ".") ++ ident t.useName
  let consume := s!"SELECT {outerName s.outer}({useName}) AS {s.output} FROM "
  let aliasPart := if t.aliasName.isEmpty then "" else " AS " ++ ident t.aliasName
  let suffix := if t.outerFilter then " WHERE n>0" else ""
  if t.derived then consume ++ "(" ++ moved ++ ") AS " ++ ident t.fromName ++ suffix
  else
    "WITH " ++ (if t.recursive then "RECURSIVE " else "") ++ ident t.binder ++
    (if t.header then "(n)" else "") ++ " AS (" ++ moved ++ ")" ++
    (if t.unusedCTE then ", side_cte AS (SELECT 1 AS f)" else "") ++
    " " ++ consume ++ ident t.fromName ++ aliasPart ++ suffix

def withTables (s : Source) (a b : String) : Source :=
  {s with support := {s.support with leftTable := a, rightTable := b}}

def weakened (s : Source) : Source :=
  {s with support := {s.support with filters := []}}

def switched (s : Source) : Source :=
  {s with support := {s.support with kind := if s.support.kind == .inner then .left else .inner}}

def changes (s : Source) : List (String × Target) :=
  let t : Target := {source := s}
  [("plain",t),("direct",{t with extra := .direct}),
   ("derived",{t with derived := true, extra := .direct}),
   ("renamed",{t with source := {s with lhs := "z",rhs := "r"}}),
   ("qualified",{t with qualifier := "g"}),
   ("qualified-as",{t with aliasName := "d",qualifier := "d"}),
   ("bad-qualifier",{t with qualifier := "absent"}),
   ("wrong-use",{t with useName := "other"}),
   ("old-source-after-rename",{t with aliasName := "d",qualifier := "g"}),
   ("latest-source",{t with fromName := "t"}),
   ("case-left",{t with source := withTables s "T" "u"}),
   ("case-right",{t with source := withTables s "t" "U"}),
   ("cte-left",{t with binder := "t",fromName := "t"}),
   ("cte-right",{t with binder := "u",fromName := "u"}),
   ("cte-left-fold",{t with binder := "T",fromName := "T"}),
   ("cte-right-fold",{t with binder := "U",fromName := "U"}),
   ("recursive",{t with recursive := true}),
   ("header",{t with header := true}),
   ("empty-export",{t with exportName := "",useName := ""}),
   ("where",{t with source := weakened s}),
   ("join-kind",{t with source := switched s}),
   ("right-key",{t with source := {s with support := {s.support with rightKey := "c"}}}),
   ("filter-bound",{t with source := {s with support := {s.support with filters := [(⟨.right,"c"⟩,6)]}}}),
   ("group",{t with source := {s with groupCol := ⟨.right,"c"⟩}}),
   ("operand",{t with source := {s with arg := ⟨.left,"a"⟩}}),
   ("output",{t with source := {s with output := "other"}}),
   ("inner",{t with source := {s with inner := .avg}}),
   ("outer",{t with source := {s with outer := .min}}),
   ("outer-filter",{t with outerFilter := true}),
   ("inner-having",{t with innerHaving := true}),
   ("extra-cte",{t with unusedCTE := true}),
   ("extra-aggregate",{t with extra := .extraAgg}),
   ("extra-literal",{t with extra := .literal}),
   ("extra-nonkey",{t with extra := .nonKey}),
   ("extra-window",{t with extra := .analytic}),
   ("extra-key",{t with extra := .twice}),
   ("exact-dup",{t with extra := .exactDuplicate}),
   ("folded-dup",{t with extra := .foldedDuplicate}),
   ("collision",{t with extra := .keyCollision})]

def extension : Source := {original with inner := .count, outer := .max}
def missingKey := withKey original "missing"
def dotted := withKey original "bad.name"
def dottedAlias : Source := {missingKey with lhs := "x.f"}

theorem extraRejected :
    let proposed : Target := {source := original, extra := .extraAgg}
    legacy original proposed = true ∧ checked original proposed = false := by decide +kernel

theorem fallbackCollision :
    let proposed : Target := {source := original, binder := "T", fromName := "T"}
    legacy original proposed = true ∧ checked original proposed = false := by decide +kernel

theorem qualifiedReference :
    let proposed : Target := {source := dotted}
    legacy dotted proposed = false ∧ checked dotted proposed = true := by decide +kernel

def verdict (s : Source) (ok : Bool) : String :=
  if !ok then "reject" else if needsBinding s then "carry" else "lift"

def liftLine (tag : String) (s : Source) (name : String) (t : Target) : String :=
  String.intercalate "\t" [tag ++ "-" ++ name, "lift", verdict s (legacy s t),
    verdict s (checked s t), originSQL s, targetSQL t]

def bindingLine (tag : String) (s : Source) (name : String) (t : Target) : String :=
  let old : Target := {source := s}
  let ok := if bindingOnly old t then "local" else "reject"
  String.intercalate "\t" [tag ++ "-" ++ name,"binding",ok,ok,targetSQL old,targetSQL t]

def dump : IO Unit := do
  for (tag,s) in [("paper",original),("extended",extension),("carried",missingKey)] do
    for (name,t) in changes s do
      IO.println (liftLine tag s name t)
  for (tag,s) in [("dot-col",dotted),("dot-alias",dottedAlias),("left-join",switched original)] do
    for (name,t) in (changes s).take 4 do
      IO.println (liftLine tag s name t)
  for (tag,s) in [("rebind",missingKey),("rebind-dot",dotted),("rebind-alias",dottedAlias)] do
    let good := withKey s "a"
    let next : Target := {source := good}
    for (name,t) in [("same",{source := s}),("allowed",next),
                     ("other",{source := withKey s "b"}),("unknown",{source := withKey s "bogus"}),
                     ("where",{source := weakened good}),("join",{source := switched good}),
                     ("inner",{source := {good with inner := .avg}}),
                     ("output",{source := {good with output := "changed"}}),
                     ("case",{source := withTables good "T" "u"}),
                     ("alias",{source := {good with lhs := "renamed"}})] do
      IO.println (bindingLine tag s name t)

end EngineeringLiftScope
