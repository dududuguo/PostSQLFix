import Std

/-!
LATERAL adapter for the two-table MySQL fragment t(a,b), u(a,c).
The body is a SELECT or UNION ALL of SELECTs. It can contain a local
u, a correlated scalar read, a local or nonlocal qualified star, and
a one-level scalar subquery. The result is read via z.* directly or
through an enclosing CTE. Names are normalized ASCII identifiers.

The old inspect_exports path took the subquery slots for exp.Lateral
but did not validate the UDTF wrapper's header or uniqueness. Old gamma
looked through its parent row directory, including z and later sources.
Its qualified star test only required a visible table, whereas the MySQL
star expansion in this fragment requires a local row source.
-/
set_option autoImplicit false
namespace EngineeringNested

abbrev Names := List String
abbrev Directory := List (String × Names)

inductive Position where
  | absent | prior | later
  deriving DecidableEq, Repr

inductive Item where
  | col (qualifier field label : String)
  | nested (qualifier field label : String) (bindY : Bool)
  | star (qualifier : String)
  deriving DecidableEq, Repr

structure Branch where
  items : List Item
  localU : String := ""
  deriving DecidableEq, Repr

structure Plan where
  first : Branch
  more : List Branch := []
  header : Names := []
  other : Position := .absent
  wrapper : Option Names := none
  deriving DecidableEq, Repr

def input : Directory := [("x",["a","b"])]
def rightU : Directory := [("y",["a","c"])]

def localRows (b : Branch) : Directory :=
  if b.localU.isEmpty then [] else [(b.localU,["a","c"])]

def prefixRows (p : Plan) : Directory :=
  if p.other == .prior then input ++ rightU else input

def labels (b : Branch) : Names :=
  b.items.flatMap fun item => match item with
    | .col _ _ name | .nested _ _ name _ => [name]
    | .star q => ((localRows b).lookup q).getD []

def width (b : Branch) : Option Nat :=
  if b.items.any (fun item => match item with
    | .star q => ((localRows b).lookup q).isNone
    | _ => false) then none else some (labels b).length

def expose (slots header : Names) : Names :=
  if header.isEmpty then slots else header

def fullRows (p : Plan) : Directory :=
  let allSources := if p.other == .absent then input else input ++ rightU
  allSources ++ [("z",expose (labels p.first) p.header)]

def binds (rows : Directory) (q field : String) : Bool :=
  if q.isEmpty then rows.any (fun src => src.2.contains field)
  else ((rows.lookup q).getD []).contains field

def resolve (strict : Bool) (outer : Directory) (b : Branch) : Item → Nat
  | .col q field _ =>
    if binds (localRows b ++ outer) q field then 0 else 1054
  | .nested q field _ bindY =>
    let rows := (if bindY then rightU else []) ++ localRows b ++ outer
    if binds rows q field then 0 else 1054
  | .star q =>
    let rows := if strict then localRows b else localRows b ++ outer
    if (rows.lookup q).isSome then 0 else 1051

def checkHeader (slots : Names) (n : Option Nat) (header : Names) : Nat :=
  if !header.isEmpty && n.isSome && n != some header.length then 1353
  else
    let names := (expose slots header).map String.toLower
    if names.eraseDups.length == names.length then 0 else 1060

def firstIssue (codes : List Nat) : Nat :=
  (codes.find? (· != 0)).getD 0

def inspect (strict : Bool) (p : Plan) : Nat :=
  let rows := if strict then prefixRows p else fullRows p
  let lookup := firstIssue ((p.first :: p.more).flatMap fun b =>
    b.items.map (resolve strict rows b))
  let slots := labels p.first
  let n := width p.first
  let setError := p.more.any fun b => n.isSome && (width b).isSome && width b != n
  let lateral := if strict then checkHeader slots n p.header else 0
  let cte := match p.wrapper with
    | none => 0
    | some h =>
      let m := if p.header.isEmpty then n else some p.header.length
      checkHeader (expose slots p.header) m h
  firstIssue [lookup, if setError then 1222 else 0, lateral, cte]

def legacy := inspect false
def reference := inspect true

def pair : Branch := {items := [.col "x" "a" "v",.col "x" "b" "w"]}
def one : Branch := {items := [.col "x" "a" "v"]}
def sameName : Branch := {items := [.col "x" "a" "v",.col "x" "b" "v"]}
def star (q localU : String) : Branch := {items := [.star q], localU}
def laterRead : Plan := {first := {items := [.col "y" "c" "v"]}, other := .later}
def nonlocalStar : Plan := {first := star "x" ""}
def selfRead : Plan := {first := {items := [.col "z" "a" "a"]}}

theorem noFuture (p : Plan) (h : p.other = .later) :
    (prefixRows p).lookup "y" = none := by
  rw [prefixRows,h]
  rfl

theorem noSelf (p : Plan) : (prefixRows p).lookup "z" = none := by
  unfold prefixRows
  split <;> rfl

theorem localStarOnly (outer : Directory) (b : Branch) (q : String) :
    resolve true outer b (.star q) = 0 ↔ ((localRows b).lookup q).isSome = true := by
  simp [resolve]

theorem missingWidth :
    legacy {first := pair,header := ["v"]} = 0 ∧
    reference {first := pair,header := ["v"]} = 1353 := by decide +kernel

theorem missingDuplicate :
    legacy {first := sameName} = 0 ∧ reference {first := sameName} = 1060 ∧
    reference {first := sameName,header := ["v","w"]} = 0 := by decide +kernel

theorem sourceOrderMatters :
    legacy laterRead = 0 ∧ reference laterRead = 1054 ∧
    reference {laterRead with other := .prior} = 0 := by decide +kernel

theorem starAndScalar :
    legacy nonlocalStar = 0 ∧ reference nonlocalStar = 1051 ∧
    reference {first := one} = 0 := by decide +kernel

#guard reference selfRead == 1054
#guard legacy selfRead == 0
#guard reference {first := star "x" "x"} == 0
#guard reference {first := star "x" "y"} == 1051
#guard reference {first := pair, more := [one]} == 1222
#guard reference {first := pair, wrapper := some ["v"]} == 1353
#guard reference {first := one, more := [one], header := ["v","w"]} == 1353

def columnSQL (role name : String) :=
  if role.isEmpty then name else role ++ "." ++ name

def itemSQL : Item → String
  | .col r n label => s!"{columnSQL r n} AS {label}"
  | .nested r n label bindY =>
    "(SELECT " ++ columnSQL r n ++ (if bindY then " FROM u y LIMIT 1" else "") ++ ") AS " ++ label
  | .star r => r ++ ".*"

def branchSQL (b : Branch) :=
  "SELECT " ++ String.intercalate "," (b.items.map itemSQL) ++
    if b.localU.isEmpty then "" else " FROM u " ++ b.localU

def headerSQL (h : Names) :=
  if h.isEmpty then "" else "(" ++ String.intercalate "," h ++ ")"

def sql (p : Plan) : String :=
  let other := " JOIN u y ON y.c=x.b"
  let branches := String.intercalate " UNION ALL " ((p.first :: p.more).map branchSQL)
  let q := "SELECT z.* FROM t x" ++ (if p.other == .prior then other else "") ++
    " JOIN LATERAL (" ++ branches ++ ") AS z" ++ headerSQL p.header ++ " ON 1" ++
    (if p.other == .later then other else "")
  match p.wrapper with
  | none => q
  | some h => "WITH q" ++ headerSQL h ++ " AS (" ++ q ++ ") SELECT * FROM q"

def headerCases : List Plan :=
  let second := { items := [.col "y" "a" "u1", .col "y" "c" "u2"], localU := "y" : Branch }
  let branches : List (Branch × List Branch) :=
    [(pair,[]),(star "y" "y",[]),(pair,[second]),(pair,[second,pair])]
  branches.flatMap fun (first,more) =>
    [[],["v"],["v","w"],["v","v"],["v","w","k"]].map fun header =>
      { first,more,header }

def visibilityCases : List Plan :=
  let probes : List Branch :=
    [laterRead.first,{items := [.nested "y" "c" "a" false]},
     {items := [.nested "y" "c" "a" true]}, {items := [.col "" "c" "a"]},
     {items := [.col "y" "c" "a"], localU := "y"}]
  probes.flatMap (fun b => [Position.prior,.later].map (fun other => {first := b,other})) ++
    [selfRead, nonlocalStar, {first := one}, {first := star "x" "x"}, {first := star "x" "y"},
     {first := one,more := [laterRead.first],other := .later},
     {first := one,more := [laterRead.first],other := .prior}]

def wrapperCases : List Plan := [
  {first := sameName}, {first := sameName,header := ["i","j"]},
  {first := pair,more := [one]}, {first := one,more := [pair]},
  {first := pair,wrapper := some ["v"]}, {first := pair,wrapper := some ["v","w"]},
  {first := pair,header := ["v"],wrapper := some ["x"]},
  {first := nonlocalStar.first,wrapper := some ["v"]},
  {first := pair,more := [pair],header := ["v","w"],wrapper := some ["i","j"]},
  {first := pair,more := [pair],header := ["v"],wrapper := some ["i"]}
]

def corpus := headerCases ++ visibilityCases ++ wrapperCases

def dump : IO Unit :=
  for p in corpus do
    let code := reference p
    IO.println s!"{(legacy p != 0).toNat}\t{(code != 0).toNat}\t{code}\t{sql p}"

end EngineeringNested
