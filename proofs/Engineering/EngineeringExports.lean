import Std

/-!
A projection of the Python analyzer onto nonrecursive CTE exports.
The input is a resolved SQL fragment with visible source names, simple
projections, inner joins and UNION ALL. All input references are known.
Only ASCII names are used. No expression evaluator or SQL parser is assumed.

The original behavior corresponds to bindings._exports, mysql_cte.duplicate_exports,
and the two width guards in validation/layers/beta.py before the wildcard fix.
The reference evaluator counts slots before applying a CTE column list.
Each diagnostic refers to a structural check. Multiple sites use one bit
per kind for comparison with the Python validator.
-/
set_option autoImplicit false
namespace EngineeringExports

abbrev Names := List String
abbrev Catalog := List (String × Names)

inductive Join where
  | onEq | usingA | natural
  deriving Repr, DecidableEq

inductive Item where
  | all
  | star (source : String)
  | col (source name : String)
  | rename (source name newName : String)
  deriving Repr, DecidableEq

structure Select where
  src : String
  items : List Item
  rhs : Option (Join × String) := none
  deriving Repr, DecidableEq

inductive Query where
  | sel (s : Select)
  | unionAll (left right : Query)
  | cte (name : String) (explicit : Names) (body consumer : Query)
  deriving Repr, DecidableEq

def catalog : Catalog := [("t",["a","b"]), ("u",["a","c"])]

def cols (env : Catalog) (name : String) := (env.lookup name).getD []

def outputName : Item → Option String
  | .all | .star _ => none
  | .col _ n => some n
  | .rename _ _ n => some n

def rawWidth (s : Select) : Option Nat :=
  if s.items.all (fun i => (outputName i).isSome) then some s.items.length else none

def duplicate (ns : Names) : Bool :=
  let keys := ns.map String.toLower
  keys.eraseDups.length != keys.length

/-- Name-membership shortcut. It forgets whether a repeated label came
from two slots or just one. Independent of any USING merge. -/
def legacyExpand (env : Catalog) (s : Select) : Names :=
  let left := cols env s.src
  let right := match s.rhs with | none => [] | some (_,r) => cols env r
  (s.items.flatMap fun i => match i with
    | .all => left ++ right
    | .star r => cols env r
    | x => (outputName x).toList).eraseDups

/-- The original duplicate rule used the syntactic left-most SELECT. -/
def legacyInspect (env : Catalog) (s : Select) : Names :=
  s.items.flatMap fun i =>
    match outputName i with
    | some k => [k]
    | none => if s.rhs.isNone then cols env s.src else []

def merged (l r common : Names) : Names :=
  l.filter common.contains ++ l.filter (fun n => !(common.contains n)) ++
    r.filter (fun n => !(common.contains n))

def unqualified (env : Catalog) (s : Select) : Names :=
  let left := cols env s.src
  match s.rhs with
  | none => left
  | some (.onEq,r) => left ++ cols env r
  | some (.usingA,r) => merged left (cols env r) ["a"]
  | some (.natural,r) => merged left (cols env r) (left.filter (cols env r).contains)

/-- Ordered slots. Qualified stars do not participate in USING coalescing. -/
def project (env : Catalog) (s : Select) : Names :=
  s.items.flatMap fun i => match i with
    | .all => unqualified env s
    | .star r => cols env r
    | .col _ n => [n]
    | .rename _ _ k => [k]

structure Report where
  labels : Names
  bits : Nat := 0
  deriving Repr, DecidableEq

structure Legacy extends Report where
  seen : Names
  explicitItems : Names
  width : Option Nat
  deriving Repr, DecidableEq

def widthError (width : Option Nat) (decl : Names) : Bool :=
  !decl.isEmpty && width.isSome && width != some decl.length

def mask (dups mismatch badSet : Bool) : Nat :=
  dups.toNat + 2 * mismatch.toNat + 4 * badSet.toNat

def original (env : Catalog) : Query → Legacy
  | .sel s =>
    { labels := legacyExpand env s, seen := legacyInspect env s,
      explicitItems := s.items.filterMap outputName, width := rawWidth s }
  | .unionAll l r =>
    let a := original env l
    let b := original env r
    let bad := a.width.isSome && b.width.isSome && a.width != b.width
    { a with seen := a.explicitItems, bits := a.bits ||| b.bits ||| mask false false bad }
  | .cte name decl body consumer =>
    let a := original env body
    let seen := if decl.isEmpty then a.seen else decl
    let names := if decl.isEmpty then a.labels else decl
    let b := original ((name,names)::env) consumer
    let issue := mask (duplicate seen) (widthError a.width decl) false
    { b with bits := a.bits ||| b.bits ||| issue }

def reference (env : Catalog) : Query → Report
  | .sel s => { labels := project env s }
  | .unionAll l r =>
    let a := reference env l
    let b := reference env r
    { labels := a.labels,
      bits := a.bits ||| b.bits ||| mask false false (a.labels.length != b.labels.length) }
  | .cte name decl body consumer =>
    let a := reference env body
    let names := if decl.isEmpty then a.labels else decl
    let b := reference ((name,names)::env) consumer
    let issue := mask (duplicate names) (!decl.isEmpty && decl.length != a.labels.length) false
    { b with bits := a.bits ||| b.bits ||| issue }

theorem unionLabels (env : Catalog) (q r : Query) :
    (reference env (.unionAll q r)).labels = (reference env q).labels := by
  simp [reference]

theorem declarationExposesPositions (env : Catalog) (name : String)
    (decl : Names) (body : Query) (h : decl ≠ []) :
    (reference env (.cte name decl body (.sel {src := name, items := [.all]}))).labels =
    decl := by
  simp [reference, h, project, unqualified, cols, List.isEmpty_iff]

def printItem : Item → String
  | .all => "*"
  | .star a => a ++ ".*"
  | .col a c => a ++ "." ++ c
  | .rename a c n => a ++ "." ++ c ++ " AS " ++ n

def printSelect (s : Select) : String :=
  let tail := match s.rhs with
    | none => ""
    | some (.onEq,r) => s!" JOIN {r} ON {s.src}.a={r}.a"
    | some (.usingA,r) => s!" JOIN {r} USING(a)"
    | some (.natural,r) => s!" NATURAL JOIN {r}"
  "SELECT " ++ String.intercalate "," (s.items.map printItem) ++ " FROM " ++ s.src ++ tail

def render : Query → String
  | .sel s => printSelect s
  | .unionAll l r => render l ++ " UNION ALL " ++ render r
  | .cte n decl body consumer =>
    let out := if decl.isEmpty then "" else "(" ++ String.intercalate "," decl ++ ")"
    let tail := render consumer
    let next := if tail.startsWith "WITH " then ", " ++ (tail.drop 5).toString else " " ++ tail
    "WITH " ++ n ++ out ++ " AS (" ++ render body ++ ")" ++ next

def scan (src : String) (xs : List Item) : Query := .sel {src,items := xs}
def allOf (src : String) : Query := scan src [.all]
def use (body : Query) (decl : Names := []) : Query := .cte "d" decl body (allOf "d")

/-- q shadows another q only in d. The consumer e sees the outer q again. -/
def shadow (decl : Names) : Query :=
  .cte "q" [] (allOf "t") (.cte "d" decl
    (.cte "q" [] (scan "u" [.col "u" "c"]) (allOf "q"))
    (.cte "e" ["x","y"] (allOf "q")
      (.sel {src := "d", items := [.star "d",.star "e"], rhs := some (.natural,"e")})))

def chain (body : Query) : Query :=
  .cte "q" [] (allOf "t") (.cte "p" [] (scan "q" [.star "q"]) body)

def unionCases : List Query :=
  let lhs := [scan "p" [.star "p"], allOf "p", scan "p" [.col "p" "a"],
              scan "p" [.star "p",.col "p" "a"], scan "p" [.star "p",.rename "p" "a" "z"]]
  let rhs := [scan "u" [.star "u"], scan "u" [.col "u" "c"],
              scan "u" [.star "u",.col "u" "a"], scan "u" [.col "u" "a",.col "u" "c"]]
  lhs.flatMap fun a => rhs.flatMap fun b =>
    [[],["x"],["x","y"],["x","y","z"]].map fun ns => chain (use (.unionAll a b) ns)

def joinCases : List Query :=
  let items : List (List Item) := [[.all],[.star "p",.star "u"],[.star "p",.col "u" "a"],
    [.star "p",.col "u" "c"], [.col "p" "a",.star "u"], [.star "p",.star "p"]]
  [Join.onEq,.usingA,.natural].flatMap fun j => items.flatMap fun xs =>
    [[],["x","y"],["x","y","z"],["v","x","y","z"]].map fun ns =>
      chain (use (.sel {src := "p",items := xs,rhs := some (j,"u")}) ns)

def plainCases : List Query :=
  let items : List (List Item) := [[.all],[.star "p"],[.col "p" "a"],[.star "p",.col "p" "a"],
            [.rename "p" "a" "x",.rename "p" "b" "X"]]
  items.flatMap fun xs => [[],["x"],["x","y"],["x","x"],["x","y","z"]].map fun ns =>
    chain (use (scan "p" xs) ns)

def widthWitness := chain (use (allOf "p") ["x"])
def unionWitness := chain (use (.unionAll (allOf "p") (scan "u" [.col "u" "c"])))
def duplicateWitness := chain (use (.sel {src := "p", items := [.star "p",.star "u"], rhs := some (.usingA,"u")}))
def mergedWitness := chain (use (.sel {src := "p", items := [.all],rhs := some (.usingA,"u")}))

theorem missedWidth : (original catalog widthWitness).bits = 0 ∧
    (reference catalog widthWitness).bits = 2 := by decide +kernel
theorem missedUnion : (original catalog unionWitness).bits = 0 ∧
    (reference catalog unionWitness).bits = 4 := by decide +kernel
theorem missedDuplicate : (original catalog duplicateWitness).bits = 0 ∧
    (reference catalog duplicateWitness).bits = 1 := by decide +kernel

/-- Consulting the old cached interface after replacing the labels cannot
distinguish a valid one-column source from a two-column source. -/
theorem noWidthFromCache :
    ¬ ∃ f : Names → Bool, ∀ q, f (original catalog q).labels =
      ((reference catalog q).bits == 0) := by
  rintro ⟨f,h⟩
  let ok := use (scan "t" [.col "t" "a"]) ["x"]
  have equal : (original catalog widthWitness).labels = (original catalog ok).labels := by
    unfold ok
    decide +kernel
  have clean : (reference catalog ok).bits = 0 := by unfold ok; decide +kernel
  have clash := h widthWitness
  rw [equal, h ok, clean, missedWidth.2] at clash
  contradiction

/-- A consumer sees the result of the nested declaration and the following
sibling sees the outer declaration. The two sources have different widths. -/
theorem shadowRestoresOuter :
    (reference catalog (shadow [])).labels = ["c","x","y"] ∧
    (reference catalog (shadow [])).bits = 0 ∧
    (reference catalog (shadow ["z","w"])).bits = 2 := by decide +kernel

#guard (reference catalog mergedWitness).bits == 0
#guard (reference catalog mergedWitness).labels == ["a","b","c"]
#guard (reference catalog duplicateWitness).labels == ["a","b","a","c"]
#guard (reference catalog (.unionAll (allOf "t") (allOf "u"))).labels == ["a","b"]
#guard (reference catalog (chain (use (scan "p" [.star "p",.col "p" "a"]) ["x","y","z"]))).bits == 0

def corpus : List (String × Nat × Nat) :=
  (unionCases ++ joinCases ++ plainCases ++ [shadow [], shadow ["z"], shadow ["z","w"]]).map fun q =>
    (render q, (original catalog q).bits, (reference catalog q).bits)

def dump : IO Unit :=
  for (sql, old, current) in corpus do
    IO.println s!"{old}\t{current}\t{sql}"

end EngineeringExports
