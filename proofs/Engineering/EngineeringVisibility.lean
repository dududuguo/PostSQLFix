import Std

/-!
Executable projection of MySQL visibility and diagnostic routing.
Inputs correspond to SQLGlot blocks after resolving row sources and CTE
declarations. Names use ASCII. The WITH consumer can expose the same
column through q and u. Sites describe the path from a use out to its enclosing
SELECTs. We do not model value evaluation or all MySQL name spaces.

The legacy path in engineering-before-cte.zip combines
validation.bindings.visible_scopes and SchemaValidator._column_sources.
It incorrectly visits the consumer when resolving a correlated producer.
For the sites below the current block's
output_alias_visible is false. The old gamma traversal reports binding
and table errors in all producers, independently of the beta CTE_UNUSED
warnings. The dump compares the severity of failed or ambiguous bindings
(COLUMN_NOT_FOUND, COLUMN_AMBIGUOUS, TABLE_NOT_FOUND) and DUPLICATE_EXPORT.
The new severity is the BEAVER profile with
unused_cte_diagnostics_only enabled. The default MySQL profile keeps
legacySeverity for unused CTEs.
-/
set_option autoImplicit false
namespace EngineeringVisibility

inductive Expr where
  | scalar | groupAgg | window
  deriving Repr, DecidableEq

structure Output where
  label : String
  kind : Expr := .scalar
  deriving Repr, DecidableEq

inductive Site where
  | localUse
  | projection (index : Nat)
  | predicate
  | skippedConsumer
  deriving Repr, DecidableEq

structure Block where
  role : String
  columns : List String
  outputs : List Output
  site : Site
  joined : List (String × List String) := []
  deriving Repr, DecidableEq

inductive Resolution where
  | row (role : String)
  | ambiguous
  | aliasFound (role : String) (slot : Nat)
  | missing
  | invalidReference
  deriving Repr, DecidableEq

def same (s t : String) := s.toLower == t.toLower

/-- MySQL looks up real source columns first. A qualified matching binder
with a missing field stops lookup and has no output-alias fallback. -/
def rowMatch (q name : String) (b : Block) : Option Resolution :=
  let rows := (b.role,b.columns) :: b.joined
  if q.isEmpty then
    match rows.filter (fun entry => entry.2.any (same name)) with
    | [] => none
    | [(role,_)] => some (.row role)
    | _ => some .ambiguous
  else do
    let cols ← rows.lookup q
    if cols.any (same name) then some (.row q) else some .missing

def legacy (q name : String) : List Block → Resolution
  | [] => .missing
  | b :: bs => (rowMatch q name b).getD (legacy q name bs)

/-- Position in a containing projection list is zero-based. This check
handles prior scalar aliases, forward references and aggregate aliases as
distinguished by MySQL 8.0.28. It does not claim a value for the alias. -/
def aliasMatch (q name : String) (b : Block) : Option Resolution := do
  if !q.isEmpty then none else
    let .projection i := b.site | none
    let j ← b.outputs.findIdx? fun e => same name e.label
    let e ← b.outputs[j]?
    if j < i && e.kind == .scalar then some (.aliasFound b.role j)
    else some .invalidReference

def resolve (q name : String) : List Block → Resolution
  | [] => .missing
  | b :: bs =>
    if b.site == .skippedConsumer then resolve q name bs
    else
      match rowMatch q name b with
      | some result => result
      | none => (aliasMatch q name b).getD (resolve q name bs)

def invalid : Resolution → Bool
  | .missing | .invalidReference | .ambiguous => true
  | _ => false

theorem realFirst (b : Block) (name : String) (bs : List Block)
    (visible : b.site ≠ .skippedConsumer) (solo : b.joined = [])
    (present : b.columns.any (same name) = true) :
    resolve "" name (b :: bs) = .row b.role := by
  have empty : "".isEmpty = true := by decide
  simp [resolve, rowMatch, visible, solo, present, empty]

theorem noConsumer (b : Block) (q name : String) (bs : List Block) :
    resolve q name ({b with site := .skippedConsumer} :: bs) = resolve q name bs := by
  simp [resolve]

theorem localAliasUnavailable (b : Block) (name : String) :
    aliasMatch "" name {b with site := .localUse} = none := by
  rfl

theorem qualifierCannotUseOutput (b : Block) (q name : String) (neq : q.isEmpty = false) :
    aliasMatch q name b = none := by
  simp [aliasMatch, neq]

def t (site : Site) (out : List Output := [⟨"v",.scalar⟩]) : Block :=
  ⟨"t",["a","b"],out,site,[]⟩
def u (site : Site := .localUse) : Block := ⟨"u",["a","c"],[],site,[]⟩
def emptyBlock : Block := ⟨"",[],[],.localUse,[]⟩

/-- WITH q AS (SELECT name) SELECT q.name FROM q JOIN u ON 1.
The syntactic export of q contains name before its binding is checked. -/
def producerPath (name : String) : List Block :=
  [emptyBlock, ⟨"q",[name],[],.skippedConsumer,[("u",["a","c"])]⟩, t (.projection 0) []]

theorem falseAmbiguity :
    legacy "" "c" (producerPath "c") = .ambiguous ∧
    resolve "" "c" (producerPath "c") = .missing := by decide +kernel

theorem wrongOwner :
    legacy "" "b" (producerPath "b") = .row "q" ∧
    resolve "" "b" (producerPath "b") = .row "t" := by decide +kernel

theorem missedPrior :
    legacy "" "v" [u .localUse,t (.projection 1)] = .missing ∧
    resolve "" "v" [u .localUse,t (.projection 1)] = .aliasFound "t" 0 := by decide +kernel

theorem firstOfTwo :
    resolve "" "v" [emptyBlock,t (.projection 2) [⟨"v",.scalar⟩,⟨"v",.scalar⟩]] =
      .aliasFound "t" 0 := by decide +kernel

#guard resolve "" "v" [t .localUse] == .missing
#guard resolve "" "v" [emptyBlock,t (.projection 0)] == .invalidReference
#guard resolve "" "v" [emptyBlock,t .predicate] == .missing
#guard resolve "" "V" [emptyBlock, u (.projection 0), t (.projection 1)] == .aliasFound "t" 0
#guard resolve "" "c" [emptyBlock, u .skippedConsumer, t (.projection 0)] == .missing
#guard resolve "" "b" [emptyBlock, u .skippedConsumer, t (.projection 0)] == .row "t"
#guard resolve "" "a" [u .localUse,t (.projection 1) [⟨"a",.scalar⟩]] == .row "u"
#guard resolve "" "a" [emptyBlock,t (.projection 1) [⟨"a",.scalar⟩]] == .row "t"
#guard resolve "" "v" [emptyBlock,t (.projection 1) [⟨"v",.groupAgg⟩]] == .invalidReference
#guard resolve "" "v" [emptyBlock,t (.projection 1) [⟨"v",.window⟩]] == .invalidReference

/-! Producer IDs identify resolved declarations. The same spelling in
nested WITH clauses must not alias another producer. The dependency list
is in producer-before-consumer order, as in bottom-up scope traversal. -/

inductive Defect where
  | missingColumn | missingTable | duplicateExport
  deriving Repr, DecidableEq

structure Producer where
  id : Nat
  dependencies : List Nat
  defects : List Defect
  deriving Repr, DecidableEq

/-- The old beta check marked a producer as referenced even if it was
mentioned solely by another unused producer. This was never a gamma filter. -/
def mentioned (nodes : List Producer) (roots : List Nat) : List Nat :=
  (roots ++ nodes.flatMap Producer.dependencies).eraseDups

def activate (p : Producer) (live : List Nat) : List Nat :=
  if live.contains p.id then (p.dependencies ++ live).eraseDups else live

def reachable (nodes : List Producer) (roots : List Nat) : List Nat :=
  nodes.foldr activate roots

def severity (nodes : List Producer) (roots : List Nat) : Nat :=
  let live := reachable nodes roots
  let active := nodes.any (fun p => !p.defects.isEmpty && live.contains p.id)
  let idle := nodes.any (fun p => !p.defects.isEmpty && !(live.contains p.id))
  active.toNat + 2 * idle.toNat

def legacySeverity (nodes : List Producer) : Nat :=
  (nodes.any fun p => !p.defects.isEmpty).toNat

theorem unreachableStep (p : Producer) (live : List Nat) (h : p.id ∉ live) :
    activate p live = live := by
  simp [activate,h]

theorem neededDependency (p : Producer) (live : List Nat) (id : Nat)
    (active : p.id ∈ live) (edge : id ∈ p.dependencies) :
    id ∈ activate p live := by
  simp [activate,active,edge]

def broken : Producer := ⟨0,[],[.missingColumn]⟩
def idle : Producer := ⟨1,[0],[]⟩
def tailNode : Producer := ⟨2,[1],[]⟩

theorem unusedChain :
    mentioned [broken,idle] [] = [0] ∧
    reachable [broken,idle] [] = [] ∧
    legacySeverity [broken,idle] = 1 ∧ severity [broken,idle] [] = 2 := by
  decide +kernel

theorem liveChain : severity [broken,idle,tailNode] [2] = 1 := by decide +kernel

#guard severity [broken, ⟨1,[0],[.missingColumn]⟩] [0] == 3
#guard severity [broken, ⟨1,[],[]⟩, tailNode] [2] == 2
#guard severity [broken, idle, tailNode] [] == 2
#guard severity [⟨0,[],[.duplicateExport]⟩] [0] == 1
#guard severity [⟨0,[],[.missingTable]⟩] [] == 2

abbrev Row := String × Nat × Nat

def useCase (sql name : String) (scope : List Block) (q : String := "") : Row :=
  (sql, (invalid (legacy q name scope)).toNat, (invalid (resolve q name scope)).toNat)

def producerCase (sql : String) (nodes : List Producer) (roots : List Nat) : Row :=
  (sql,legacySeverity nodes,severity nodes roots)

def aliasCases : List Row := [
  useCase "SELECT t.a+1 AS v,(SELECT AVG(v) FROM u) FROM t" "v" [u .localUse,t (.projection 1)],
  useCase "SELECT t.a+1 AS v,(SELECT v FROM u LIMIT 1) FROM t" "v" [u .localUse,t (.projection 1)],
  useCase "SELECT t.a+1 AS v,(SELECT v) FROM t" "v" [emptyBlock,t (.projection 1)],
  useCase "SELECT t.a+1 AS v,(SELECT (SELECT v) FROM u LIMIT 1) FROM t" "v"
    [emptyBlock,u (.projection 0),t (.projection 1)],
  useCase "SELECT t.a+1 AS v,t.b+1 AS v,(SELECT v) FROM t" "v"
    [emptyBlock,t (.projection 2) [⟨"v",.scalar⟩,⟨"v",.scalar⟩]],
  useCase "SELECT t.a+1 AS v,(SELECT V) FROM t" "V" [emptyBlock,t (.projection 1)],
  useCase "SELECT t.a+1 AS v,v FROM t" "v" [t .localUse],
  useCase "SELECT (SELECT v),t.a+1 AS v FROM t" "v"
    [emptyBlock,t (.projection 0) [⟨"",.scalar⟩,⟨"v",.scalar⟩]],
  useCase "SELECT t.a+1 AS v FROM t WHERE EXISTS(SELECT v FROM u)" "v" [u .localUse,t .predicate],
  useCase "SELECT COUNT(t.a) AS v,(SELECT v) AS v2 FROM t" "v"
    [emptyBlock,t (.projection 1) [⟨"v",.groupAgg⟩]],
  useCase "SELECT t.a+1 AS a,(SELECT a) FROM t" "a" [emptyBlock,t (.projection 1) [⟨"a",.scalar⟩]],
  useCase "SELECT t.a+1 AS c,(SELECT c FROM u LIMIT 1) FROM t" "c" [u .localUse,t (.projection 1) [⟨"c",.scalar⟩]],
  useCase "SELECT t.a+1 AS v,(SELECT t.v FROM u LIMIT 1) FROM t" "v" [u .localUse,t (.projection 1)] "t",
  useCase "SELECT (WITH q AS (SELECT c) SELECT q.c FROM q JOIN u ON 1 LIMIT 1) FROM t" "c"
    (producerPath "c"),
  useCase "SELECT (WITH q AS (SELECT b) SELECT q.b FROM q JOIN u ON 1 LIMIT 1) FROM t" "b"
    (producerPath "b")
]

def deadCases : List Row := [
  producerCase "WITH bad AS (SELECT nope FROM t), idle AS (SELECT nope FROM bad) SELECT 1"
    [broken,idle] [],
  producerCase "WITH bad AS (SELECT nope FROM t), idle AS (SELECT nope FROM bad) SELECT * FROM idle"
    [broken,idle] [1],
  producerCase "WITH bad AS (SELECT nope FROM t), idle AS (SELECT nope FROM bad) SELECT * FROM bad"
    [broken,idle] [0],
  producerCase "WITH bad AS (SELECT nope FROM t), idle AS (SELECT nope FROM bad) SELECT EXISTS(SELECT * FROM idle)"
    [broken,idle] [1],
  producerCase "WITH bad AS (SELECT nope FROM t), idle AS (SELECT bogus FROM bad) SELECT * FROM bad"
    [broken,⟨1,[0],[.missingColumn]⟩] [0],
  producerCase "WITH bad AS (SELECT nope FROM t), idle AS (SELECT nope FROM bad), third AS (SELECT * FROM idle) SELECT * FROM third"
    [broken,idle,tailNode] [2],
  producerCase "WITH bad AS (SELECT nope FROM t), idle AS (SELECT nope FROM bad), third AS (SELECT * FROM idle) SELECT 1"
    [broken,idle,tailNode] [],
  producerCase "WITH bad AS (SELECT nope FROM t), idle AS (WITH bad AS (SELECT 1 AS nope) SELECT nope FROM bad) SELECT * FROM idle"
    [broken,⟨1,[],[]⟩,tailNode] [2],
  producerCase "WITH bad AS (SELECT * FROM missing_table) SELECT 1"
    [⟨0,[],[.missingTable]⟩] [],
  producerCase "WITH bad AS (SELECT * FROM missing_table) SELECT * FROM bad"
    [⟨0,[],[.missingTable]⟩] [0],
  producerCase "WITH bad AS (SELECT t.a AS x,t.b AS x FROM t) SELECT 1"
    [⟨0,[],[.duplicateExport]⟩] [],
  producerCase "WITH bad AS (SELECT t.a AS x,t.b AS x FROM t) SELECT * FROM bad"
    [⟨0,[],[.duplicateExport]⟩] [0],
  producerCase "WITH ok AS (SELECT a FROM t), idle AS (SELECT bogus FROM ok) SELECT * FROM ok"
    [⟨0,[],[]⟩,⟨1,[0],[.missingColumn]⟩] [0],
  producerCase "WITH ok AS (SELECT a FROM t), idle AS (SELECT bogus FROM ok) SELECT (SELECT bogus FROM idle)"
    [⟨0,[],[]⟩,⟨1,[0],[.missingColumn]⟩] [1]
]

def corpus := aliasCases ++ deadCases

def dump : IO Unit :=
  for (sql,old,current) in corpus do
    IO.println s!"{old}\t{current}\t{sql}"

end EngineeringVisibility
