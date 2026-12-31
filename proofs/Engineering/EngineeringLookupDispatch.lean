import ScopeCTE.Scope
import Contracts.Lookup
import Lean.Data.Json

/-!
BEAVER MySQL planning without a declared foreign key. This model covers
one profiled edge t.item_key -> u.dim_item_key and up to two diagnosed
references in a query. The adapter decodes physical aliases, clause sites,
conjunctions and source spans. An index in a template labels *all*
occurrences of one reference in the original query block, never a string
literal or an identically spelled reference in another block.

The frozen Lookup.safe criterion checks a concrete bag. Eligibility of a
plan using a cached edge is a separate question. A positive row count
alone is not a proof of the multiplicity bound.
-/
set_option autoImplicit false
namespace EngineeringLookupDispatch
open PostSQLFix.ScopeCTE.Scope
open PostSQLFix.Contracts.Lookup

abbrev Keys := List (Option Nat)
def overlap (left right : Keys) : Nat :=
  left.countP fun k => !(matching id right k).isEmpty

def snapshot (left right : Keys) :=
  Lean.Json.mkObj [("left",Lean.toJson left),("right",Lean.toJson right),
    ("safe",Lean.toJson (safe id id left right)),
    ("eligible",Lean.toJson (safe id id left right && overlap left right > 0)),
    ("joined",Lean.toJson (leftJoin id id left right).length),
    ("matched",Lean.toJson (overlap left right))]

def profiles : List Lean.Json :=
  [[some 1,some 1,some 2,some 3],[none,some 2],[none],[some 3],[]].flatMap fun l =>
    [[some 1,some 2,none,none],[some 1,some 1,some 2],[some 1,some 2,some 7,some 7],
     [none,none],[]].map fun r => snapshot l r

theorem evidence_is_not_safety :
    let l : Keys := [some 1,none]
    let r : Keys := [some 1,some 1]
    0 < overlap l r ∧ overlap l r ≤ l.length ∧ safe id id l r = false := by decide

def leftCols := ["a","b","id","item_key"]
def rightCols := ["id","c","d","dim_item_key"]

/-- Facts from a JOIN predicate's AST, never supplied by the proposer. -/
structure On where
  equality : Bool := true
  twoColumns : Bool := true
  inConjunction : Bool := true
  endpointsLocal : Bool := true
  involvesNewRole : Bool := true
  peerVisible : Bool := true
  peerKey : String := "item_key"
  repeated : Bool := false
  sameKeyAllSites : Bool := true

structure Request where
  block : Nat := 0
  owner : String := "x"
  name : String := "c"
  anchor : String := "x"
  existing : String := ""
  outerOwner : String := ""
  onSite : Option On := none
  star : Bool := false
  reserved : Bool := false
  capture : Bool := false
  hiddenByComma : Bool := false
  outputLabel : String := ""
  usesLabel : Bool := false
  qualifyId : Bool := false

def Request.ref (r : Request) := (if r.owner.isEmpty then "" else r.owner ++ ".") ++ r.name
def Request.here (r : Request) : Block :=
  (if r.anchor.isEmpty then [] else [(r.anchor,⟨0,leftCols⟩)]) ++
  (if r.existing.isEmpty then [] else [(r.existing,⟨1,rightCols⟩)])

def whereMissing (r : Request) :=
  let parents : Context := if r.outerOwner.isEmpty then [] else [[(r.outerOwner,⟨2,leftCols⟩)]]
  resolve r.owner r.name (r.here :: parents)

def localSite (r : Request) : Bool :=
  r.owner.isEmpty || match whereMissing r with
  | .missing i => i < 2
  | _ => false

def labelCollision (r : Request) :=
  r.owner.isEmpty && r.usesLabel && r.name == r.outputLabel

inductive Action where
  | lookup (anchor : String)
  | rebind (aliasName : String)
  | endpoint (name : String)
  deriving DecidableEq, Repr

def endpoint (r : Request) (a : On) (positive : Bool) : Option Action := do
  if !(a.equality && a.twoColumns && a.inConjunction && a.endpointsLocal &&
       a.involvesNewRole && a.peerVisible && positive) then none
  else
    let reverse := r.owner == r.anchor
    let expected := if reverse then "dim_item_key" else "item_key"
    let replacement := if reverse then "item_key" else "dim_item_key"
    if a.peerKey != expected then none
    else if a.repeated && (!a.sameKeyAllSites || !replacement.endsWith ("_" ++ r.name)) then none
    else some (.endpoint replacement)

def choose (strict : Bool) (r : Request) (matched rows : Nat) : Option Action :=
  let positive := 0 < matched && matched ≤ rows
  if strict && (!localSite r || labelCollision r) then none
  else match r.onSite with
  | some cond => endpoint r cond positive
  | none =>
    if r.star then none
    else if !r.existing.isEmpty && rightCols.contains r.name then some (.rebind r.existing)
    else if r.reserved || r.capture || !positive || !rightCols.contains r.name ||
            (strict && r.hiddenByComma) then none
    else some (.lookup r.anchor)

/-- A local rebind requires no edge; this property concerns new JOINs. -/
theorem lookup_guard (r : Request) (n m : Nat) (a : String)
    (h : choose true r n m = some (.lookup a)) :
    localSite r = true ∧ labelCollision r = false ∧ r.hiddenByComma = false ∧ 0 < n ∧ n ≤ m := by
  unfold choose at h
  dsimp only at h
  split at h
  · contradiction
  · rename_i allowed
    simp at allowed
    split at h
    · unfold endpoint at h
      simp only at h
      repeat' first | contradiction | split at h
      all_goals simp at h
    · split at h
      · contradiction
      split at h
      · simp at h
      split at h
      · contradiction
      rename_i guard
      simp at guard
      exact ⟨allowed.1,allowed.2,guard.2,Nat.pos_of_ne_zero guard.1.1.2.1,guard.1.1.2.2⟩

def quote (s : String) := "`" ++ s ++ "`"

def Action.dest (action : Action) (r : Request) : String :=
  match action with
  | .lookup _ => quote "u" ++ "." ++ quote r.name
  | .rebind a => quote a ++ "." ++ quote r.name
  | .endpoint n => r.owner ++ "." ++ quote n

def Action.kind : Action → String
  | .lookup _ => "LookupPlan"
  | .endpoint _ => "JoinKeyPlan"
  | .rebind _ => "RebindPlan"

def Action.joinSQL (action : Action) :=
  match action with
  | .lookup a => " LEFT JOIN `u` ON " ++ quote a ++ ".`item_key` = `u`.`dim_item_key`"
  | _ => ""

inductive Boundary where
  | clause
  | lock
  | hint (purpose : String)
  deriving DecidableEq

/-- The old scanner treated FOR in an index hint as a query-level FOR
and failed to stop at LOCK. Preserve all hint text when inserting a JOIN. -/
def place (strict : Bool) (mode : Boundary) (joinSql : String) :=
  match mode with
  | .clause => joinSql
  | .lock =>
    if strict then joinSql ++ " LOCK IN SHARE MODE" else " LOCK IN SHARE MODE" ++ joinSql
  | .hint purpose =>
    let hint := " FOR " ++ purpose ++ " (idx)"
    if strict then hint ++ joinSql else joinSql ++ hint

/-- @i marks one reference, #i the FROM insertion point for block i, and
!id a preexisting column that requires qualification. The parser obtains
these facts from the original query. Actual aliases and comments are never
handled by global substitution in the production code. -/
structure Case where
  label : String
  template : String
  issues : List Request := [{}]
  boundary : Boundary := .clause
  matched : Nat := 3
  rows : Nat := 4

def substitute (q : Case) (strict : Bool) (which : List Nat) (plan : Option Action) : String := Id.run do
  let mut s := q.template
  let mut joinBlock : Option Nat := none
  let mut owner := ""
  for (r,i) in q.issues.zipIdx do
    let selected := which.contains i
    let dest := if selected then (plan.map fun p => p.dest r).getD r.ref else r.ref
    s := s.replace ("@" ++ toString i) dest
    if selected then
      joinBlock := some r.block
      if r.qualifyId then owner := quote r.anchor ++ "."
  for n in [0,1] do
    let joinSql := if joinBlock == some n then (plan.map Action.joinSQL).getD "" else ""
    s := s.replace ("#" ++ toString n) (place strict q.boundary joinSql)
  return s.replace "!id" (owner ++ "id")

def groupable (r t : Request) (a b : Action) : Bool :=
  r.block == t.block && !r.owner.isEmpty && r.owner == t.owner &&
  r.ref != t.ref && r.qualifyId == t.qualifyId && decide (a = b) &&
  match a with | .endpoint _ => false | _ => true

def proposals (q : Case) (strict : Bool) : List (List Nat × Action) :=
  let opts := q.issues.zipIdx.filterMap fun (r,i) =>
    (choose strict r q.matched q.rows).map fun a => ([i],a)
  let batches := match q.issues,opts with
    | [r,s],[(_,a),(_,b)] => if groupable r s a b then [([0,1],a)] else []
    | _,_ => []
  batches ++ opts

def Case.expected (q : Case) (strict : Bool) :=
  (proposals q strict).map fun (indices,plan) =>
    (plan.kind, substitute q strict indices (some plan))

def Case.json (q : Case) :=
  Lean.Json.mkObj [("label",Lean.toJson q.label),
    ("sql",Lean.toJson (substitute q true [] none)),
    ("matched",Lean.toJson q.matched),("rows",Lean.toJson q.rows),
    ("legacy",Lean.toJson (q.expected false)),("reference",Lean.toJson (q.expected true))]

private def ordinary (name suffix : String) : Case :=
  {label := name,template := "SELECT @0 FROM t x#0" ++ suffix}

def positions : List Case :=
  [("plain",""),("semicolon",";"),("where"," WHERE x.a>0"),("group"," GROUP BY @0"),
   ("having"," HAVING x.a>1"),("window"," WINDOW w AS (PARTITION BY x.a)"),
   ("order"," ORDER BY x.a"),("limit"," LIMIT 3"),("offset"," LIMIT 1 OFFSET 1"),
   ("for-update"," FOR UPDATE"),("for-share"," FOR SHARE"),
   ("union"," UNION ALL SELECT y.c FROM u y"),("comment"," /* keep */ WHERE x.b=2")
  ].map (fun (name,suffix) => ordinary name suffix) ++
  [{label := "lock",template := "SELECT @0 FROM t x#0",boundary := .lock}] ++
  ["JOIN","ORDER BY","GROUP BY"].map fun s =>
    {label := "index-" ++ s,template := "SELECT @0 FROM t x FORCE INDEX#0 WHERE x.a>0",
     boundary := .hint s}

def simple : List Case :=
  [{label := "unqualified",template := "SELECT @0 FROM t x#0",issues := [{owner := ""}]},
   {label := "qualify",template := "SELECT !id,@0 FROM t x#0 WHERE !id>0 ORDER BY !id",
    issues := [{qualifyId := true}]},
   {label := "no-matches",template := "SELECT @0 FROM t x#0",matched := 0},
   {label := "impossible-overlap",template := "SELECT @0 FROM t x#0",matched := 5},
   {label := "absent-column",template := "SELECT @0 FROM t x#0",issues := [{name := "unknown"}]},
   {label := "star",template := "SELECT *,@0 FROM t x#0",issues := [{star := true}]},
   {label := "qualified-star",template := "SELECT x.*,@0 FROM t x#0",issues := [{star := true}]},
   {label := "repeated",template := "SELECT @0,@0 FROM t x#0 WHERE @0>0"},
   {label := "literal",template := "SELECT @0, 'x.c' AS note FROM t x#0 /* x.c */ WHERE @0>0"},
   {label := "batch",template := "SELECT @0,@1 FROM t x#0",issues := [{},{name := "d"}]},
   {label := "batch-rebind",template := "SELECT @0,@1 FROM t x JOIN u y ON x.item_key=y.dim_item_key",
    issues := [{existing := "y"},{existing := "y",name := "d"}]},
   {label := "rebind",template := "SELECT @0 FROM t x JOIN u y ON x.item_key=y.dim_item_key",
    issues := [{existing := "y"}]},
   {label := "cte-name",template := "WITH u AS (SELECT a FROM t) SELECT @0 FROM t x#0",
    issues := [{reserved := true}]},
   {label := "cte",template := "WITH q AS (SELECT @0 FROM t x#0) SELECT q.c FROM q"},
   {label := "comma-outside",template := "SELECT @0 FROM t x, t z#0 WHERE x.a=z.a",
    issues := [{hiddenByComma := true}]},
   {label := "comma-inside",template := "SELECT @0 FROM t z, t x#0 WHERE x.a=z.a"},
   {label := "ordinary-join",template := "SELECT @0 FROM t x JOIN t z#0 WHERE x.a=z.a"},
   {label := "ordinary-on",template := "SELECT @0 FROM t x JOIN t z ON x.a=z.a#0 WHERE x.a=z.a"}]

def nestedCases : List Case :=
  [{label := "captured-id",template := "SELECT @0 FROM t x#0 WHERE EXISTS (SELECT 1 WHERE id>0)",
    issues := [{block := 1,capture := true}]},
   {label := "local-id",template := "SELECT @0 FROM t x#1 WHERE EXISTS (SELECT 1 FROM t z WHERE id>0)",
    issues := [{block := 1}]},
   {label := "outer-lookup",template := "SELECT x.b FROM t x WHERE EXISTS (SELECT @0 FROM t z#0 WHERE z.a=x.a)",
    issues := [{anchor := "z",outerOwner := "x"}]},
   {label := "outer-rebind",template := "SELECT x.b FROM t x WHERE EXISTS (SELECT @0 FROM u z WHERE z.id=x.id)",
    issues := [{anchor := "",outerOwner := "x",existing := "z"}]},
   {label := "shadow",template := "SELECT x.b FROM t x WHERE EXISTS (SELECT @0 FROM t x#0 WHERE x.a>0)",
    issues := [{outerOwner := "x"}]},
   {label := "two-scopes",template := "SELECT @1 FROM t x#1 WHERE EXISTS (SELECT @0 FROM t x#0)",
    issues := [{outerOwner := "x"},{block := 1}]},
   {label := "two-attributes",template := "SELECT @1 FROM t x#1 WHERE EXISTS (SELECT @0 FROM t x#0)",
    issues := [{outerOwner := "x",name := "d"},{block := 1}]}]

def labelCases : List Case :=
  [("order"," ORDER BY @0"),("having"," HAVING @0>1"),("group"," GROUP BY @0"),
   ("other"," ORDER BY x.a"),("only","")].map fun (label,suffix) =>
   {label := "output-" ++ label,
    template := "SELECT x.a AS c FROM t x#0 WHERE @0>1" ++ suffix,
    issues := [{owner := "",outputLabel := "c",usesLabel := suffix.contains "@0"}]}

private def keyCase (label expr : String) (onSite : On := {}) : Case :=
  {label := "on-" ++ label, template := "SELECT x.b FROM t x JOIN u y ON " ++ expr,
   issues := [{owner := "y",name := "bad",existing := "y",onSite := some onSite}]}

def keyCases : List Case :=
  [keyCase "direct" "x.item_key=@0",keyCase "right" "@0=x.item_key",
   keyCase "paren" "(x.item_key=@0) AND x.a>0",
   keyCase "or" "x.item_key=@0 OR x.a=0" {inConjunction := false},
   keyCase "different" "x.item_key<>@0" {equality := false},
   keyCase "expr" "COALESCE(x.item_key,0)=@0" {twoColumns := false},
   keyCase "bad-peer" "x.b=@0" {peerKey := "b"},
   keyCase "literal" "1=@0" {twoColumns := false},
   keyCase "same" "y.c=@0" {endpointsLocal := false},
   {label := "on-reverse",template := "SELECT x.b FROM t x JOIN u y ON @0=y.dim_item_key",
    issues := [{owner := "x",name := "bad",existing := "y",onSite := some {peerKey := "dim_item_key"}}]},
   {label := "on-repeated",template := "SELECT @0 FROM t x JOIN u y ON x.item_key=@0",
    issues := [{owner := "y",name := "item_key",existing := "y",onSite := some {repeated := true}}]},
   {label := "on-no-suffix",template := "SELECT @0 FROM t x JOIN u y ON x.item_key=@0",
    issues := [{owner := "y",name := "bad",existing := "y",onSite := some {repeated := true}}]},
   {label := "on-disagree",template := "SELECT @0 FROM t x JOIN u y ON x.item_key=@0 JOIN t z ON z.a=@0",
    issues := [{owner := "y",name := "item_key",existing := "y",
                onSite := some {repeated := true,sameKeyAllSites := false}}]},
   {label := "on-prior-only",template := "SELECT x.b FROM t x JOIN u y ON x.a=y.id JOIN t z ON x.item_key=@0",
    issues := [{owner := "y",name := "bad",existing := "y",onSite := some {involvesNewRole := false}}]},
   {label := "on-forward",template := "SELECT x.b FROM t x JOIN u y ON z.item_key=@0 JOIN t z ON x.a=z.a",
    issues := [{owner := "y",name := "bad",existing := "y",onSite := some {peerVisible := false}}]}]

def corpus := positions ++ simple ++ nestedCases ++ labelCases ++ keyCases
def dump : IO Unit :=
  IO.println (Lean.Json.mkObj [("cases",Lean.toJson (corpus.map Case.json)),
                               ("snapshots",Lean.toJson profiles)]).compress

/-! Executable witnesses use the same source declarations as the SQL
fixtures. liveness and monitor authority remain separate checks. -/
private def outerUse : Request := {anchor := "z",outerOwner := "x"}
private def shadowed : Request := {outerOwner := "x"}
private def aliased : Request := {owner := "",outputLabel := "c",usesLabel := true}

theorem correlated_counterexample :
    whereMissing outerUse = .missing 2 ∧ choose false outerUse 3 4 = some (.lookup "z") ∧
    choose true outerUse 3 4 = none ∧ whereMissing shadowed = .missing 0 ∧
    choose true shadowed 3 4 = some (.lookup "x") := by decide

theorem output_counterexample :
    choose false aliased 3 4 = some (.lookup "x") ∧
    choose true aliased 3 4 = none ∧
    choose true {aliased with usesLabel := false} 3 4 = some (.lookup "x") := by decide

theorem preserve_hint (purpose j : String) :
    place true (.hint purpose) j = place true (.hint purpose) "" ++ j := by
  simp [place]

theorem preserve_lock (j : String) :
    place true .lock j = j ++ place true .lock "" := by
  simp [place]

#guard (choose true {existing := "z"} 0 4).isSome
#guard (choose true {hiddenByComma := true} 3 4).isNone
#guard (choose false {hiddenByComma := true} 3 4).isSome
#guard (choose true {capture := true} 3 4).isNone
#guard (choose true {star := true} 3 4).isNone
#guard (choose true {reserved := true} 3 4).isNone
#guard (choose true {} 5 4).isNone
#guard (choose true {} 0 4).isNone
#guard profiles.length == 25
#guard corpus.length == 62

end EngineeringLookupDispatch
