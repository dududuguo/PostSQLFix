import Proofs.ScopeCTE.Recursive
import Proofs.ScopeCTE.Exports
import Proofs.ScopeCTE.Scope
import Proofs.Contracts.Lift

/-!
Engineering tests for MySQL 8.0.28 on a case-folding server. Inputs are
small SQL syntax trees rendered to inline fixtures. The projection,
single-slot gate and lift contract are the frozen paper definitions.
A separate check covers the additional MySQL syntax at their boundaries.
Only the fixture fragment is modeled. SQL parsing and execution are
independently tested by compare_cte_remainder_lean.py.
-/
set_option autoImplicit false
namespace EngineeringCTERemainder
open PostSQLFix PostSQLFix.ScopeCTE

structure Test where
  group : String
  label : String
  legacy : String
  checked : String
  src : String
  dst : String := "-"
  finish : String := "-"
  oracle : String := "-"

/-! ## Repeated lexical shadowing and direct CTE exports -/
namespace Hidden
open PostSQLFix.ScopeCTE.Exports

def name (n : Nat) (side : Bool) := (if side then "x" else "y") ++ toString n

/-- The two columns carry different roles, even though the CTE binder
and physical field labels recur in every nested block. -/
def source : Schema :=
  [("x0",⟨"t",.left,"a"⟩), ("y0",⟨"t",.right,"a"⟩)]

def layers (depth : Nat) : List Layer :=
  (List.range depth).map fun i =>
    [(name (i+1) true, name i false), (name (i+1) false, name i true)]

def atUse (depth : Nat) (col : String) : Option Contracts.Lift.Fault :=
  readOut source (layers depth) col

theorem lineage (d : Nat) (s : Schema) (col : String)
    (h : run source (layers d) = some s) :
    atUse d col = (trace col (layers d)).bind (unique source) := by
  simp only [atUse, readOut, h, Option.bind_some]
  exact Proofs.lineage source (layers d) s h col

def body : Nat → String → String
  | 0, use => use
  | n+1, use =>
    let project := s!"SELECT q.y{n},q.x{n} FROM q"
    let block := s!"WITH q(x{n+1},y{n+1}) AS ({project}) SELECT * FROM ({use}) d{n+1}"
    body n block

def sql (d : Nat) (col : String) : String :=
  let nested := body d s!"SELECT q.{col} FROM q"
  s!"WITH q(x0,y0) AS (SELECT 31,42) SELECT * FROM ({nested}) d"

def check (d : Nat) (col : String) : String :=
  match run source (layers d) with
  | none => "invalid"
  | some schema =>
    let block : Scope.Block := [("q",⟨d,schema.map Prod.fst⟩)]
    match Scope.resolve "q" col [block,[("q",⟨0,["x0","y0"]⟩)]] with
    | .bound _ _ => "ok"
    | _ => "missing"

def corpus : List Test := [1,2,3,4,7].flatMap fun d =>
  [name d true,name d false,name (d-1) true,name (d-1) false].map fun col =>
    let oracle := match atUse d col with
      | none => "1054"
      | some f => if f.role == .left then "left" else "right"
    ⟨"shadow",s!"{d}-{col}",check d col,check d col,sql d col,"-","-",oracle⟩

#guard check 7 "x6" == "missing"
#guard (atUse 7 "x7").map Contracts.Lift.Fault.role == some .right
#guard (atUse 4 "x4").map Contracts.Lift.Fault.role == some .left
end Hidden

/-! ## Header-only repair at two producers named q -/
namespace Header

abbrev Names := List String
def tooLong : Names := ["x","y","z"]
def expected : Names := ["x","y"]

structure Edit where
  label : String
  outer : Names
  inner : Names
  other : Bool := false

/-- A suffix edit must leave every shared leading position unchanged.
Two labels are required because each producer projects exactly two slots. -/
def valid (names : Names) : Bool :=
  names == tooLong || names == expected

def verdict (e : Edit) : String :=
  if e.other || !(valid e.outer && valid e.inner) then "R"
  else match (e.outer == expected, e.inner == expected) with
    | (true,true) => "T"
    | (false,false) => "R"
    | _ => "P"

def header (names : Names) :=
  if names.isEmpty then "q" else "q(" ++ String.intercalate "," names ++ ")"

def sql (readOuter : Bool) (a b : Names) (other := false) :=
  let producer := if readOuter then "SELECT q.x,q.y FROM q" else "SELECT 3,4"
  let terms := if other then "q.y,r.chosen" else "q.x,r.chosen"
  s!"WITH {header a} AS (SELECT 1,2), r AS (WITH {header b} AS ({producer}) " ++
    s!"SELECT q.x AS chosen FROM q) SELECT {terms} FROM q JOIN r ON 1=1"

def cases : List Edit :=
  [⟨"outer",expected,tooLong,false⟩,⟨"inner",tooLong,expected,false⟩,
   ⟨"both",expected,expected,false⟩,⟨"consumer",expected,expected,true⟩,
   ⟨"swap",["y","x"],expected,false⟩,⟨"rename",expected,["x","z"],false⟩,
   ⟨"short",expected,["x"],false⟩,⟨"same",tooLong,tooLong,false⟩,
   ⟨"duplicate",["x","x"],expected,false⟩,⟨"drop",[],expected,false⟩]

def corpus : List Test := [true,false].flatMap fun through =>
  cases.map fun e =>
    ⟨"header",s!"{through}-{e.label}", verdict e,verdict e,sql through tooLong tooLong,
     sql through e.outer e.inner e.other,sql through expected expected,
     if through then "copied" else "independent"⟩
end Header

/-! ## Session normalization before the frozen linear recursive gate -/
namespace Slot
open PostSQLFix.ScopeCTE.Recursive

def start : Query := {sample with bound := 4}

def normalize (q : Query) : Query :=
  {q with
    name := q.name.toLower
    source := q.source.toLower
    binder := q.binder.toLower
    terms := q.terms.map (fun e => {e with qualifier := e.qualifier.toLower})}

def verdict (s t : Query) (i : Nat) : String :=
  match gate env ⟨s,faults s,∅⟩ (.candidate t i) with
  | .reject _ => "R"
  | .accept _ u => if u.V = ∅ then "T" else "P"

theorem acceptedLegal (s t : Query) (i : Nat) (hs : Interface s)
    (accepted : verdict s t i ≠ "R") : Legal s t i := by
  apply (Proofs.gateExact s t i ∅ hs (by simp)).mp
  unfold verdict at accepted
  cases h : gate env ⟨s,faults s,∅⟩ (.candidate t i) with
  | reject why => simp [h] at accepted
  | accept L u => exact ⟨L,u,rfl⟩

def sql (q : Query) (outerRef : String) : String :=
  let names := String.intercalate "," q.cols
  let seeds := String.intercalate "," (q.seeds.map toString)
  let op := if q.mode == .all then "ALL" else "DISTINCT"
  let terms := String.intercalate "," (q.terms.map fun e => s!"{e.qualifier}.{e.column}+{e.delta}")
  s!"WITH RECURSIVE {q.name}({names}) AS (SELECT {seeds} UNION {op} SELECT {terms} " ++
    s!"FROM {q.source} {q.binder} WHERE {q.binder}.{q.guardCol}<{q.bound}) SELECT * FROM {outerRef}"

structure Edit where
  label : String
  index : Nat
  dst : Query
  generic : Bool

def edits (s : Query) : List Edit :=
  let a := fixAt s 0
  let b := fixAt s 1
  let upper := {a with terms := [⟨"W","n",1⟩,⟨"old","cost",2⟩]}
  [⟨"first",0,a,true⟩,⟨"second",1,b,true⟩,⟨"both",0,fixAt a 1,true⟩,
   ⟨"case",0,upper,true⟩,⟨"anchor",0,{a with seeds := [3,1]},false⟩,
   ⟨"delta",0,{a with terms := [⟨"w","n",2⟩,⟨"old","cost",2⟩]},false⟩,
   ⟨"guard",1,{b with bound := 5},false⟩,
   ⟨"wrong",0,{a with terms := [⟨"w","cost",1⟩,⟨"old","cost",2⟩]},false⟩]

/-- A strict spelling check caused a fall-through to the general binding
plan, which could rewrite multiple slots when the producer name differed
only by case. The reference branch normalizes *before* dispatch. -/
def row (s : Query) (outerRef : String) (e : Edit) : Test :=
  let label := s!"{s.name}-{s.source}-{outerRef}-{e.label}"
  let current := verdict (normalize s) (normalize e.dst) e.index
  let old := if s.name == s.source && outerRef == s.name then verdict s e.dst e.index
    else if e.generic then (if e.label == "both" then "T" else "P") else "R"
  let final := fixAt e.dst (if e.index == 0 then 1 else 0)
  ⟨"slot",label,old,current,sql s outerRef,sql e.dst outerRef,sql final outerRef,"walk"⟩

def corpus : List Test :=
  [("walk","walk","walk"), ("WALK","walk","walk"), ("walk","WALK","walk"),
   ("walk","walk","WALK"), ("walk","WALK","WALK")].flatMap fun (decl,src,consumer) =>
    let s := {start with name := decl, source := src}
    (edits s).map (row s consumer)

#guard verdict start (fixAt (fixAt start 0) 1) 0 == "R"
#guard verdict start (fixAt start 0) 0 == "P"
end Slot

/-! ## Recursive SELECT versus UNION-level clauses -/
namespace Member

inductive Position where
  | plain | leftLead | rightLead | leftNullable | rightNullable
  deriving DecidableEq

inductive Suffix where
  | plain | order | limitRows | both | unary | topOrder | topLimit
  deriving DecidableEq

inductive Form where
  | ordinary | unique | grouped | window | aggregate | nested
  deriving DecidableEq

structure SelectArm where
  label : String
  position : Position := .plain
  filterRule : String := " WHERE q.n<2"
  suffix : Suffix := .plain
  form : Form := .ordinary

def nullable (a : SelectArm) :=
  a.position == .leftNullable || a.position == .rightNullable

def label (a : SelectArm) (legacy : Bool) : String :=
  if a.form == .nested then "REFERENCE"
  else if [.grouped,.window,.aggregate].contains a.form then "AGGREGATE"
  else if a.suffix == .topOrder then "ORDER"
  else if legacy then "ok"
  else if a.form == .unique then "DISTINCT"
  else if [.order,.both].contains a.suffix then "ORDER"
  else if a.suffix == .limitRows then "LIMIT"
  else if nullable a && a.filterRule.isEmpty then "OUTER"
  else "ok"

def oracle (a : SelectArm) : String :=
  match label a false with
  | "ok" => "valid"
  | "DISTINCT" | "ORDER" | "LIMIT" => "1235"
  | "OUTER" => "3576"
  | _ => "error"

def body (a : SelectArm) : String :=
  let x := "(SELECT 1 n) x"
  let join := match a.position with
    | .plain => "q"
    | .leftLead => s!"q LEFT JOIN {x} ON q.n=x.n"
    | .rightLead => s!"{x} RIGHT JOIN q ON q.n=x.n"
    | .leftNullable => s!"{x} LEFT JOIN q ON q.n=x.n"
    | .rightNullable => s!"q RIGHT JOIN {x} ON q.n=x.n"
  let ordinary := s!"SELECT q.n+1 FROM {join}{a.filterRule}"
  let core := match a.form with
    | .ordinary => ordinary
    | .unique => s!"SELECT DISTINCT q.n+1 FROM {join}{a.filterRule}"
    | .grouped => ordinary ++ " GROUP BY q.n"
    | .window => "SELECT ROW_NUMBER() OVER() FROM q WHERE FALSE"
    | .aggregate => "SELECT COUNT(q.n) FROM q WHERE FALSE"
    | .nested => "SELECT 1 WHERE FALSE AND EXISTS (SELECT 1 FROM q)"
  match a.suffix with
  | .plain => core
  | .order => s!"({core} ORDER BY q.n)"
  | .limitRows => s!"({core} LIMIT 1)"
  | .both => s!"({core} ORDER BY q.n LIMIT 1)"
  | .unary => s!"({core})"
  | .topOrder => core ++ " ORDER BY n"
  | .topLimit => core ++ " LIMIT 2"

def cases : List SelectArm :=
  [{label := "plain"}, {label := "plain-paren", suffix := .unary},
   {label := "top-order", suffix := .topOrder}, {label := "top-limit", suffix := .topLimit},
   {label := "arm-order", suffix := .order}, {label := "arm-limit", suffix := .limitRows},
   {label := "arm-both", suffix := .both}, {label := "arm-distinct", form := .unique},
   {label := "grouped", form := .grouped}, {label := "window", form := .window},
   {label := "aggregate", form := .aggregate}, {label := "nested", form := .nested},
   {label := "lead-left", position := .leftLead}, {label := "lead-right", position := .rightLead},
   {label := "nullable-left", position := .leftNullable, filterRule := ""},
   {label := "nullable-right", position := .rightNullable, filterRule := ""},
   {label := "bounded-left", position := .leftNullable},
   {label := "bounded-right", position := .rightNullable},
   {label := "false-left", position := .leftNullable, filterRule := " WHERE FALSE"},
   {label := "false-right", position := .rightNullable, filterRule := " WHERE FALSE"}]

def corpus : List Test :=
  ["ALL","DISTINCT"].flatMap fun op =>
    cases.map fun a =>
      let src := s!"WITH RECURSIVE q(n) AS (SELECT 1 UNION {op} {body a}) SELECT * FROM q"
      ⟨"member",op ++ "-" ++ a.label,label a true,label a false,src,"-","-",oracle a⟩

#guard label {label := "arm",suffix := .both} false == "ORDER"
#guard label {label := "overall",suffix := .topLimit} false == "ok"
end Member

/-! ## Single-export lifts. The boundary must remain in the local namespace. -/
namespace LiftedUse
open PostSQLFix.Contracts.Lift

inductive Form where
  | unqualified | qualified | database | catalog | foreign | replacement
  deriving DecidableEq, Repr

def localUse (f : Form) : Bool := f != .database && f != .catalog
def binding (f : Form) : Bool := f != .foreign

def source (missingKey : Bool) : Nested :=
  let leftKey := if missingKey then "missing" else "a"
  ⟨⟨"t","u",.inner,leftKey,"a",[(⟨.right,"c"⟩,5)]⟩,⟨.right,"a"⟩,
    .sum,⟨.left,"b"⟩,.avg,"result"⟩

def projected (q : Nested) (f : Form) : Lifted :=
  {construct q "g" "n" with useName := if f == .replacement then "z" else "n"}

def allowed (q : Nested) (f : Form) (legacy : Bool) : Bool :=
  (legacy || localUse f) && binding f && check q (projected q f)

theorem localCommit (q : Nested) (f : Form) (db : Catalog)
    (h : allowed q f false = true) :
    localUse f = true ∧ after db (projected q f) = (before db q).erase .nesting := by
  simp only [allowed, Bool.false_or, Bool.and_eq_true] at h
  exact ⟨h.1.1,(Proofs.transport_legal ((Proofs.exactContract _ _).mp h.2)).1⟩

def verdict (missingKey : Bool) (f : Form) (legacy : Bool) : String :=
  if allowed (source missingKey) f legacy then (if missingKey then "P" else "T") else "R"

def reference (f : Form) (aliasName : String) : String :=
  match f with
  | .unqualified => "n"
  | .qualified => aliasName ++ ".n"
  | .database => "bad." ++ aliasName ++ ".n"
  | .catalog => "acme.bad." ++ aliasName ++ ".n"
  | .foreign => "unknown_name.n"
  | .replacement => aliasName ++ ".z"

def fromSQL (missingKey : Bool) :=
  let field := (source missingKey).src.leftKey
  s!" FROM t x JOIN u y ON x.{field}=y.a WHERE y.c>5 GROUP BY y.a"

def moved (derived missingKey : Bool) (f : Form) :=
  let piece := "SELECT SUM(x.b) AS n" ++ fromSQL missingKey
  let use := s!"SELECT AVG({reference f "g"}) AS result FROM "
  if derived then use ++ "(" ++ piece ++ ") AS g"
  else "WITH g AS (" ++ piece ++ ") " ++ use ++ "g"

def corpus : List Test :=
  [true,false].flatMap fun derived =>
    [true,false].flatMap fun hasFault =>
      [Form.unqualified,.qualified,.database,.catalog,.foreign,.replacement].map fun f =>
        let src := "SELECT AVG(SUM(x.b)) AS result" ++ fromSQL hasFault
        ⟨"lift",s!"{derived}-{hasFault}-{reprStr f}",verdict hasFault f true,verdict hasFault f false,
         src,moved derived hasFault f,moved derived false f,"lifted"⟩

#guard allowed (source true) .database true
#guard !allowed (source true) .database false
#guard allowed (source true) .qualified false
end LiftedUse

/-! ## Negative domain tests. Leaving a fragment is not a SQL error.
These cases exercise only the adapter and witness checkers. No negative
shape probe is submitted to an engine. -/
namespace Boundary

open PostSQLFix.ScopeCTE.Recursive

def bit (b : Bool) := if b then "1" else "0"

def mask (xs : Finset Nat) := (if 0 ∈ xs then 1 else 0) + (if 1 ∈ xs then 2 else 0)

def slotCode (q : Query) : String :=
  if shape q then s!"{mask (faults q)}/{mask (plans q)}" else "outside"

private def s := Slot.start
private def exact := fixAt (fixAt s 0) 1

/-- Syntax inside the paper language. The immutable definitions derive
the output width, the bad positions, and which of them have repairs. -/
def inSyntax : List Test :=
  let variants : List (String × Query) :=
    [("all-resolved",exact), ("one-resolved",fixAt s 0), ("all-bad",s),
     ("missing-name",{s with terms := [⟨"w","z",1⟩,⟨"w","cost",2⟩]}),
     ("both-bad",{s with terms := [⟨"old","z",1⟩,⟨"old","cost",2⟩]}),
     ("repeat",{s with terms := [⟨"old","n",1⟩,⟨"old","n",2⟩]}),
     ("duplicate",{s with cols := ["n","n"]}),
     ("unguarded",{s with guardCol := "z"}), ("other-table",{s with source := "u"}),
     ("short-seed",{s with seeds := [1]}),
     ("short-step",{s with terms := [⟨"w","n",1⟩]}),
     ("wide-step",{s with terms := s.terms ++ [⟨"w","n",1⟩]})]
  variants.map fun (tag,q) =>
    ⟨"slotBound",tag,slotCode q,slotCode q,Slot.sql q "walk","-","-","-"⟩

/-- Syntactic variations with no representation as Recursive.Query.
Declining this specialization leaves the general checker in control. -/
def alternatives : List Test :=
  let src := Slot.sql s "walk"
  let mutations :=
    [("no-with", "WITH RECURSIVE", "WITH"),
     ("extra-cte", "WITH RECURSIVE ", "WITH RECURSIVE spare AS (SELECT 1), "),
     ("outer-filter", "* FROM walk","* FROM walk WHERE n>0"),
     ("outer-pair","* FROM walk","n,cost FROM walk"),
     ("outer-named","* FROM walk","n FROM walk"),
     ("outer-alias","* FROM walk","x.* FROM walk x"),
     ("no-header","walk(n,cost)","walk"),
     ("empty-slot","walk(n,cost)","walk(n,``)"),
     ("outer-absent","* FROM walk","*"),
     ("outer-database","* FROM walk","* FROM db.walk"),
     ("outer-other","* FROM walk","* FROM other"),
     ("set-limit","w.n<4)","w.n<4 LIMIT 2)"),
     ("set-more","0,1 UNION","0,1 UNION ALL SELECT 0,1 UNION"),
     ("anchor-distinct","SELECT 0,1","SELECT DISTINCT 0,1"),
     ("anchor-signed","SELECT 0,1","SELECT -1,1"),
     ("anchor-text","SELECT 0,1","SELECT '0',1"),
     ("arm-distinct","SELECT old.n","SELECT DISTINCT old.n"),
     ("arm-source","FROM walk w","FROM (SELECT 1 AS n) w"),
     ("arm-no-source","FROM walk w ",""),
     ("arm-rename","FROM walk w","FROM walk w(p,r)"),
     ("guard-none"," WHERE w.n<4",""),
     ("guard-comparison","w.n<4","w.n<=4"),
     ("guard-nonnumeric","w.n<4","w.n<w.cost"),
     ("guard-computed","w.n<4","w.n+1<4"),
     ("guard-unqualified","w.n<4","n<4"),
     ("guard-wrong-role","w.n<4","x.n<4"),
     ("term-op","old.n+1","old.n-1"),
     ("term-delta","old.n+1","old.n+old.cost"),
     ("term-literal","old.n+1","1+1"),
     ("term-unqualified","old.n+1","n+1"),
     ("term-db","old.n+1","db.old.n+1")]
  mutations.map fun (tag,a,b) =>
    ⟨"slotBound",tag,"outside","outside",src.replace a b,"-","-","-"⟩

/-- The required edit witness is absent when either the old source or
the replacement departs from the one-CTE, single-aggregate boundary. -/
def lifts : List Test :=
  let src := "SELECT AVG(SUM(x.b)) AS result" ++ LiftedUse.fromSQL false
  let dst := LiftedUse.moved false false .qualified
  let cases :=
    [("two-statements",src ++ "; SELECT 1",dst),
     ("union-source",src ++ " UNION ALL SELECT 1",dst),
     ("two-outputs",src.replace " AS result" " AS result,1",dst),
     ("two-output-target",src,dst.replace " AS result" " AS result,1"),
     ("derived-input",src.replace "t x" "(SELECT * FROM t) x",dst),
     ("base-database",src.replace "t x" "db.t x",dst),
     ("new-database",src,dst.replace "t x" "db.t x"),
     ("column-database",src.replace "x.a=" "db.x.a=",dst),
     ("role-missing",src.replace "x.a=" "z.a=",dst),
     ("duplicate-source",src.replace "JOIN u" "JOIN t",dst),
     ("source-free","SELECT AVG(SUM(1)) AS result",dst),
     ("extra-reader",src,dst ++ " JOIN t ON t.a=g.n"),
     ("different-consumer",src,dst.replace "FROM g" "FROM t g"),
     ("child-union",src,dst.replace "GROUP BY y.a)" "GROUP BY y.a UNION ALL SELECT 1)"),
     ("filter-subquery",src.replace "y.c>5" "y.c>(SELECT 5)",dst),
     ("project-nested",src,dst.replace "AVG(g.n)" "AVG(SUM(g.n))"),
     ("outer-expression",src,dst.replace "AVG(g.n)" "AVG(g.n+1)"),
     ("old-simple",src.replace "AVG(SUM(x.b))" "AVG(x.b)",dst),
     ("wrong-inner",src,dst.replace "SUM(x.b)" "SUM(x.a)"),
     ("wrong-column-scope",src,dst.replace "SUM(x.b)" "SUM(z.b)"),
     ("hidden-label",src,dst.replace "SUM(x.b)" "2+2,SUM(x.b)"),
     ("duplicate-label",src,dst.replace "SUM(x.b)" "y.a AS N,SUM(x.b)"),
     ("source-unchanged-predicate",src,dst.replace "y.c>5" "y.c>4"),
     ("ambiguous-reader",src,dst.replace "AS n" "AS n,y.a AS n")]
  cases.map fun (tag,a,b) => ⟨"liftBound",tag,"R","R",a,b,"-","-"⟩

/-- Legacy membership-only fallback is tested separately from width
validation. These rows use unambiguous export names on both paths. -/
def caches : List Test :=
  let cases :=
    [("header","WITH g(m,n) AS (SELECT * FROM t) SELECT * FROM g","m,n"),
     ("set","WITH g AS (SELECT t.* FROM t UNION ALL SELECT u.* FROM u) SELECT * FROM g","a,b"),
     ("wildcard","WITH g AS (SELECT y.* FROM t x JOIN u y ON x.a=y.a) SELECT * FROM g","a,c"),
     ("mixed","WITH g AS (SELECT x.b,y.* FROM t x JOIN u y ON x.a=y.a) SELECT * FROM g","a,b,c"),
     ("explicit","WITH g AS (SELECT x.b AS p,y.c AS r FROM t x JOIN u y ON x.a=y.a) SELECT * FROM g","p,r"),
     ("chained","WITH d AS (SELECT * FROM t), g AS (SELECT d.* FROM d) SELECT * FROM g","a,b"),
     ("derived","SELECT * FROM (SELECT 1 AS one,2 AS two) g","one,two"),
     ("join-using","WITH g AS (SELECT * FROM t JOIN u USING(a)) SELECT * FROM g","a,b,c"),
     ("natural","WITH g AS (SELECT * FROM t NATURAL JOIN u) SELECT * FROM g","a,b,c"),
     ("case-fold","WITH g AS (SELECT X.* FROM t AS x) SELECT * FROM g","a,b")]
  cases.map fun (tag,sql,names) => ⟨"exports",tag,names,names,sql,"-","-","-"⟩

def corpus := inSyntax ++ alternatives ++ lifts ++ caches
end Boundary

def corpus := Hidden.corpus ++ Header.corpus ++ Slot.corpus ++ Member.corpus ++ LiftedUse.corpus ++
  Boundary.corpus

def dump : IO Unit := do
  for r in corpus do
    IO.println (String.intercalate "\t" [r.group,r.label,r.legacy,r.checked,r.src,r.dst,r.finish,r.oracle])

#guard Boundary.corpus.length == 77
#guard corpus.length == 221
end EngineeringCTERemainder
