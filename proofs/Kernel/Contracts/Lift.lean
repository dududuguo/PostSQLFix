import PostSQLFix

/-! A restricted lift of OUTER(INNER(x)) to a single consumed CTE.
    The source fragment has two distinct relation roles, one equijoin,
    an ordered conjunction of filters, a grouping key and a single result.
    No denotation is assigned to the invalid nested aggregate. -/
set_option autoImplicit false
namespace PostSQLFix.Contracts.Lift

inductive Side where
  | left | right
  deriving DecidableEq, Repr

structure Col where
  side : Side
  name : String
  deriving DecidableEq, Repr

inductive JoinKind where
  | inner | left
  deriving DecidableEq, Repr

inductive Agg where
  | sum | avg | count
  deriving DecidableEq, Repr

structure Support where
  leftTable : String
  rightTable : String
  kind : JoinKind
  leftKey : String
  rightKey : String
  filters : List (Col × Nat) -- conjunction of column > literal
  deriving DecidableEq, Repr

structure Nested where
  src : Support
  groupKey : Col
  innerAgg : Agg
  arg : Col
  outerAgg : Agg
  output : String
  deriving DecidableEq, Repr

structure Lifted where
  cte : String
  src : Support
  groupKey : Col
  innerAgg : Agg
  arg : Col
  exportName : String
  fromName : String
  useName : String
  outerAgg : Agg
  output : String
  deriving DecidableEq, Repr

-- All names are already normalized. The CTE exports one aggregate, not the group key.
def construct (q : Nested) (s a : String) : Lifted :=
  ⟨s,q.src,q.groupKey,q.innerAgg,q.arg,a,s,a,q.outerAgg,q.output⟩

def fresh (q : Nested) (s a : String) : Bool :=
  s != "" && a != "" && s != q.src.leftTable && s != q.src.rightTable

def check (q : Nested) (t : Lifted) : Bool :=
  fresh q t.cte t.exportName && decide (construct q t.cte t.exportName = t)

def Legal (q : Nested) (t : Lifted) : Prop :=
  t.cte ≠ "" ∧ t.exportName ≠ "" ∧ t.cte ≠ q.src.leftTable ∧
  t.cte ≠ q.src.rightTable ∧ t.fromName = t.cte ∧ t.useName = t.exportName ∧
  t.src = q.src ∧ t.groupKey = q.groupKey ∧ t.innerAgg = q.innerAgg ∧
  t.arg = q.arg ∧ t.outerAgg = q.outerAgg ∧ t.output = q.output

abbrev Catalog := String → List String

/-- Stable physical identity includes role, so self-join references stay distinct. -/
structure Fault where
  table : String
  role : Side
  name : String
  deriving DecidableEq, Repr

def origin (s : Support) (c : Col) : Fault :=
  ⟨if c.side = .left then s.leftTable else s.rightTable, c.side, c.name⟩

def refs (s : Support) (g x : Col) : List Col :=
  [⟨.left,s.leftKey⟩, ⟨.right,s.rightKey⟩, g, x] ++ s.filters.map Prod.fst

def unresolved (db : Catalog) (s : Support) (g x : Col) : List Fault :=
  (refs s g x).map (origin s) |>.filter fun f => !(db f.table).contains f.name

inductive Key where
  | binding (f : Fault)
  | nesting
  | badSource
  | badExport
  deriving DecidableEq, Repr

def bindings (db : Catalog) (s : Support) (g x : Col) : Finset Key :=
  ((unresolved db s g x).map Key.binding).toFinset

def before (db : Catalog) (q : Nested) : Finset Key :=
  insert .nesting (bindings db q.src q.groupKey q.arg)

def after (db : Catalog) (t : Lifted) : Finset Key :=
  let b := bindings db t.src t.groupKey t.arg
  let v := if t.cte = t.fromName then b else insert .badSource b
  if t.exportName = t.useName then v else insert .badExport v

inductive Query where
  | nested (q : Nested)
  | lifted (t : Lifted)
  deriving DecidableEq

def env (db : Catalog) : Env Query Key Unit Unit where
  analyze
    | .nested q => some (before db q)
    | .lifted t => some (after db t)
  candidateOps
    | .nested _ => {()}
    | .lifted _ => ∅
  enumerate _ _ _ := [{()}]
  planCheck
    | .nested q, .lifted t, _ => check q t
    | _, _, _ => false

def ExactContract : Prop := ∀ q t, check q t = true ↔ Legal q t

def RoleSeparation : Prop :=
  ∀ s name, origin s ⟨.left,name⟩ ≠ origin s ⟨.right,name⟩

def Transport : Prop :=
  ∀ db q t, check q t = true →
    after db t = (before db q).erase .nesting ∧
    (after db t).card + 1 = (before db q).card ∧
    ∀ f, Key.binding f ∈ after db t ↔ Key.binding f ∈ before db q

/-- A lift may leave unresolved input references. Only nesting is retired. -/
def GateIff : Prop :=
  ∀ db q t h, Disjoint (before db q) h →
    ((∃ L next, gate (env db) ⟨.nested q, before db q, h⟩
      (.candidate (.lifted t) ()) = .accept L next) ↔ Legal q t)

def ExactCommit : Prop :=
  ∀ db q t h, Disjoint (before db q) h → Legal q t →
    gate (env db) ⟨.nested q, before db q, h⟩ (.candidate (.lifted t) ()) =
      .accept {()} ⟨.lifted t, after db t, insert .nesting h⟩

def sample : Nested :=
  ⟨⟨"orders","accounts",.inner,"acct_id","account_id",[(⟨.right,"district_id"⟩,5)]⟩,
   ⟨.right,"account_id"⟩,.sum,⟨.left,"amount"⟩,.avg,"mean_total"⟩
def catalog : Catalog
  | "orders" => ["amount","account_id"]
  | "accounts" => ["account_id","district_id"]
  | _ => []
def good := construct sample "per_acct" "subtotal"
def missing := Key.binding ⟨"orders",.left,"acct_id"⟩
def dropped := {good with src := {good.src with filters := []}}
def unused := {good with fromName := "accounts"}

def Examples : Prop :=
  before catalog sample = {Key.nesting, missing} ∧ after catalog good = {missing} ∧
  gate (env catalog) ⟨.nested sample, before catalog sample, ∅⟩ (.candidate (.lifted good) ()) =
    .accept {()} ⟨.lifted good,{missing},{Key.nesting}⟩ ∧
  after catalog dropped = after catalog good ∧ check sample dropped = false ∧
  check sample unused = false ∧ check sample {good with useName := "other"} = false

def Targets : Prop :=
  ExactContract ∧ RoleSeparation ∧ Transport ∧ GateIff ∧ ExactCommit ∧ Examples

end PostSQLFix.Contracts.Lift
