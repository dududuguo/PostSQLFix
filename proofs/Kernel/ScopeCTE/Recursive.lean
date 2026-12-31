import ScopeCTE.Scope

/-! One linear recursive CTE over integer slots.
WITH RECURSIVE name(cols) AS
  (SELECT seeds UNION [ALL] SELECT qualifier.column + delta, ...
   FROM name AS binder WHERE binder.guardCol < bound)
SELECT * FROM name

The recursive source occurs once. The anchor contains only literals.
We check the interface and repair a qualifier at one projection slot.
Neither termination of the SQL recursion nor equivalence of result bags
is a consequence of this structural contract. -/
set_option autoImplicit false
namespace PostSQLFix.ScopeCTE.Recursive

inductive Mode where
  | all | distinct
  deriving DecidableEq, Repr

structure Term where
  qualifier : String
  column : String
  delta : Nat
  deriving DecidableEq, Repr

structure Query where
  name : String
  cols : List String
  seeds : List Nat
  mode : Mode
  source : String
  binder : String
  terms : List Term
  guardCol : String
  bound : Nat
  deriving DecidableEq, Repr

def shape (q : Query) : Bool :=
  q.name != "" && q.binder != "" && q.name == q.source &&
  !q.cols.isEmpty && !q.cols.contains "" &&
  decide q.cols.Nodup && q.seeds.length == q.cols.length &&
  q.terms.length == q.cols.length && q.cols.contains q.guardCol

def Interface (q : Query) : Prop :=
  q.name ≠ "" ∧ q.binder ≠ "" ∧ q.source = q.name ∧
  q.cols ≠ [] ∧ "" ∉ q.cols ∧ q.cols.Nodup ∧
  q.cols.length = q.seeds.length ∧ q.cols.length = q.terms.length ∧
  q.guardCol ∈ q.cols

def resolves (q : Query) (e : Term) : Bool :=
  Scope.resolve e.qualifier e.column [[(q.binder,⟨0,q.cols⟩)]] == .bound 0 e.column

/-- Positions remain stable even if two slots contain identical expressions. -/
def faults (q : Query) : Finset Nat :=
  (List.range q.terms.length).toFinset.filter fun i =>
    (q.terms[i]?.map (resolves q)) = some false

def plans (q : Query) : Finset Nat :=
  (faults q).filter fun i => (q.terms[i]?.map (fun e => q.cols.contains e.column)) = some true

def fixAt (q : Query) (i : Nat) : Query :=
  match q.terms[i]? with
  | none => q
  | some e => {q with terms := q.terms.set i {e with qualifier := q.binder}}

def frame (q t : Query) : Prop :=
  t.name = q.name ∧ t.cols = q.cols ∧ t.seeds = q.seeds ∧ t.mode = q.mode ∧
  t.source = q.source ∧ t.binder = q.binder ∧ t.guardCol = q.guardCol ∧
  t.bound = q.bound ∧ t.terms.length = q.terms.length

/-- Slot-level specification independent of list update and plan enumeration. -/
def Legal (q t : Query) (i : Nat) : Prop :=
  Interface q ∧ frame q t ∧
  (∃ e, q.terms[i]? = some e ∧ e.qualifier ≠ q.binder ∧ e.column ∈ q.cols ∧
    t.terms[i]? = some {e with qualifier := q.binder}) ∧
  ∀ j, j ≠ i → t.terms[j]? = q.terms[j]?

def env : Env Query Nat Nat Nat where
  analyze q := if shape q then some (faults q) else none
  candidateOps := plans
  enumerate _ _ i := [{i}]
  planCheck q t L := decide (∃ i ∈ L, L = {i} ∧ t = fixAt q i)

def ShapeExact : Prop := ∀ q, shape q = true ↔ Interface q

def Detection : Prop := ∀ q, Interface q → ∀ i,
  i ∈ faults q ↔ ∃ e, q.terms[i]? = some e ∧
    (e.qualifier ≠ q.binder ∨ e.column ∉ q.cols)

def CandidateExact : Prop := ∀ q, Interface q → ∀ i t,
  (i ∈ plans q ∧ t = fixAt q i) ↔ Legal q t i

def Preservation : Prop := ∀ q t i, Legal q t i →
  Interface t ∧ faults t = (faults q).erase i ∧
  (faults t).card + 1 = (faults q).card ∧
  t.terms.map (fun e => (e.column,e.delta)) = q.terms.map (fun e => (e.column,e.delta))

def GateExact : Prop := ∀ q t i h, Interface q → Disjoint (faults q) h →
  ((∃ L next, gate env ⟨q,faults q,h⟩ (.candidate t i) = .accept L next) ↔ Legal q t i)

def ExactCommit : Prop := ∀ q t i h, Legal q t i → Disjoint (faults q) h →
  gate env ⟨q,faults q,h⟩ (.candidate t i) =
    .accept {i} ⟨t,(faults q).erase i,insert i h⟩

/-- The frame must survive any number of accepted edits, even partial repairs. -/
inductive Repairs : Query → Query → Prop
  | refl (q) : Repairs q q
  | step {q t u i} : Repairs q t → Legal t u i → Repairs q u

def PathFrame : Prop := ∀ q t, Repairs q t →
  frame q t ∧ faults t ⊆ faults q ∧
  ∀ i, i ∉ faults q → t.terms[i]? = q.terms[i]?

def sample : Query :=
  ⟨"walk",["n","cost"],[0,1],.all,"walk","w",
    [⟨"old","n",1⟩,⟨"old","cost",2⟩],"n",10⟩
def partialFix := fixAt sample 0
def fixed := fixAt partialFix 1
def tryFirst (t : Query) := gate env ⟨sample,faults sample,∅⟩ (.candidate t 0)

def Examples : Prop :=
  faults sample = {0,1} ∧ plans sample = {0,1} ∧
  tryFirst partialFix = .accept {0} ⟨partialFix,{1},{0}⟩ ∧
  gate env ⟨partialFix,{1},{0}⟩ (.candidate fixed 1) = .accept {1} ⟨fixed,∅,{0,1}⟩ ∧
  tryFirst fixed = .reject .noPlan ∧
  tryFirst {partialFix with bound := 100} = .reject .noPlan ∧
  tryFirst {partialFix with mode := .distinct} = .reject .noPlan ∧
  tryFirst {partialFix with source := "other"} = .reject .analysisFailure ∧
  tryFirst {partialFix with seeds := [0]} = .reject .analysisFailure ∧
  tryFirst {partialFix with terms := []} = .reject .analysisFailure

def Targets : Prop := ShapeExact ∧ Detection ∧ CandidateExact ∧ Preservation ∧
  GateExact ∧ ExactCommit ∧ PathFrame ∧ Examples

end PostSQLFix.ScopeCTE.Recursive
