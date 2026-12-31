import Kernel
import SQLTop
set_option autoImplicit false
namespace AbstractAC.FirstBinding
open P0 P0.Spec AC.SQL
inductive Rule where
  | bind
  deriving Repr, DecidableEq
inductive Place where
  | header | body
  deriving Repr, DecidableEq
abbrev Header := Bool × List String × Nat × List String
abbrev Body := List Layer × List Source × List Ref
inductive Value where
  | header (xs : List Header)
  | body (xs : List Body)
  deriving Repr, DecidableEq

/-- Observation of both locations determines the whole query. Only body
    can be written. Header includes table order and immutable clause shapes. -/
def read (q : Query) : Place → Value
  | .header => .header (q.map fun b =>
      (b.correlated,b.skeleton,b.refs.length,b.sources.map Source.table))
  | .body => .body (q.map fun b => (b.layers,b.sources,b.refs))

def policy (d : Driver) : Contract Query Rule Place Value where
  read := read
  grant q _ := Supported d.db q
  writable _ _ l := l = .body
  effect q _ t := Supported d.db q ∧ Supported d.db t ∧
    Paired (fun x y => ∃ r, Reads q x r ∧ Reads t y r) (sites q) (sites t)
  keep q _ t := Supported d.db q ∧ Supported d.db t ∧
    Paired (fun x y => ∀ r, Reads q x r → ¬Missing d.db r x.ref.field →
      Reads t y r ∧ y.ref.field = x.ref.field) (sites q) (sites t)

def checks (d : Driver) : LocalChecks Query Rule Place where
  changes q t := [Place.header,.body].filter fun l => read q l != read t l
  granted q _ := Eval.supported d.db q
  writes _ _ l := l == .body
  applyOK q _ t :=
    Eval.supported d.db q && Eval.supported d.db t &&
    (sites q).length == (sites t).length &&
    ((sites q).zip (sites t)).all fun (x,y) => Eval.referent q x == Eval.referent t y
  holds q _ t :=
    Eval.supported d.db q && Eval.supported d.db t &&
    (sites q).length == (sites t).length &&
    ((sites q).zip (sites t)).all fun (x,y) =>
      (Eval.broken d.db q x).isSome ||
      (x.ref.field == y.ref.field && Eval.referent q x == Eval.referent t y)

abbrev Binding := Instance Query Offer Fault Rule Place Value
def binding (d : Driver) : Binding :=
  let m := AC.SQL.meaning d
  let e := AC.SQL.services d
  { job := job d
    plan := fun _ a => [⟨.bind,a.target⟩]
    contract := policy d
    checks := checks d
    originalError := m.originalSqlError
    valid := m.supported
    fault := m.present
    source := m.source
    links := m.correspondence
    receipt := m.observedSuccess
    failed := e.failed
    analyze := e.analyze
    current := e.current
    paired := e.links
    observed := e.executed }

def run (d : Driver) := AC.monitor (job d) (AbstractAC.services (binding d))

/-- No assumption that P0, its adapter, or its prior top statement has
    already been proved. Reuse proved lemmas, never assume an upstream goal. -/
structure Targets : Prop where
  rules : ∀ d, RuleLaws (policy d) (checks d)
  adapter : ∀ d, AdapterLaws (binding d)
  frame : ∀ d q a, Supported d.db q → Supported d.db a.target →
    (PlanSpec.Legal (policy d) q a.target ((binding d).plan q a) ↔ FrameOK d.db q a.target)
  edit : ∀ d q a, Supported d.db q → Supported d.db a.target →
    (AbstractAC.services (binding d)).edit q a = Eval.frameOK d.db q a.target
  sameMeaning : ∀ d xs sql, AC.Accept (job d) (AbstractAC.meaning (binding d)) xs sql ↔
    Accepts d xs sql
  sameDecision : ∀ d xs, run d xs = decideSQL d xs
  firstInstance : ∀ d xs sql, run d xs = some sql ↔ Accepts d xs sql
  upstream : AC.SQL.ExactAcceptance
end AbstractAC.FirstBinding
