import Scenario
set_option autoImplicit false
namespace MC.Binding
open P0
structure Product where
  actual : P0.State
  oracle : Oracle
  deriving DecidableEq

inductive Mutation where
  | none | forget | unmetered | echo | trust
  deriving Repr, DecidableEq

def advance (m : Mode) (bug : Mutation) (s : P0.State) (a : Action) : P0.State :=
  let c := P0.Text.context (driver m)
  let offer := propose c s a
  match bug with
  | .none => P0.step c s offer
  | .unmetered => P0.step {c with k := c.k+1} s offer
  | .echo => P0.step (P0.Text.context (driver .rows)) s offer
  | .trust =>
    let repaired := {offer with proof := Eval.evidence c.db s.point.tip offer.target}
    P0.step c s repaired
  | .forget =>
    -- Erase only conflicting history from a tentative cursor and restamp.
    -- A failed transition must still leave the real history intact.
    let visible := Eval.active c.db offer.target
    let p := {s.point with history := s.point.history.filter (fun f => !visible.contains f)}
    let trial := {s with point := p}
    let result := P0.step c trial (propose c trial a)
    if result.point.commits > s.point.commits then result else P0.step c s offer

def asFault (f : String) : Fault := ⟨⟨0,0,"orders",0⟩,f⟩
def exactSet (xs : List Fault) (ys : List String) :=
  xs.length == ys.length && ys.all fun f => xs.contains (asFault f)

def inspect (m : Mode) (o : Oracle) (s : P0.State) : Option String := Id.run do
  let c := P0.Text.context (driver m)
  let p := s.point
  if p.tip != query o.tip then return some "query differs from independent transition"
  if p.retries != o.retries || p.spent != o.spent then return some "charged the wrong budget"
  if p.commits != o.earlier.length then return some "wrong committed count"
  if !exactSet (Eval.active c.db p.tip) (faults o.tip) then return some "wrong active identity"
  if !exactSet p.history o.retired then return some "committed history differs from query prefix"
  let ticket := (o.expectedResult m).map fun z => Receipt.mk (request c p) z
  if s.ticket != ticket then return some "wrong ticket, snapshot, source or result"
  if deliver c s s.ticket != (if ticket.isSome then query .clean else query .start) then
    return some "publication mismatch"
  return none

/-- Compare the one-offer output from the current cursor with the frozen
    abstract binding adapter. P0.step exposes internal state between offers. -/
def monitorAgrees (m : Mode) (v : Product) (a : Action) (o : Oracle) : Bool :=
  let d := driver m
  let p := v.actual.point
  let c := P0.Text.context d
  let i := AbstractAC.FirstBinding.binding d
  let offer := propose c v.actual a
  let result := if v.oracle.spent == 0 then AbstractAC.FirstBinding.run d [offer]
    else AC.replay i.job (AbstractAC.services i)
      ⟨p.tip,p.history,p.commits,p.retries,p.spent⟩ (Eval.active c.db p.tip) [offer]
  result == (if o.tip == .clean then some "candidate" else none)

def transition (m : Mode) (bug : Mutation) (v : Product) (a : Action) : Edge Product :=
  let (o,why) := predict m v.oracle a
  let s := advance m bug v.actual a
  let err := match inspect m o s with
    | some msg => some (why ++ " / " ++ msg)
    | none => if v.oracle.stopped m then
                if s == v.actual then none else some "terminal state changed"
              else if !monitorAgrees m v a o then some "abstract monitor disagrees on publication"
              else none
  ⟨⟨s,o⟩,why,err⟩

def describe (v : Product) : String :=
  let p := v.actual.point
  let h := String.intercalate "," (p.history.map (·.field))
  let tip := if p.tip == query v.oracle.tip then v.oracle.tip.name else
    ((alphabet.map Action.target).find? (fun t => query t == p.tip)).map Shape.name |>.getD "unknown"
  s!"tip={tip} expected={v.oracle.tip.name} history=[{h}] spent={p.spent} retry={p.retries} commits={p.commits} ticket={v.actual.ticket.isSome}"

def model (m : Mode) (bug := Mutation.none) : Model Product Action where
  name := match bug with
    | .none => m.name
    | .forget => "binding-forget"
    | .unmetered => "binding-budget"
    | .echo => "binding-echo"
    | .trust => "binding-trust"
  initial := ⟨P0.start (P0.Text.context (driver m)),{}⟩
  actions _ := alphabet
  label := Action.name
  describe := describe
  bucket v := s!"{v.oracle.tip.name}/{v.oracle.spent}/{v.oracle.retries}"
  step := transition m bug
end MC.Binding
