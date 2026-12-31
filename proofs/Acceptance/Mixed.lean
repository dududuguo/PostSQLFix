import Kernel
set_option autoImplicit false

/- Tiny independent mixed-rule model, not a SQL parser. A JOIN supplies a
   missing source. Binding consumes that source. A cast may refine a bound
   expression. Changing the source role invalidates that binding. -/
namespace AbstractAC.Mixed
open Check PlanSpec
inductive Expr where
  | missing | bound | typed
  deriving DecidableEq, Repr
structure Query where
  joined : Bool
  role : Bool
  expr : Expr
  filter : Bool
  deriving DecidableEq, Repr
inductive Op where
  | add | bind | cast | redirect | preexistingCast
  deriving DecidableEq, Repr
inductive Loc where
  | source | owner | value | predicate
  deriving DecidableEq, Repr
abbrev Val := Sum Bool Expr
def read (q : Query) : Loc → Val
  | .source => .inl q.joined
  | .owner => .inl q.role
  | .value => .inr q.expr
  | .predicate => .inl q.filter

def spec : Contract Query Op Loc Val where
  read := read
  grant q o := o = .preexistingCast → q.joined = true
  writable _ o l :=
    (o = .add ∧ l = .source) ∨ (o = .redirect ∧ l = .owner) ∨
    (o ≠ .add ∧ o ≠ .redirect ∧ l = .value)
  effect x o t := match o with
    | .add => x.joined = false ∧ t.joined = true
    | .bind => x.joined = true ∧ x.expr = .missing ∧ t.expr = .bound
    | .cast | .preexistingCast => x.expr = .bound ∧ t.expr = .typed
    | .redirect => x.joined = true ∧ x.role ≠ t.role
  keep x o t := match o with
    | .add => t.joined = true
    | .bind => t.joined = true ∧ t.role = x.role ∧ t.expr ≠ .missing
    | .cast | .preexistingCast => t.expr = .typed
    | .redirect => t.joined = true

def checks : LocalChecks Query Op Loc where
  changes q t :=
    (if q.joined == t.joined then [] else [.source]) ++
    (if q.role == t.role then [] else [.owner]) ++
    (if q.expr == t.expr then [] else [.value]) ++
    (if q.filter == t.filter then [] else [.predicate])
  granted q o := q.joined || o != .preexistingCast
  writes _ o l := l == (match o with
    | .add => .source
    | .redirect => .owner
    | _ => .value)
  applyOK x o t := match o with
    | .add => !x.joined && t.joined
    | .bind => x.joined && x.expr == .missing && t.expr == .bound
    | .cast | .preexistingCast => x.expr == .bound && t.expr == .typed
    | .redirect => x.joined && x.role != t.role
  holds x o t := match o with
    | .add | .redirect => t.joined
    | .bind => t.role == x.role && t.expr != .missing && t.joined
    | .cast | .preexistingCast => t.expr == .typed

abbrev Script := Plan Query Op
def q : Query := ⟨false,false,.missing,true⟩
def j := {q with joined := true}
def b := {j with expr := Expr.bound}
def t := {b with expr := Expr.typed}
def r := {b with role := true}
def added : Script := [⟨.add,j⟩]
def bound : Script := [⟨.bind,b⟩]
def typed : Script := [⟨.cast,t⟩]
def good := added ++ bound ++ typed
def late : Script := [⟨.preexistingCast,t⟩]
def clash : Script := [⟨.redirect,r⟩]
def repairedClash : Script := clash ++ [⟨.redirect,b⟩]
def borrowed : Script := [⟨.add,{j with role := true}⟩,⟨.redirect,j⟩]
def dropped := {t with filter := false}
def tampered := added ++ bound ++ [⟨Op.cast,dropped⟩]

/-- Mutants weaken exactly one boundary at a time. -/
def pooled : LocalChecks Query Op Loc :=
  {checks with writes := fun _ _ l => l == .source || l == .owner}
def forgetPost : LocalChecks Query Op Loc :=
  {checks with holds := fun _ _ _ => true}
def regrant : LocalChecks Query Op Loc :=
  {checks with granted := fun _ _ => true}
def omitFilter : LocalChecks Query Op Loc :=
  {checks with changes := fun x y => (checks.changes x y).filter (· != .predicate)}

structure Targets : Prop where
  localLaws : RuleLaws spec checks
  dependent : plan checks q b bound = false ∧ plan checks q t good = true
  sharedSlot : Legal spec j b bound ∧ Legal spec b t typed ∧ Legal spec j t (bound ++ typed)
  compositeFailure : Legal spec q b (added ++ bound) ∧ Legal spec b r clash ∧
    ¬Legal spec q r (added ++ bound ++ clash)
  temporaryLoss : Local spec q (added ++ bound ++ repairedClash) ∧
    plan checks q b (added ++ bound ++ repairedClash) = false
  hidden : last q borrowed = j ∧ plan checks q j added = true ∧
    plan checks q j borrowed = false
  mint : Legal spec b t late ∧ ¬Legal spec q t (added ++ bound ++ late)
  missingDiff : plan omitFilter q dropped tampered = true ∧ ¬Legal spec q dropped tampered
  unionMutant : plan pooled q j borrowed = true ∧ ¬Legal spec q j borrowed
  postMutant : plan forgetPost q b (added ++ bound ++ repairedClash) = true
  menuMutant : plan regrant q t (added ++ bound ++ late) = true
end AbstractAC.Mixed
