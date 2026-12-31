import Mixed
set_option autoImplicit false
namespace AbstractAC.Mixed
inductive Fault where
  | source | name | typeMismatch
  deriving DecidableEq, Repr
structure Offer where
  fromQ : Query
  clock : Nat
  toQ : Query
  steps : Script
  retained : List Fault
  deriving DecidableEq, Repr

def present (x : Query) : Fault → Prop
  | .source => x.joined = false
  | .name => x.expr = .missing
  | .typeMismatch => x.expr ≠ .typed
def reports (x : Query) : List Fault :=
  (if x.joined then [] else [.source]) ++ match x.expr with
    | .missing => [.name,.typeMismatch]
    | .bound => [.typeMismatch]
    | .typed => []
def text (x : Query) := if x = t then "typed" else "other"
def demo : Instance Query Offer Fault Op Loc Val where
  job := ⟨"input",q,Offer.toQ,text,2,6⟩
  plan _ a := a.steps
  contract := spec
  checks := checks
  originalError := present q .source
  valid x := x.filter = true
  fault := present
  source s a := s.here = a.fromQ ∧ s.spent = a.clock
  links x a := ∀ f, f ∈ a.retained ↔ present x f ∧ present a.toQ f
  receipt s sql := s.here = t ∧ sql = "typed"
  failed := !q.joined
  analyze x := if x.filter then some (reports x) else none
  current p a := a.clock == p.spent && a.fromQ == p.here
  paired x a :=
    let both := (reports x).filter (reports a.toQ).contains
    a.retained.all both.contains && both.all a.retained.contains
  observed p sql := sql == "typed" && p.here == t

def one : Offer := ⟨q,0,t,good,[]⟩
def partialOffer : Offer := ⟨q,0,b,added ++ bound,[.typeMismatch]⟩
def finish : Offer := ⟨b,1,t,typed,[]⟩
def unsafeOffer : Offer := {one with steps := added ++ bound ++ repairedClash ++ typed}
def lateOffer : Offer := {one with steps := added ++ bound ++ late}
def again : Offer := {one with clock := 1}
def batch := AC.monitor demo.job (services demo)
def agreesWithSpec := AC.Accept demo.job (meaning demo)

structure RunTargets : Prop where
  instanceLaws : AdapterLaws demo
  accepts : agreesWithSpec [one] "typed" ∧ agreesWithSpec [partialOffer,finish] "typed"
  noHiddenDamage : ¬agreesWithSpec [unsafeOffer] "typed" ∧ ¬agreesWithSpec [lateOffer] "typed"
  atomicRetry : batch [unsafeOffer,again] = some "typed" ∧ batch [unsafeOffer,one] = none
  noTransfer : batch [lateOffer] = none ∧ batch [partialOffer,finish] = some "typed"
  exactCharge : batch [unsafeOffer,{lateOffer with clock := 1},{one with clock := 2}] = none
  rejectedCarry : batch [{partialOffer with retained := []},finish] = none
end AbstractAC.Mixed
