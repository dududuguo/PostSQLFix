import Fidelity.Path
import Fidelity.Ledger
set_option autoImplicit false
namespace Fidelity.Negative
open Suite PostSQLFix.Transport FrontierLab Recovery
structure RequestKey where
  sourceText : String
  candidateText : String
  mode : Bool
  epoch : Nat
  executor : Nat
  proposal : Offer
  receipt : Option ProofOfRun
  deriving DecidableEq
structure Query where
  data : Ledger.Data
  request : RequestKey
  ancestors : List Nat
  src : Nat
  dst : Nat
def fact (q : Query) : Cache.Fact :=
  ⟨Ledger.view q.data,q.request.proposal,q.request.receipt⟩
def cursor (q : Query) : Fidelity.Path.Cursor := ⟨Ledger.view q.data,q.ancestors⟩
def input (q : Query) : Fidelity.Path.Input :=
  ⟨q.src,q.dst,⟨q.request.proposal,q.request.receipt⟩⟩
def decideStep (E : Environment) (q : Query) := Fidelity.Path.step E (cursor q) (input q)
def compatibleKey (p q : Query) :=
  p.request == q.request && Ledger.le p.data q.data
def inEpoch (E : Environment) (q : Query) :=
  q.request.epoch == E.snapshot && q.request.executor == E.executor
inductive Status where
  | accepted | unavailable | stale | repeatState | structural | unknown
  deriving DecidableEq
structure Entry where
  query : Query
  status : Status
def eligible (E : Environment) (e : Entry) :=
  e.status == .structural && inEpoch E e.query &&
    (stagePlan E (Ledger.view e.query.data) e.query.request.proposal).isNone
def build (E : Environment) (xs : List Entry) := (xs.filter (eligible E)).map Entry.query
def hit (cs : List Query) (q : Query) := cs.any fun p => compatibleKey p q
def Safe (E : Environment) (cs : List Query) := Cache.Trust E (cs.map fact)
def cached (E : Environment) (cs : List Query) (q : Query) :=
  if hit cs q then none else decideStep E q
structure Goals : Prop where
  exact : ∀ p q, compatibleKey p q = true ↔ p.request = q.request ∧
    Dominance.Sim (Ledger.view p.data) (Ledger.view q.data)
  lift : ∀ p q, compatibleKey p q → Cache.Covers (fact p) (fact q)
  trans : ∀ a b c, compatibleKey a b → compatibleKey b c → compatibleKey a c
  structural : ∀ E e, eligible E e → ∀ r,
    accept E (Ledger.view e.query.data) e.query.request.proposal r = none
  quarantine : ∀ E e, e.status ≠ .structural → eligible E e = false
  source : ∀ E xs q, q ∈ build E xs → inEpoch E q ∧ ∃ e ∈ xs, e.query = q ∧ e.status = .structural
  trust : ∀ E xs, Safe E (build E xs)
  combine : ∀ E xs ys, build E (xs ++ ys) = build E xs ++ build E ys
  witness : ∀ cs q, hit cs q → Cache.Hit (cs.map fact) (fact q)
  rejection : ∀ E cs q, Safe E cs → hit cs q → Cache.Bad E (fact q)
  noLoss : ∀ E cs q, Safe E cs → cached E cs q = decideStep E q
  receiptIndependent : ∀ E xs q, hit (build E xs) q → ∀ r,
    accept E (Ledger.view q.data) q.request.proposal r = none
  changedMode : ∀ p q, p.request.mode ≠ q.request.mode → compatibleKey p q = false
  changedText : ∀ p q, p.request.candidateText ≠ q.request.candidateText → compatibleKey p q = false
  expired : ∀ E xs q, inEpoch E q = false → hit (build E xs) q = false
  revalidate : ∀ E F xs, Safe F (build F xs) ∧
    (∀ q ∈ build E xs, E.snapshot ≠ F.snapshot → q ∉ build F xs)
  permutation : ∀ E xs ys, xs.Perm ys → ∀ q, hit (build E xs) q = hit (build E ys) q
  pathOnly : ∃ E q, decideStep E q = none ∧ ¬ Cache.Bad E (fact q) ∧
    (decideStep E {q with ancestors := []}).isSome
end Fidelity.Negative
