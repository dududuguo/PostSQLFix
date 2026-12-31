import Fidelity.Negative
set_option autoImplicit false
namespace Fidelity.Machine
open Suite PostSQLFix.Transport FrontierLab Recovery
open Negative
structure State where
  point : Fidelity.Path.Cursor
  bill : Bills
  accepted : List Session
  charges : List Nat
def fits (s : State) (q : Query) := cursor q = s.point
abbrev Judge := Query → Option Fidelity.Path.Cursor
def applyResult (s : State) (q : Query) (b : Bills) (r : Option Fidelity.Path.Cursor) : State :=
  match r with
  | none => {s with bill := b, charges := q.src::s.charges}
  | some p => ⟨p,b,p.session::s.accepted,q.src::s.charges⟩
/-- On a cache hit preserve the virtual charge. None from debit stops the audit. -/
def tick (l : Limits) (judge : Judge) (s : State) (q : Query) := do
  let b ← debit l s.bill q.src
  return applyResult s q b (judge q)
def scan (l : Limits) (judge : Judge) (s : State) (xs : List Query) :=
  xs.foldlM (tick l judge) s
inductive Linked (E : Environment) (l : Limits) : State → List Query → State → Prop
  | nil (s) : Linked E l s [] s
  | cons {s u t q xs} : fits s q → tick l (decideStep E) s q = some u →
      Linked E l u xs t → Linked E l s (q::xs) t
def ids (xs : List Query) := xs.map Query.src
def route (xs : List Query) := (xs.map Query.dst).toFinset
def hits (cs : List Query) (xs : List Query) := xs.filter (hit cs)
structure Goals : Prop where
  tickExact : ∀ E cs l s q, Safe E cs → tick l (cached E cs) s q = tick l (decideStep E) s q
  arbitrary : ∀ E cs l s xs, Safe E cs → scan l (cached E cs) s xs = scan l (decideStep E) s xs
  billing : ∀ l judge s xs, (scan l judge s xs).map State.bill = Meter.pay l s.bill (ids xs)
  history : ∀ l judge s xs t, scan l judge s xs = some t →
    t.charges = (ids xs).reverse ++ s.charges ∧ s.accepted.IsSuffix t.accepted
  replay : ∀ E l s xs t, Linked E l s xs t → scan l (decideStep E) s xs = some t
  prefixRun : ∀ E l s xs ys t, Linked E l s (xs ++ ys) t ↔
    ∃ u, Linked E l s xs u ∧ Linked E l u ys t
  determinism : ∀ E l s xs t u, Linked E l s xs t → Linked E l s xs u → t = u
  cachedReplay : ∀ E l s xs t log, Linked E l s xs t →
    scan l (cached E (build E log)) s xs = some t
  sound : ∀ E l s xs t, Linked E l s xs t → Recovery.Path E s.point.session t.point.session
  ancestor : ∀ E l s xs t, Linked E l s xs t → s.point.visited ⊆ t.point.visited
  descent : ∀ E l s xs t, Linked E l s xs t →
    t.accepted.length + (active t.point.session.ledger).card ≤
    s.accepted.length + (active s.point.session.ledger).card
  savings : ∀ E l s xs t cs, Linked E l s xs t → Safe E cs →
    t.accepted.length + (hits cs xs).length ≤ s.accepted.length + xs.length
  allHits : ∀ E l s xs t cs, Linked E l s xs t → Safe E cs →
    hits cs xs = xs → t.point = s.point ∧ t.accepted = s.accepted
  fixedBudget : ∀ E l s xs t, Linked E l s xs t → valid l s.bill →
    valid l t.bill ∧ t.bill.spent = s.bill.spent + xs.length ∧ t.bill.trials = s.bill.trials + xs.length
  counts : ∀ E l s xs t, Linked E l s xs t →
    ∀ k, t.bill.used k = s.bill.used k + (ids xs).count k
  regression : ∀ E l s xs t, Linked E l s xs t → synced E s.point.session →
    Disjoint (active t.point.session.ledger) s.point.session.ledger.history
  terminal : ∀ E l s xs t, Linked E l s xs t → active s.point.session.ledger = ∅ →
    t.point = s.point
  noFreeRetry : ∀ E l s xs t q cs, Linked E l s xs t → Safe E cs →
    hit cs q → t.bill.used q.src = l.perState → scan l (cached E cs) s (xs ++ [q]) = none
end Fidelity.Machine
