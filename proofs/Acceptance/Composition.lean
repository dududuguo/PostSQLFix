import Std
set_option autoImplicit false

/- Local interfaces. No SQL, analyzer, acceptance, plan correctness or
   history predicate occurs in a rule's proof obligations. -/
namespace AbstractAC
variable {Q R L V : Type}

/-- R includes all parameters of a rule instance. after is an untrusted
    intermediate query. The final query is supplied separately. -/
structure Atom (Q R : Type) where
  op : R
  after : Q
  deriving DecidableEq, Repr
abbrev Plan (Q R : Type) := List (Atom Q R)

structure Contract (Q R L V : Type) where
  read : Q → L → V
  grant : Q → R → Prop
  writable : Q → R → L → Prop
  effect : Q → R → Q → Prop
  keep : Q → R → Q → Prop

structure LocalChecks (Q R L : Type) where
  changes : Q → Q → List L
  granted : Q → R → Bool
  writes : Q → R → L → Bool
  applyOK : Q → R → Q → Bool
  holds : Q → R → Q → Bool

/-- Only local obligations. In particular there is no premise about
    composing plans or the behavior of a monitor. -/
structure RuleLaws (s : Contract Q R L V) (c : LocalChecks Q R L) : Prop where
  separates : ∀ x y, (∀ l, s.read x l = s.read y l) → x = y
  diff : ∀ x y l, l ∈ c.changes x y ↔ s.read x l ≠ s.read y l
  menu : ∀ q r, c.granted q r = true ↔ s.grant q r
  mask : ∀ q r l, c.writes q r l = true ↔ s.writable q r l
  action : ∀ x r y, c.applyOK x r y = true ↔ s.effect x r y
  post : ∀ x r y, c.holds x r y = true ↔ s.keep x r y

namespace PlanSpec
def last (q : Q) (p : Plan Q R) := (p.getLast?.map Atom.after).getD q

/-- Split at every occurrence, not just every distinct operator. Rights
    come from q. Preconditions and read dependencies use the actual input.
    Only keep obligations, not all transient effects, persist to the end. -/
def Local (s : Contract Q R L V) (q : Q) (p : Plan Q R) :=
  ∀ front a rest, p = front ++ a :: rest →
    let x := last q front
    s.grant q a.op ∧ s.effect x a.op a.after ∧
    (∀ l, s.read x l ≠ s.read a.after l → s.writable q a.op l) ∧
    s.keep x a.op a.after

def Survives (s : Contract Q R L V) (q : Q) (p : Plan Q R) :=
  ∀ front a middle b rest, p = front ++ a :: (middle ++ b :: rest) →
    s.keep (last q front) a.op b.after

def Legal (s : Contract Q R L V) (q t : Q) (p : Plan Q R) :=
  p ≠ [] ∧ last q p = t ∧ Local s q p ∧ Survives s q p

/-- Locations on which the persistent postcondition may depend, including
    indirect dependencies such as the owner of a qualified column. -/
def Supports (s : Contract Q R L V) (deps : Q → R → L → Prop) :=
  ∀ x r u v, (∀ l, deps x r l → s.read u l = s.read v l) →
    (s.keep x r u ↔ s.keep x r v)

def Independent (s : Contract Q R L V) (deps : Q → R → L → Prop)
    (q : Q) (p : Plan Q R) :=
  ∀ front a middle b rest, p = front ++ a :: (middle ++ b :: rest) →
    ∀ l, deps (last q front) a.op l → ¬ s.writable q b.op l
/-- Re-evaluate the second segment's actual writes against the ORIGINAL
    menu. A grant from the intermediate query cannot confer authority. -/
def Reauthorized (s : Contract Q R L V) (q mid : Q) (right : Plan Q R) :=
  ∀ front a rest, right = front ++ a :: rest →
    s.grant q a.op ∧ ∀ l, s.read (last mid front) l ≠ s.read a.after l →
      s.writable q a.op l

def Compatible (s : Contract Q R L V) (q : Q) (left right : Plan Q R) :=
  ∀ front a rest, left = front ++ a :: rest →
    ∀ b ∈ right, s.keep (last q front) a.op b.after
end PlanSpec

namespace Check
/-- Tentative microsteps are private to this fold. A failed fold produces
    no query, no history update and no externally visible grants. -/
structure Draft (Q R : Type) where
  tip : Q
  pending : List (Q × R)

def push (c : LocalChecks Q R L) (q : Q) (d : Draft Q R) (a : Atom Q R) :
    Option (Draft Q R) :=
  let checks := (d.tip,a.op) :: d.pending
  if c.granted q a.op && c.applyOK d.tip a.op a.after &&
      (c.changes d.tip a.after).all (c.writes q a.op) &&
      checks.all (fun k => c.holds k.1 k.2 a.after)
  then some ⟨a.after,checks⟩ else none

def compile (c : LocalChecks Q R L) (q : Q) (p : Plan Q R) :=
  p.foldlM (push c q) (⟨q,[]⟩ : Draft Q R)

def plan [DecidableEq Q] (c : LocalChecks Q R L) (q t : Q) (p : Plan Q R) :=
  !p.isEmpty && ((compile c q p).map Draft.tip == some t)
end Check

open PlanSpec Check
variable [DecidableEq Q]
structure CompositionTargets (s : Contract Q R L V) (c : LocalChecks Q R L) : Prop where
  exactPlan : ∀ q t p, plan c q t p = true ↔ Legal s q t p
  pending : ∀ q p d, compile c q p = some d →
    d.tip = last q p ∧ d.pending.length = p.length ∧
    ∀ x r, (x,r) ∈ d.pending ↔
      ∃ front a rest, p = front ++ a :: rest ∧ x = last q front ∧ r = a.op
  split : ∀ q p u, compile c q (p ++ u) =
    (compile c q p).bind (fun d => u.foldlM (push c q) d)
  atomic : ∀ q p u, compile c q p = none → compile c q (p ++ u) = none
  composeIff : ∀ q mid t left right,
    plan c q mid left = true → plan c mid t right = true →
    (plan c q t (left ++ right) = true ↔
      Reauthorized s q mid right ∧ Compatible s q left right)
  readonly : ∀ q t p, plan c q t p = true →
    (∀ a ∈ p, ∀ l, ¬s.writable q a.op l) → q = t
  netFrame : ∀ q t p, plan c q t p = true → ∀ l, s.read q l ≠ s.read t l →
    ∃ front a rest, p = front ++ a :: rest ∧ s.writable q a.op l ∧
      s.read (last q front) l ≠ s.read a.after l ∧ s.read a.after l = s.read t l
  noBorrow : ∀ q t front a rest l, ¬s.writable q a.op l →
    s.read (last q front) l ≠ s.read a.after l → plan c q t (front ++ a :: rest) = false
  noMint : ∀ q t front a rest, ¬s.grant q a.op → plan c q t (front ++ a :: rest) = false
  staleRead : ∀ q t front a rest, ¬s.effect (last q front) a.op a.after →
    plan c q t (front ++ a :: rest) = false
  finalPost : ∀ q t front a rest, plan c q t (front ++ a :: rest) = true →
    s.keep (last q front) a.op t
  noRestore : ∀ q t front a middle b rest, ¬s.keep (last q front) a.op b.after →
    plan c q t (front ++ a :: (middle ++ b :: rest)) = false
  independent : ∀ deps q p, Supports s deps → Independent s deps q p →
    Local s q p → p ≠ [] → plan c q (last q p) p = true
  conflictWitness : ∀ deps q p, Supports s deps → Local s q p → p ≠ [] →
    plan c q (last q p) p = false →
    ∃ front a middle b rest l, p = front ++ a :: (middle ++ b :: rest) ∧
      deps (last q front) a.op l ∧ s.writable q b.op l ∧
      s.read (last q (front ++ a :: middle)) l ≠ s.read b.after l

def Composition : Prop :=
  ∀ (Q R L V : Type) [DecidableEq Q] (s : Contract Q R L V) (c : LocalChecks Q R L),
    RuleLaws s c → CompositionTargets s c
end AbstractAC
