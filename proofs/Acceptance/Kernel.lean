import Monitor
import Composition
set_option autoImplicit false

namespace AbstractAC
open AC
variable {Q A F R L V : Type}

/-- The offer type carries the plan witness. No search completeness assumption.
    Two different witnesses for the same target may be different offers. -/
structure Instance (Q A F R L V : Type) where
  job : Job Q A
  plan : Q → A → Plan Q R
  contract : Contract Q R L V
  checks : LocalChecks Q R L
  originalError : Prop
  valid : Q → Prop
  fault : Q → F → Prop
  source : Prefix Q → A → Prop
  links : Q → A → Prop
  receipt : Prefix Q → String → Prop
  failed : Bool
  analyze : Q → Option (List F)
  current : Point Q F → A → Bool
  paired : Q → A → Bool
  observed : Point Q F → String → Bool

variable (i : Instance Q A F R L V)

def meaning : Meaning Q A F :=
  ⟨i.originalError,i.valid,i.fault,i.source,
   fun q a => PlanSpec.Legal i.contract q (i.job.target a) (i.plan q a),
   i.links,i.receipt⟩

def services [DecidableEq Q] : Services Q A F :=
  ⟨i.failed,i.analyze,i.current,
   fun q a => Check.plan i.checks q (i.job.target a) (i.plan q a),
   i.paired,i.observed⟩

/-- The raw shape of a cursor stamp. Includes arbitrary repeated or
    nondecreasing histories. It imposes no semantic no-return invariant. -/
def stampHistory [DecidableEq F] : List Q → Q → Option (List F)
  | [], _ => some []
  | q::qs, t => do
    let h ← stampHistory qs q
    let a ← i.analyze q
    let b ← i.analyze t
    return h ++ a.eraseDups.filter (fun f => !b.eraseDups.contains f)

def encodes [DecidableEq F] (s : Prefix Q) (p : Point Q F) :=
  p.here = s.here ∧ p.commits = s.earlier.length ∧ p.retries = s.retries ∧
  p.spent = s.spent ∧ stampHistory i s.earlier s.here = some p.retired

/-- No premise mentions plan correctness, monitor decisions, termination,
    preservation through a trace, or an already accepted candidate. -/
structure AdapterLaws [DecidableEq F] : Prop where
  entry : i.failed = true ↔ i.originalError
  domain : ∀ q, (∃ xs, i.analyze q = some xs) ↔ i.valid q
  identity : ∀ q xs f, i.analyze q = some xs → (f ∈ xs ↔ i.fault q f)
  stamp : ∀ s p a, encodes i s p → (i.current p a = true ↔ i.source s a)
  migration : ∀ q a, i.valid q → i.valid (i.job.target a) →
    (i.paired q a = true ↔ i.links q a)
  execution : ∀ s p, i.originalError → encodes i s p → i.valid s.here →
    s.here ≠ i.job.root → i.job.text s.here ≠ i.job.original →
    (i.observed p (i.job.text s.here) = true ↔ i.receipt s (i.job.text s.here))

/- A separate description of reached attempts using only the executable
    interfaces. No appeal to AC.permitted or AC.continuous. -/
variable [DecidableEq Q] [DecidableEq F]
def openBudget (p : Point Q F) := p.retries < i.job.k ∧ p.spent < i.job.limit
def install (p : Point Q F) (t : Q) (old next : List F) : Point Q F :=
  ⟨t,p.retired ++ old.eraseDups.filter (fun f => !next.eraseDups.contains f),
   p.commits+1,0,p.spent+1⟩

/-- Ghost log of consumed offers, including failures. A refusal records no
    grant. The overapproximation can charge any refusal, so safety below
    cannot depend on assuming the proposer or search picked a good order. -/
inductive Paid : Prefix Q → Point Q F → List A → Prop
  | start (xs) (entry : i.failed = true) (ok : i.analyze i.job.root = some xs)
      (dirty : xs ≠ []) :
      Paid ⟨[],i.job.root,0,0⟩ ⟨i.job.root,[],0,0,0⟩ []
  | refuse {s p xs} (a : A) (prev : Paid s p xs)
      (openNow : openBudget i p) (dirty : ∃ fs, i.analyze p.here = some fs ∧ fs ≠ []) :
      Paid (miss s) {p with retries := p.retries+1, spent := p.spent+1} (xs ++ [a])
  | take {s p xs} (a : A) (old next : List F) (prev : Paid s p xs)
      (openNow : openBudget i p) (src : i.current p a = true)
      (oldReport : i.analyze p.here = some old)
      (newReport : i.analyze (i.job.target a) = some next)
      (down : next.eraseDups.length < old.eraseDups.length)
      (safe : ∀ f ∈ next, f ∉ p.retired)
      (planOK : (services i).edit p.here a = true)
      (linkOK : i.paired p.here a = true)
      (terminal : next = [] → i.job.text (i.job.target a) ≠ i.job.original ∧
        i.observed (install p (i.job.target a) old next) (i.job.text (i.job.target a)) = true) :
      Paid (takeStep s (i.job.target a)) (install p (i.job.target a) old next) (xs ++ [a])

def Interval (s : Prefix Q) :=
  ∀ newer middle older a b c f,
    s.here :: s.earlier = newer ++ a :: (middle ++ b :: older) →
    c ∈ older → i.fault a f → i.fault c f → i.fault b f

/-- Audited semantic transitions, in reverse order. Existential witnesses
    must occur in order in the consumed stream. Rejections are not edits. -/
inductive Audited : List Q → List A → Prop
  | start : Audited [i.job.root] []
  | skip {qs xs} (a : A) (prev : Audited qs xs) : Audited qs (xs ++ [a])
  | take {q qs xs} (a : A) (prev : Audited (q::qs) xs)
      (legal : PlanSpec.Legal i.contract q (i.job.target a) (i.plan q a))
      (link : i.links q a) (down : fewer (meaning i) q (i.job.target a)) :
      Audited (i.job.target a :: q :: qs) (xs ++ [a])

def Published (xs : List A) (sql : String) :=
  i.originalError ∧ sql ≠ i.job.original ∧
  ∃ charged rest s, xs = charged ++ rest ∧
    Audited i (s.here :: s.earlier) charged ∧ s.earlier ≠ [] ∧
    s.spent = charged.length ∧ s.spent ≤ i.job.limit ∧
    i.valid s.here ∧ (∀ f, ¬i.fault s.here f) ∧ Interval i s ∧
    sql = i.job.text s.here ∧ i.receipt s sql

structure RuntimeTargets : Prop where
  history : ∀ s p xs, Paid i s p xs → encodes i s p ∧ p.retired.Nodup ∧
    ∀ f, f ∈ p.retired ↔ (∃ q ∈ s.earlier, i.fault q f) ∧ ¬i.fault s.here f
  continuous : ∀ s p xs, Paid i s p xs → Interval i s
  audit : ∀ s p xs, Paid i s p xs → Audited i (s.here :: s.earlier) xs
  noLoop : ∀ s p xs, Paid i s p xs → (s.here :: s.earlier).Nodup
  budget : ∀ s p xs initial now, Paid i s p xs →
    i.analyze i.job.root = some initial → i.analyze p.here = some now →
    p.spent = xs.length ∧ p.retries ≤ i.job.k ∧ p.spent ≤ i.job.limit ∧
    p.commits + now.eraseDups.length ≤ initial.eraseDups.length ∧
    p.spent ≤ i.job.k * initial.eraseDups.length
  suffix : ∀ s p xs old rest sql, Paid i s p xs → i.analyze p.here = some old →
    old ≠ [] → (replay i.job (services i) p old.eraseDups rest = some sql ↔
      wins i.job (meaning i) s rest sql)
  realized : ∀ xs sql, monitor i.job (services i) xs = some sql →
    ∃ s p used rest, xs = used ++ rest ∧ Paid i s p used ∧
      i.analyze p.here = some [] ∧ i.job.text p.here = sql ∧ i.observed p sql = true
  safeOutput : ∀ xs sql, monitor i.job (services i) xs = some sql → Published i xs sql

/-- Universal exact acceptance. The rule type can be a sum of arbitrary
    parameterized families. No Binding, AST, SQL engine or plan theorem here. -/
def ExactAcceptance : Prop :=
  ∀ (Q A F R L V : Type) [DecidableEq Q] [DecidableEq F] (e : Instance Q A F R L V),
    RuleLaws e.contract e.checks → AdapterLaws e →
    ∀ xs sql, monitor e.job (services e) xs = some sql ↔ Accept e.job (meaning e) xs sql

def Runtime : Prop :=
  ∀ (Q A F R L V : Type) [DecidableEq Q] [DecidableEq F] (e : Instance Q A F R L V),
    RuleLaws e.contract e.checks → AdapterLaws e → RuntimeTargets e
end AbstractAC
