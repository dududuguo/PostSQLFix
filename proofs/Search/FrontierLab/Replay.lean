import FrontierLab.Meter
set_option autoImplicit false
namespace FrontierLab.Replay
open Suite PostSQLFix.Transport Recovery

/- Fully specified authenticated event, before the join of the current
   SQL with the next attempt. None means no SQL was returned. Rejections
   are charged but not trusted as evidence of unrepairability. -/
structure Event where
  state : Nat
  number : Nat
  source : Tree
  draft : Option Tree
  grant : Option Attempt

structure Checkpoint where
  tip : Session
  parents : List Session
  cursor : Nat
  charges : List Nat
  seen : List (Nat × Nat)

structure Keys where
  state : Tree → Nat
  edit : Tree → Nat

def seed (s : Session) : Checkpoint := ⟨s,[],0,[],[]⟩
def edge (k : Keys) (s : Session) (t : Tree) := (k.state s.current,k.edit t)
def note (k : Keys) (s : Session) (e : Event) := e.draft.toList.map (edge k s)

def advance (k : Keys) (c : Checkpoint) (e : Event) (child : Option Session) : Checkpoint :=
  let ks := c.charges ++ [k.state c.tip.current]
  let es := c.seen ++ note k c.tip e
  match child with
  | none => ⟨c.tip,c.parents,c.cursor+1,ks,es⟩
  | some s => ⟨s,c.tip::c.parents,0,ks,es⟩

def step (E : Environment) (k : Keys) (limit : Nat) (c : Checkpoint) (e : Event) :
    Option Checkpoint := do
  guard (e.state == c.parents.length && e.number == c.cursor+1 && e.source == c.tip.current)
  guard (decide (active c.tip.ledger ≠ ∅) && decide (c.charges.count (k.state c.tip.current) < limit))
  match e.grant with
  | none => return advance k c e none
  | some a =>
    guard (e.draft == some a.offer.sql)
    let t ← accept E c.tip a.offer a.proofOfRun
    guard (decide (active t.ledger ≠ ∅))
    return advance k c e (some t)

def replay (E : Environment) (k : Keys) (limit : Nat) (c : Checkpoint) (xs : List Event) :=
  xs.foldlM (step E k limit) c

def Authentic (E : Environment) (c : Checkpoint) (e : Event) (child : Option Session) : Prop :=
  (e.grant = none ∧ child = none) ∨
  ∃ a t, e.grant = some a ∧ e.draft = some a.offer.sql ∧ child = some t ∧
    accept E c.tip a.offer a.proofOfRun = some t ∧ active t.ledger ≠ ∅

def Proper (E : Environment) (k : Keys) (limit : Nat) (c : Checkpoint) (e : Event)
    (d : Checkpoint) : Prop :=
  e.state = c.parents.length ∧ e.number = c.cursor+1 ∧ e.source = c.tip.current ∧
  active c.tip.ledger ≠ ∅ ∧ c.charges.count (k.state c.tip.current) < limit ∧
  ∃ child, Authentic E c e child ∧ d = advance k c e child

inductive Log (E : Environment) (k : Keys) (limit : Nat) : Checkpoint → List Event → Checkpoint → Prop
  | nil (c) : Log E k limit c [] c
  | cons {c d f e xs} : Proper E k limit c e d → Log E k limit d xs f → Log E k limit c (e::xs) f

def counts (k : Keys) (xs : List Event) := xs.map (fun e => k.state e.source)
def edges (k : Keys) (xs : List Event) :=
  xs.flatMap fun e => e.draft.toList.map (fun t => (k.state e.source,k.edit t))

structure Goals : Prop where
  one : ∀ E k n c e d, step E k n c e = some d ↔ Proper E k n c e d
  exact : ∀ E k n c xs d, replay E k n c xs = some d ↔ Log E k n c xs d
  split : ∀ E k n c xs ys f, replay E k n c (xs ++ ys) = some f ↔
    ∃ d, replay E k n c xs = some d ∧ replay E k n d ys = some f
  failClosed : ∀ E k n c xs ys, replay E k n c xs = none → replay E k n c (xs ++ ys) = none
  locate : ∀ E k n c xs, replay E k n c xs = none →
    ∃ pre e post d, xs = pre ++ e::post ∧ replay E k n c pre = some d ∧ step E k n d e = none
  source : ∀ E k n c e d, step E k n c e = some d →
    e.source = c.tip.current ∧ e.state = c.parents.length ∧ e.number = c.cursor+1
  refuse : ∀ E k n c e d, step E k n c e = some d → e.grant = none →
    d.tip = c.tip ∧ d.parents = c.parents ∧ d.cursor = c.cursor+1
  commitStep : ∀ E k n c e d a, step E k n c e = some d → e.grant = some a →
    accept E c.tip a.offer a.proofOfRun = some d.tip ∧ d.parents = c.tip::c.parents ∧
    d.cursor = 0 ∧ active d.tip.ledger ≠ ∅ ∧ d.tip.ticket = none
  evidence : ∀ E k n c xs d, replay E k n c xs = some d →
    d.charges = c.charges ++ counts k xs ∧ d.seen = c.seen ++ edges k xs
  exactLength : ∀ E k n c xs d, replay E k n c xs = some d →
    d.charges.length = c.charges.length + xs.length ∧
    d.parents.length = c.parents.length + (xs.filter fun e => e.grant.isSome).length
  cap : ∀ E k n s xs d, replay E k n (seed s) xs = some d →
    ∀ i, d.charges.count i ≤ n
  rejectErasure : ∀ E k n c xs d, replay E k n c xs = some d →
    (∀ e ∈ xs, e.grant = none) →
    d.tip = c.tip ∧ d.parents = c.parents ∧ d.cursor = c.cursor + xs.length
  noEarlyTerminal : ∀ E k n c e a t, e.grant = some a →
    accept E c.tip a.offer a.proofOfRun = some t → active t.ledger = ∅ →
    step E k n c e = none
  replayInvariant : ∀ E k n m s xs d, replay E k n (seed s) xs = some d →
    (replay E k m (seed s) xs = some d ↔ ∀ i, d.charges.count i ≤ m)
  changeKey : ∀ E k k' n s xs d, replay E k n (seed s) xs = some d →
    (∀ e ∈ xs, k'.state e.source = k.state e.source) →
    replay E k' n (seed s) xs = some {d with seen := edges k' xs}
end FrontierLab.Replay
