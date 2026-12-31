import FrontierLab.Spine
set_option autoImplicit false
namespace FrontierLab.DFS
open Suite PostSQLFix.Transport Recovery

open Replay

/- Operational projection of repair/bounded_recovery.py. The head of todo
   is the newest live iterator. Evidence, catalog and executor are fixed.
   unavailable models an infrastructure failure on a rejected trial. -/
structure Trial where
  a : Attempt
  unavailable : Bool

structure Config where
  env : Environment
  keys : Keys
  lim : Limits
  depth : Nat
  width : Nat
  options : Session → List Trial

structure Frame where
  src : Session
  level : Nat
  pending : List Trial

structure Entry where
  src : Session
  level : Nat
  trial : Trial
  number : Nat
  child : Option Session

structure Machine where
  core : Search
  todo : List Frame
  seen : List (Nat × Nat)
  log : List Entry
  winner : Option Session
  aborted : Bool

def freshFrame (g : Config) (s : Session) (d : Nat) : Frame :=
  ⟨s,d,(g.options s).take g.width⟩

def frames (g : Config) : List Session → List Frame
  | [] => []
  | s::ss => freshFrame g s ss.length :: frames g ss

def start (g : Config) (c : Checkpoint) : Machine :=
  ⟨⟨c.parents,Meter.bills c.charges []⟩,frames g c.parents,c.seen,[],none,false⟩

def globalRoom (g : Config) (m : Machine) :=
  decide (m.core.bill.spent < g.lim.hard ∧ m.core.bill.trials < g.lim.extra)
def live (g : Config) (m : Machine) :=
  m.winner.isNone && !m.aborted && !m.todo.isEmpty && globalRoom g m

def edgeId (g : Config) (s : Session) (t : Trial) := edge g.keys s t.a.offer.sql
def allowed (g : Config) (m : Machine) (s : Session) (t : Trial) :=
  g.keys.state s.current != g.keys.state t.a.offer.sql &&
    !m.seen.contains (edgeId g s t)

def outcome (g : Config) (s : Session) (t : Trial) :=
  accept g.env s t.a.offer t.a.proofOfRun

def record (g : Config) (m : Machine) (p : Frame) (t : Trial)
    (b : Bills) (rest : List Frame) : Machine :=
  let child := outcome g p.src t
  let event := Entry.mk p.src p.level t (b.used (g.keys.state p.src.current)) child
  let result : Machine := ⟨⟨child.toList ++ m.core.saved,b⟩,rest,
    edgeId g p.src t :: m.seen,event :: m.log,none,false⟩
  match child with
  | none => { result with aborted := t.unavailable }
  | some u =>
    if active u.ledger = ∅ then { result with winner := some u }
    else { result with todo := freshFrame g u (p.level+1) :: rest }

def tick (g : Config) (m : Machine) : Machine :=
  if live g m then
    match m.todo with
    | [] => m
    | p::ps =>
      let pop := { m with todo := ps }
      if p.level ≥ g.depth then pop
      else match p.pending with
        | [] => pop
        | t::ts =>
          match debit g.lim m.core.bill (g.keys.state p.src.current) with
          | none => pop
          | some b =>
            let rest := { p with pending := ts } :: ps
            if allowed g m p.src t then record g m p t b rest
            else { m with todo := rest }
  else m

def iterate (g : Config) (m : Machine) : Nat → Machine
  | 0 => m
  | n+1 => tick g (iterate g m n)
def mass (xs : List Frame) := (xs.map fun p => p.pending.length+1).sum
def potential (g : Config) (m : Machine) :=
  mass m.todo + (g.lim.extra - m.core.bill.trials) * (g.width+1)
def finish (g : Config) (m : Machine) := iterate g m (potential g m)
def cost (m u : Machine) := u.log.length - m.log.length
def Tracked (m : Machine) := ∀ p ∈ m.todo, p.src ∈ m.core.saved

structure Goals : Prop where
  zero : ∀ g m, potential g m = 0 → live g m = false
  strict : ∀ g m, live g m → potential g (tick g m) < potential g m
  absorbing : ∀ g m, live g m = false → ∀ n, iterate g m n = m
  add : ∀ g m n k, iterate g m (n+k) = iterate g (iterate g m n) k
  nonincrease : ∀ g m n, potential g (iterate g m n) ≤ potential g m
  enough : ∀ g m n, potential g m ≤ n → live g (iterate g m n) = false
  done : ∀ g m, live g (finish g m) = false
  uniqueNormal : ∀ g m n, live g (iterate g m n) = false → iterate g m n = finish g m
  idempotent : ∀ g m, finish g (finish g m) = finish g m
  invariant : ∀ g m n, finish g (iterate g m n) = finish g m
  tickCost : ∀ g m, (tick g m).log.length = m.log.length ∨
    (tick g m).log.length = m.log.length + 1
  maxCost : ∀ g m n, cost m (iterate g m n) ≤ n
  pruning : ∀ g m p ps t ts, live g m → m.todo = p::ps → p.level < g.depth →
    p.pending = t::ts → allowed g m p.src t = false →
    (tick g m).core = m.core ∧ (tick g m).log = m.log ∧
    (tick g m).seen = m.seen
  close : ∀ g m p ps, live g m → m.todo = p::ps →
    (p.level ≥ g.depth ∨ p.pending = [] ∨
     g.lim.perState ≤ m.core.bill.used (g.keys.state p.src.current)) →
    tick g m = {m with todo := ps}
  lifo : ∀ g m p ps t ts b u, live g m → m.todo = p::ps → p.pending = t::ts →
    p.level < g.depth → debit g.lim m.core.bill (g.keys.state p.src.current) = some b →
    allowed g m p.src t → outcome g p.src t = some u → active u.ledger ≠ ∅ →
    (tick g m).todo = freshFrame g u (p.level+1) :: {p with pending := ts} :: ps
  boundStart : ∀ g c, potential g (start g c) ≤
    (c.parents.length + g.lim.extra) * (g.width + 1)
end FrontierLab.DFS
