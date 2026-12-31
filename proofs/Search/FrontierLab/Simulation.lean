import FrontierLab.Scheduler
import FrontierLab.Dominance
set_option autoImplicit false
namespace FrontierLab.Model
open Suite PostSQLFix.Transport Recovery

open Replay DFS

def Admitted (g : Config) (root : Session) (m : Machine) :=
  Tracked m ∧ valid g.lim m.core.bill ∧ ∀ t ∈ m.core.saved, Path g.env root t

def CleanReceipt (E : Environment) (root t : Session) :=
  active t.ledger = ∅ ∧ t.initial = root.initial ∧ output E t = t.current ∧
    ∃ r, t.ticket = some r ∧ r.origin = root.initial ∧ r.sql = t.current ∧
      r.executor = E.executor ∧ r.snapshot = E.snapshot ∧ (r.result = .rows ∨ r.result = .empty)

inductive DepthPath (E : Environment) (s : Session) : Nat → Session → Prop
  | nil : DepthPath E s 0 s
  | next {n u v o r} : DepthPath E s n u → accept E u o r = some v → DepthPath E s (n+1) v

def ByDepth (g : Config) (s : Session) (m : Machine) :=
  ∀ p ∈ m.todo, DepthPath g.env s p.level p.src

structure Goals : Prop where
  init : ∀ g c, Tracked (start g c)
  stepTracked : ∀ g m, Tracked m → Tracked (tick g m)
  tracked : ∀ g m n, Tracked m → Tracked (iterate g m n)
  simulation : ∀ g m n, Tracked m →
    Walk g.env g.lim g.keys.state m.core (cost m (iterate g m n)) (iterate g m n).core
  reachable : ∀ g s m n, Admitted g s m → Admitted g s (iterate g m n)
  balance : ∀ g m n, Tracked m → valid g.lim m.core.bill →
    let u := iterate g m n
    u.core.bill.spent = m.core.bill.spent + cost m u ∧
    u.core.bill.trials = m.core.bill.trials + cost m u ∧
    ∀ i, m.core.bill.used i ≤ u.core.bill.used i
  hardBound : ∀ g s m, Admitted g s m →
    cost m (finish g m) ≤ min (g.lim.hard - m.core.bill.spent)
      (g.lim.extra - m.core.bill.trials)
  origin : ∀ g s m n, Admitted g s m → ∀ t ∈ (iterate g m n).core.saved, t.initial = s.initial
  history : ∀ g s m n, Admitted g s m → synced g.env s →
    ∀ t ∈ (iterate g m n).core.saved, Spine.follows t s
  locked : ∀ g s m n, Admitted g s m → ∀ t ∈ (iterate g m n).core.saved,
    ∀ x k, s.ledger.names x = some k → t.ledger.names x = some k
  winner : ∀ g s m n t, Admitted g s m → m.winner = none →
    (iterate g m n).winner = some t →
    t ∈ (iterate g m n).core.saved ∧ CleanReceipt g.env s t
  frontier : ∀ g s m n, ByDepth g s m → ByDepth g s (iterate g m n)
  seedDepth : ∀ g s c, Spine.Line g.env s (Spine.stack c) → ByDepth g s (start g c)
  depthBound : ∀ E s t n, DepthPath E s n t → n + (active t.ledger).card ≤ (active s.ledger).card
  winnerDepth : ∀ g s m n t, ByDepth g s m → m.winner = none →
    (iterate g m n).winner = some t →
    ∃ d, 0 < d ∧ d ≤ g.depth ∧ DepthPath g.env s d t
  terminalCut : ∀ g m n t, (iterate g m n).winner = some t →
    ∀ k, iterate g m (n+k) = iterate g m n
  unavailableCut : ∀ g m n, (iterate g m n).aborted = true →
    (iterate g m n).winner = none ∨ m.aborted = true
  noGhost : ∀ g m n, m.winner = none → (iterate g m n).winner ≠ none →
    cost m (iterate g m n) > 0
end FrontierLab.Model
