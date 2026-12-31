import FrontierLab.Oracle
set_option autoImplicit false
namespace FrontierLab.Publish
open Suite PostSQLFix.Transport Recovery

open DFS Replay
structure Header where
  attempted : Nat
  accepted : Nat
  cursor : Nat
  initialKeys : Nat
  partialSQL : Tree
  published : Bool
  perState : Nat

def agrees (p : Meter.Policy) (s : Session) (h : Header) (c : Checkpoint) :=
  !h.published && h.attempted == c.charges.length && h.accepted == c.parents.length &&
  h.cursor == c.cursor && h.initialKeys == (active s.ledger).card &&
  h.partialSQL == c.tip.current && h.perState == p.perState

def config (E : Environment) (k : Keys) (p : Meter.Policy) (s : Session)
    (width : Nat) (options : Session → List Trial) : Config :=
  ⟨E,k,Meter.limits p (active s.ledger).card,min p.depth (active s.ledger).card,width,options⟩

def restore (E : Environment) (k : Keys) (p : Meter.Policy) (s : Session)
    (h : Header) (xs : List Event) : Option Checkpoint := do
  guard (s.ticket.isNone && s.initial == s.current && decide (active s.ledger ≠ ∅))
  guard (0 < p.perState && 0 < p.extra && h.attempted < (Meter.limits p h.initialKeys).hard)
  let c ← replay E k p.perState (seed s) xs
  guard (agrees p s h c && !c.parents.isEmpty && decide (c.parents.length ≤ p.depth))
  return c

structure Job where
  env : Environment
  keys : Keys
  policy : Meter.Policy
  root : Session
  width : Nat
  menu : Session → List Trial
  header : Header
  events : List Event

def cfg (j : Job) := config j.env j.keys j.policy j.root j.width j.menu
def readJob (j : Job) := restore j.env j.keys j.policy j.root j.header j.events
def execute (j : Job) := (readJob j).map (fun c => finish (cfg j) (start (cfg j) c))
def deliver (j : Job) :=
  match (execute j).bind Machine.winner with
  | none => j.root.initial
  | some t => output j.env t

structure Goals : Prop where
  counts : ∀ j c, readJob j = some c →
    j.header.attempted = j.events.length ∧
    j.header.accepted = (j.events.filter fun e => e.grant.isSome).length ∧
    j.header.cursor = c.cursor ∧ j.header.partialSQL = c.tip.current
  stale : ∀ j c, readJob j = some c → ∀ h, readJob {j with header := h} = some c ↔ h = j.header
  oldCap : ∀ j c, readJob j = some c →
    (start (cfg j) c).core.bill.spent = j.header.attempted ∧
    (start (cfg j) c).core.bill.trials = 0 ∧
    valid (cfg j).lim (start (cfg j) c).core.bill
  prepared : ∀ j c, readJob j = some c →
    Spine.Line j.env j.root (Spine.stack c) ∧ Model.Admitted (cfg j) j.root (start (cfg j) c)
  provenance : ∀ j m, execute j = some m → ∀ t ∈ m.core.saved,
    Path j.env j.root t ∧ t.initial = j.root.initial
  noLeak : ∀ j m, execute j = some m → synced j.env j.root → ∀ t ∈ m.core.saved,
    Disjoint (active t.ledger) j.root.ledger.history
  trace : ∀ j m, execute j = some m →
    m.core.bill.spent = j.events.length + m.log.length ∧
    m.core.bill.trials = m.log.length ∧
    ∀ i, m.core.bill.used i = (Replay.counts j.keys j.events).count i +
      (m.log.map (Audit.source (cfg j))).count i
  total : ∀ j m, execute j = some m →
    m.core.bill.spent ≤ j.header.initialKeys * j.policy.perState ∧
    m.core.bill.spent ≤ j.policy.depth * j.policy.perState ∧
    (∀ n, j.policy.jobCap = some n → m.core.bill.spent ≤ n) ∧
    (∀ n, j.policy.requestCap = some n → m.core.bill.spent ≤ n) ∧
    m.log.length ≤ j.policy.extra ∧ ∀ i, m.core.bill.used i ≤ j.policy.perState
  rejectCache : ∀ j m, execute j = some m →
    ∀ e ∈ m.log, Audit.label (cfg j) e ∉ edges j.keys j.events
  noDouble : ∀ j m, execute j = some m → (m.log.map (Audit.label (cfg j))).Nodup
  fail : ∀ j, readJob j = none → deliver j = j.root.initial
  abandon : ∀ j m, execute j = some m → m.winner = none → deliver j = j.root.initial
  outage : ∀ j m, execute j = some m → m.aborted = true → deliver j = j.root.initial
  success : ∀ j m t, execute j = some m → m.winner = some t →
    Model.CleanReceipt j.env j.root t ∧ deliver j = t.current ∧
    (∃ n, 0 < n ∧ n ≤ j.policy.depth ∧ Model.DepthPath j.env j.root n t)
  observable : ∀ j, deliver j ≠ j.root.initial →
    ∃ c t, readJob j = some c ∧ t ∈ Oracle.allLeaves (cfg j) c ∧
      t.current = deliver j ∧ Model.CleanReceipt j.env j.root t
  exactSearchBound : ∀ j c, readJob j = some c →
    execute j = some (iterate (cfg j) (start (cfg j) c)
      ((j.header.accepted + j.policy.extra) * (j.width+1)))
  idle : ∀ j m, execute j = some m → live (cfg j) m = false
  failureNotProof : ∃ j c m, readJob j = some c ∧ execute j = some m ∧
    Oracle.allLeaves (cfg j) c ≠ [] ∧ m.winner = none ∧ ¬ m.aborted ∧
    m.core.bill.trials < j.policy.extra ∧ m.core.bill.spent < (cfg j).lim.hard
end FrontierLab.Publish
