import FrontierLab.Simulation
set_option autoImplicit false
namespace FrontierLab.Audit
open Suite PostSQLFix.Transport Recovery

open DFS Replay

def label (g : Config) (e : Entry) := edgeId g e.src e.trial
def source (g : Config) (e : Entry) := g.keys.state e.src.current

def ValidEntry (g : Config) (e : Entry) :=
  e.level < g.depth ∧ e.child = outcome g e.src e.trial ∧
  g.keys.state e.src.current ≠ g.keys.state e.trial.a.offer.sql ∧
  0 < e.number ∧ e.number ≤ g.lim.perState

/- Replay the audit backwards. The suffix is exactly the earlier attempts,
   including exploration at siblings. -/
def Numbered (g : Config) (base : Bills) (xs : List Entry) :=
  ∀ pre e post, xs = pre ++ e :: post →
    e.number = base.used (source g e) + (post.map (source g)).count (source g e) + 1

def offeredAt (g : Config) (p : Frame) := p.pending.Sublist ((g.options p.src).take g.width)

structure Goals : Prop where
  sourceBound : ∀ g c n, ∀ e ∈ (iterate g (start g c) n).log, ValidEntry g e
  fromMenu : ∀ g c n, ∀ e ∈ (iterate g (start g c) n).log,
    e.trial ∈ (g.options e.src).take g.width
  submenus : ∀ g c n, ∀ p ∈ (iterate g (start g c) n).todo, offeredAt g p
  sourcePresent : ∀ g c n, ∀ e ∈ (iterate g (start g c) n).log,
    e.src ∈ (iterate g (start g c) n).core.saved
  fullAudit : ∀ g c n,
    let m := iterate g (start g c) n
    m.core.saved = m.log.filterMap Entry.child ++ c.parents
  fullCache : ∀ g c n,
    let m := iterate g (start g c) n
    m.seen = m.log.map (label g) ++ c.seen
  neverDouble : ∀ g c n, ((iterate g (start g c) n).log.map (label g)).Nodup
  neverOld : ∀ g c n, ∀ e ∈ (iterate g (start g c) n).log, label g e ∉ c.seen
  exactBilling : ∀ g c n,
    let m := iterate g (start g c) n
    m.core.bill = Meter.bills c.charges (m.log.map (source g))
  numbering : ∀ g c n,
    Numbered g (Meter.bills c.charges []) (iterate g (start g c) n).log
  continuity : ∀ g c n k,
    (iterate g (start g c) n).log.IsSuffix (iterate g (start g c) (n+k)).log
  completePrefix : ∀ g c n e rest, (iterate g (start g c) n).log = e::rest →
    ∃ j, j < n ∧ (iterate g (start g c) j).log = rest ∧
      (iterate g (start g c) (j+1)).log = e::rest
  terminalIff : ∀ g c n u, (iterate g (start g c) n).winner = some u ↔
    ∃ e rest, (iterate g (start g c) n).log = e::rest ∧ e.child = some u ∧ active u.ledger = ∅
  abortIff : ∀ g c n, (iterate g (start g c) n).aborted = true ↔
    ∃ e rest, (iterate g (start g c) n).log = e::rest ∧
      e.child = none ∧ e.trial.unavailable = true
  ancestors : ∀ g c n pre e post, (iterate g (start g c) n).log = pre ++ e::post →
    e.src ∈ post.filterMap Entry.child ++ c.parents
  noHiddenTerminal : ∀ g c n e es, (iterate g (start g c) n).log = e::es →
    ∀ a ∈ es, ∀ s, a.child = some s → active s.ledger ≠ ∅
  pathTrace : ∀ g s c n, Spine.Line g.env s (Spine.stack c) →
    ∀ e ∈ (iterate g (start g c) n).log, Model.DepthPath g.env s e.level e.src
end FrontierLab.Audit
