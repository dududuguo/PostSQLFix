import FrontierLab.Replay
set_option autoImplicit false
namespace FrontierLab.Spine
open Suite PostSQLFix.Transport Recovery

open Replay

/- Newest session first. Rejecting a proposal does not create an ancestor. -/
inductive Line (E : Environment) (root : Session) : List Session → Prop
  | rootOnly : Line E root [root]
  | push {t s ps a r} : Line E root (s::ps) → accept E s a r = some t →
      active t.ledger ≠ ∅ → Line E root (t::s::ps)

def stack (c : Checkpoint) := c.tip::c.parents
def older (xs : List Session) (s t : Session) :=
  ∃ pre mid post, xs = pre ++ t :: (mid ++ s :: post)
def height (s : Session) := (active s.ledger).card
def follows (a b : Session) :=
  a.initial = b.initial ∧ b.ledger.history ⊆ a.ledger.history ∧
  (∀ x k, b.ledger.names x = some k → a.ledger.names x = some k) ∧
  Disjoint (active a.ledger) b.ledger.history

structure Goals : Prop where
  line : ∀ E k n c es d s, Line E s (stack c) → replay E k n c es = some d →
    Line E s (stack d)
  bottom : ∀ E s xs, Line E s xs → xs.getLast? = some s
  suffix : ∀ E s pre t post, Line E s (pre ++ t::post) → Line E s (t::post)
  strict : ∀ E s xs, Line E s xs → xs.Pairwise (fun a b => height a < height b)
  bounded : ∀ E s t ps, Line E s (t::ps) → height t + ps.length ≤ height s
  fromRoot : ∀ E s xs, Line E s xs → ∀ t ∈ xs, Path E s t
  between : ∀ E s xs, Line E s xs → ∀ t u, older xs t u → Path E t u
  allSynced : ∀ E s xs, Line E s xs → synced E s → ∀ t ∈ xs, synced E t
  everyAncestor : ∀ E s xs, Line E s xs → synced E s →
    ∀ t u, older xs t u → follows u t
  pathOrder : ∀ E s xs, Line E s xs → ∀ a ∈ xs, ∀ b ∈ xs,
    (older xs a b ↔ height b < height a)
  allDirty : ∀ E s xs, Line E s xs → active s.ledger ≠ ∅ →
    ∀ t ∈ xs, active t.ledger ≠ ∅
  noTicket : ∀ E s xs, Line E s xs → s.ticket = none →
    ∀ t ∈ xs, t.ticket = none ∧ output E t = s.initial
  noReturn : ∀ E s xs, Line E s xs → synced E s →
    ∀ a b c v, older xs a b → older xs b c →
    v ∈ active a.ledger → v ∉ active b.ledger → v ∉ active c.ledger
  tracking : ∀ E s xs, Line E s xs → ∀ a b c x k, older xs a b → older xs b c →
    a.ledger.names x = some k → b.ledger.names x = some k ∧ c.ledger.names x = some k
  stableOrigin : ∀ E k n s es d, replay E k n (seed s) es = some d →
    ∀ t ∈ stack d, t.initial = s.initial
end FrontierLab.Spine
