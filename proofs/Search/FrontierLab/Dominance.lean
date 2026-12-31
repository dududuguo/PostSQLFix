import FrontierLab.Replay
set_option autoImplicit false
namespace FrontierLab.Dominance
open Suite PostSQLFix.Transport Recovery

/- Same raw diagnostics and same canonicalization, but the more permissive
   session has retired fewer keys. Restrict attention to one fixed E. -/
def Weaker (a b : Snapshot) :=
  a.raw = b.raw ∧ a.names = b.names ∧ a.history ⊆ b.history

def Sim (a b : Session) :=
  a.initial = b.initial ∧ a.current = b.current ∧ a.ticket = b.ticket ∧ Weaker a.ledger b.ledger

def applyOne (E : Environment) (s : Session) (a : Attempt) :=
  accept E s a.offer a.proofOfRun
def follow (E : Environment) (s : Session) (xs : List Attempt) := xs.foldlM (applyOne E) s

def wins (E : Environment) (s : Session) (xs : List Attempt) (t : Tree) :=
  ∃ u, follow E s xs = some u ∧ active u.ledger = ∅ ∧ output E u = t

structure Goals : Prop where
  refl : ∀ a, Sim a a
  trans : ∀ a b c, Sim a b → Sim b c → Sim a c
  antisymm : ∀ a b, Sim a b → Sim b a → a = b
  activeEq : ∀ a b, Weaker a b → active a = active b
  stageMono : ∀ a b w m ps m', Weaker a b → stage b w m ps = some m' →
    stage a w m ps = some m'
  prepared : ∀ a b w ps m, Weaker a b → prepare b w ps = some m →
    prepare a w ps = some m
  commitMono : ∀ a b w ps b', Weaker a b → commit b w ps = some b' →
    ∃ a', commit a w ps = some a' ∧ Weaker a' b'
  exactGap : ∀ a b w ps a' b', Weaker a b →
    Disjoint (active b) b.history → commit b w ps = some b' → commit a w ps = some a' →
    b'.history \ a'.history = b.history \ a.history
  stagePlanMono : ∀ E a b o t, Sim a b → stagePlan E b o = some t →
    ∃ u, stagePlan E a o = some u ∧ Weaker u t
  gate : ∀ E a b o r t, Sim a b → accept E b o r = some t →
    ∃ u, accept E a o r = some u ∧ Sim u t
  contrapositive : ∀ E a b o r, Sim a b → accept E a o r = none → accept E b o r = none
  transport : ∀ E a b xs t, Sim a b → follow E b xs = some t →
    ∃ u, follow E a xs = some u ∧ Sim u t
  outputEq : ∀ E a b, Sim a b → output E a = output E b
  winner : ∀ E a b xs t, Sim a b → wins E b xs t → wins E a xs t
  legal : ∀ E a b, Sim a b → synced E b → synced E a
  cleanSource : ∀ E s x xs, active s.ledger = ∅ → follow E s (x::xs) = none
  bounded : ∀ E s xs t, follow E s xs = some t →
    xs.length + (active t.ledger).card ≤ (active s.ledger).card
  betterRejects : ∀ E a b xs, Sim a b → follow E a xs = none → follow E b xs = none
end FrontierLab.Dominance
