import Suite.Projection
import Suite.Protocol
set_option autoImplicit false
namespace Suite
open PostSQLFix.Transport

/- Fixed source and terminal draft, independent of all intervening failed
   suggestions. Finite exhaustive reference, not a prescription to run an
   exponential search in production. Inputs are entire operators. -/
def proposed (s : Session) (t : Tree) (ch : Channel) (bs : Bundle) : Offer :=
  ⟨s.current,t,ch,bs⟩

def menuOf (E : Environment) (s : Session) : Bundle :=
  ((E.analyze s.current).map Analysis.menu).getD []

def feasiblePlans (E : Environment) (s : Session) (t : Tree) (ch : Channel) :=
  (choices (menuOf E s)).filter fun bs => (stagePlan E s (proposed s t ch bs)).isSome

def canCommit (E : Environment) (s : Session) (t : Tree) (ch : Channel)
    (receipt : Option ProofOfRun) :=
  (feasiblePlans E s t ch).filter fun bs =>
    (accept E s (proposed s t ch bs) receipt).isSome

def ready (E : Environment) (s : Session) (t : Tree) (ch : Channel)
    (receipt : Option ProofOfRun) : Option Session := do
  let bs ← (canCommit E s t ch receipt).head?
  accept E s (proposed s t ch bs) receipt

def FromSource (E : Environment) (s : Session) (t : Tree) (ch : Channel)
    (receipt : Option ProofOfRun) (bs : Bundle) : Prop :=
  bs.Sublist (menuOf E s) ∧ ∃ u, Checked E s (proposed s t ch bs) u ∧
    (active u ≠ ∅ ∨ ∃ r, receipt = some r ∧ usable E s.initial t r = true)

def sealed (E : Environment) (s : Session) (t : Tree) (src : Layout)
    (es : List EditAt) (ls : List Link) (ch : Channel) (r : Option ProofOfRun) :=
  if screened s.current t src es ls then ready E s t ch r else none

structure SearchTargets : Prop where
  candidateIff : ∀ E s t ch bs, bs ∈ feasiblePlans E s t ch ↔
    bs.Sublist (menuOf E s) ∧ ∃ u, Checked E s (proposed s t ch bs) u
  commitIff : ∀ E s t ch r bs, bs ∈ canCommit E s t ch r ↔ FromSource E s t ch r bs
  soundComplete : ∀ E s t ch r, (ready E s t ch r).isSome ↔ ∃ bs, FromSource E s t ch r bs
  noHiddenChoice : ∀ E s t ch r u, ready E s t ch r = some u →
    ∃ bs, bs.Sublist (menuOf E s) ∧ accept E s (proposed s t ch bs) r = some u
  originFree : ∀ E s t a b r, ready E s t a r = ready E s t b r
  planIndependent : ∀ E s t ch bs cs x y,
    stagePlan E s (proposed s t ch bs) = some x →
    stagePlan E s (proposed s t ch cs) = some y → x = y
  observable : ∀ E s t ch a b u v r,
    accept E s (proposed s t ch a) r = some u →
    accept E s (proposed s t ch b) r = some v → u = v
  completeForUnordered : ∀ E s t ch bs r u,
    bs.Nodup → accept E s (proposed s t ch bs) r = some u →
    ready E s t ch r = some u
  noReplayDrift : ∀ E s t ch r u, ready E s t ch r = some u →
    u.current = t ∧ u.initial = s.initial
  squash : ∀ E s t ch r u mid, ready E s t ch r = some u →
    ∃ bs, FromSource E s t ch r bs ∧
      (writesOf bs).Perm (Suite.squash (image s.current) (diff s.current mid) (diff mid t))
  noIntermediateGrant : ∀ E s t ch r, (∀ b ∈ menuOf E s, b.writes = []) →
    ready E s t ch r = none
  noOffDraft : ∀ E s t ch r u, ready E s t ch r = some u →
    ∀ p, image s.current p ≠ image t p → ∃ op ∈ menuOf E s,
      ∃ w ∈ op.writes, w.pos = p ∧ w.next = image t p
  exactSeal : ∀ E s t src es ls ch r,
    (sealed E s t src es ls ch r).isSome ↔
      Honest s.current t src es ls ∧ Ordinary (packetOf src es ls) ∧
      ∃ bs, FromSource E s t ch r bs
  finalFrame : ∀ E s t src es ls ch r u, sealed E s t src es ls ch r = some u →
    ∀ p, image s.current p ≠ image u.current p →
      p ∈ src.sites ∧ ∃ op ∈ menuOf E s, p ∈ slots op.writes
  finalLink : ∀ E s t src es ls ch r u, sealed E s t src es ls ch r = some u →
    ∀ l ∈ ls, l.old ≠ l.next → Located s.current u.current l ∧ Connect l ∧ Fixed l
  finalPublication : ∀ E s t src es ls ch r u, sealed E s t src es ls ch r = some u →
    output E u ≠ s.initial → active u.ledger = ∅ ∧ u.current = t ∧
      ∃ x, r = some x ∧ usable E s.initial t x = true
end Suite
