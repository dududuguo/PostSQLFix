import Suite.Integration
set_option autoImplicit false
namespace Suite
open PostSQLFix.Transport

structure Attempt where
  offer : Offer
  proofOfRun : Option ProofOfRun
structure Cursor where
  session : Session
  spent : Nat
def room (k : Nat) (c : Cursor) :=
  decide (c.spent < k) && decide (active c.session.ledger ≠ ∅)
def remaining (k : Nat) (c : Cursor) := (active c.session.ledger).card * k - c.spent
def attempt (E : Environment) (k : Nat) (c : Cursor) (a : Attempt) : Option Cursor :=
  if room k c then
    match accept E c.session a.offer a.proofOfRun with
    | none => some ⟨c.session,c.spent+1⟩
    | some t => some ⟨t,0⟩
  else none

/-- An attempt counts independently of its origin. Early abstention, timeout
    outside the checker and budget exhaustion are represented by prefixes. -/
inductive Prefix (E : Environment) (k : Nat) : Cursor → List Attempt → Cursor → Prop
  | nil (s) : Prefix E k s [] s
  | cons {s a u rest v} : attempt E k s a = some u → Prefix E k u rest v →
      Prefix E k s (a::rest) v

def applyLog (E : Environment) (k : Nat) (c : Cursor) : List Attempt → Option Cursor
  | [] => some c
  | a::xs => do
    let t ← attempt E k c a
    applyLog E k t xs

def taken (E : Environment) (k : Nat) (c : Cursor) : List Attempt → Nat
  | [] => 0
  | a::xs =>
    match attempt E k c a with
    | none => 0
    | some t => (if t.spent = 0 then 1 else 0) + taken E k t xs

def initial (E : Environment) (q : Tree) : Option Cursor := do
  let a ← E.analyze q
  return ⟨⟨q,q,⟨raw a,emptyMap,∅⟩,none⟩,0⟩

/-- Reachability under a finite saved stream, preserving order. Skipping
    a stored draft does not consume a fresh proposal. Used for diagnostics
    only. No claim about future model replies. -/
def frontier (E : Environment) (k : Nat) (c : Cursor) : List Attempt → List Cursor
  | [] => [c]
  | a::xs =>
    frontier E k c xs ++
      match attempt E k c a with
      | none => []
      | some t => frontier E k t xs

structure ProtocolTargets : Prop where
  initSync : ∀ E q c, initial E q = some c → synced E c.session ∧
    c.session.initial = q ∧ c.session.current = q ∧ output E c.session = q ∧ c.spent = 0
  enabled : ∀ E k c a, (attempt E k c a).isSome ↔
    c.spent < k ∧ active c.session.ledger ≠ ∅
  reject : ∀ E k c a, room k c → accept E c.session a.offer a.proofOfRun = none →
    attempt E k c a = some ⟨c.session,c.spent+1⟩
  reset : ∀ E k c a t, room k c → accept E c.session a.offer a.proofOfRun = some t →
    attempt E k c a = some ⟨t,0⟩
  count : ∀ E k c a d, attempt E k c a = some d → d.spent ≤ k
  descends : ∀ E k c a d, attempt E k c a = some d → remaining k d < remaining k c
  replayIff : ∀ E k c xs d, applyLog E k c xs = some d ↔ Prefix E k c xs d
  deterministic : ∀ E k c xs d e, Prefix E k c xs d → Prefix E k c xs e → d = e
  split : ∀ E k c xs ys d, Prefix E k c (xs ++ ys) d ↔
    ∃ u, Prefix E k c xs u ∧ Prefix E k u ys d
  globalBound : ∀ E k c xs d, Prefix E k c xs d →
    xs.length + remaining k d ≤ remaining k c
  commitsBound : ∀ E k c xs d, Prefix E k c xs d →
    taken E k c xs + (active d.session.ledger).card ≤ (active c.session.ledger).card
  sync : ∀ E k c xs d, synced E c.session → Prefix E k c xs d → synced E d.session
  origin : ∀ E k c xs d, Prefix E k c xs d → d.session.initial = c.session.initial
  mapToKernel : ∀ E k c xs d, Prefix E k c xs d →
    Reach c.session.ledger d.session.ledger
  historical : ∀ E k c xs d, Prefix E k c xs d →
    c.session.ledger.history ⊆ d.session.ledger.history
  exactRetired : ∀ E k c xs d a, synced E c.session → Prefix E k c xs d →
    a ∈ active c.session.ledger → (a ∈ d.session.ledger.history ↔ a ∉ active d.session.ledger)
  interval : ∀ E k c xs d ys f a, synced E c.session →
    Prefix E k c xs d → Prefix E k d ys f → a ∈ active c.session.ledger →
    a ∈ active f.session.ledger → a ∈ active d.session.ledger
  noReappearance : ∀ E k (c : Cursor) (a : Attempt) t ev x y u xs v ys,
    accept E c.session a.offer a.proofOfRun = some t →
    E.compile c.session.current a.offer.sql = some ev → (x,y) ∈ ev.transport →
    Prefix E k ⟨t,0⟩ xs u → key c.session.ledger.names x ∉ active u.session.ledger →
    Prefix E k u ys v → x ∉ v.session.ledger.raw ∧ y ∉ v.session.ledger.raw
  cleanTerminal : ∀ E k c xs d, active c.session.ledger = ∅ → Prefix E k c xs d →
    xs = [] ∧ d = c
  exhausted : ∀ E k c xs d, k ≤ c.spent → Prefix E k c xs d → xs = [] ∧ c = d
  partialRollback : ∀ E q c k xs d, initial E q = some c → Prefix E k c xs d →
    active d.session.ledger ≠ ∅ → output E d.session = q
  publication : ∀ E q c k xs d, initial E q = some c → Prefix E k c xs d →
    output E d.session ≠ q → active d.session.ledger = ∅ ∧
    ∃ r, d.session.ticket = some r ∧ r.origin = q ∧ r.sql = output E d.session ∧
    r.snapshot = E.snapshot ∧ r.executor = E.executor ∧ (r.result = .rows ∨ r.result = .empty)
  frontierIff : ∀ E k s xs t, t ∈ frontier E k s xs ↔ ∃ ys, ys.Sublist xs ∧ Prefix E k s ys t
  noLostPath : ∀ E k s xs ys t, xs.Sublist ys → t ∈ frontier E k s xs → t ∈ frontier E k s ys
  traceBound : ∀ E k s xs t, t ∈ frontier E k s xs →
    ∃ ys, ys.Sublist xs ∧ ys.length ≤ remaining k s ∧ applyLog E k s ys = some t

end Suite
