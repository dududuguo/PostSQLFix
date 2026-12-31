import FrontierLab.Targets
set_option autoImplicit false
namespace Fidelity.Archive
open Suite PostSQLFix.Transport FrontierLab Recovery
open Replay Publish
structure Record where
  actual : String
  supplied : Option String
  event : Event
def authenticated (digest : String → String) (strict : Bool) (r : Record) :=
  match r.supplied with
  | none => !strict
  | some s => s == digest r.actual
def verifySources (digest : String → String) (strict : Bool) (rs : List Record) :=
  rs.all (authenticated digest strict)
def present (rs : List Record) := rs.all fun r => r.supplied.isSome
/-- Shared guards after upstream eligibility and base failure verification. -/
def partialRead (j : Job) : Option Checkpoint := do
  let s := j.root
  let p := j.policy
  let h := j.header
  guard (s.ticket.isNone && s.initial == s.current && decide (active s.ledger ≠ ∅))
  guard (0 < p.perState && 0 < p.extra && h.attempted < (Meter.limits p h.initialKeys).hard)
  let c ← replay j.env j.keys p.perState (seed s) j.events
  guard (agrees p s h c && !c.parents.isEmpty)
  return c
def load (digest : String → String) (strict : Bool) (j : Job) (rs : List Record) := do
  guard (verifySources digest strict rs)
  let c ← partialRead {j with events := rs.map Record.event}
  guard (!strict || decide (c.parents.length ≤ j.policy.depth))
  return c
def fixture (n : Nat) : Job :=
  ⟨Diamond.world,Diamond.keyPair,⟨5,n,5,none,none⟩,Diamond.root,2,Diamond.menu,
    ⟨3,2,1,4,Diamond.qAB,false,5⟩,[Diamond.first,Diamond.second,Diamond.refused]⟩
def archive (n : Nat) := (fixture n).events.map fun e => Record.mk "x" (some "x") e
def eraseSource (r : Record) := {r with supplied := none}
structure Goals : Prop where
  sources : ∀ f rs, verifySources f true rs = true ↔
    ∀ r ∈ rs, r.supplied = some (f r.actual)
  missing : ∀ f rs, verifySources f true rs = (verifySources f false rs && present rs)
  concat : ∀ f b xs ys, verifySources f b (xs ++ ys) =
    (verifySources f b xs && verifySources f b ys)
  alteration : ∀ f, Function.Injective f → ∀ r t, authenticated f true r →
    t ≠ r.actual → authenticated f true {r with actual := t} = false
  collision : ∃ f r t, authenticated f true r ∧ t ≠ r.actual ∧ authenticated f true {r with actual := t}
  depth : ∀ j c, readJob j = some c ↔ partialRead j = some c ∧ c.parents.length ≤ j.policy.depth
  header : ∀ j c, partialRead j = some c → j.header.accepted = c.parents.length ∧
    j.header.attempted = j.events.length ∧ c.charges.length = j.events.length
  strictRead : ∀ f j rs c, load f true j rs = some c ↔
    verifySources f true rs = true ∧ readJob {j with events := rs.map Record.event} = some c
  delta : ∀ f j rs c, load f false j rs = some c →
    (load f true j rs = some c ↔ present rs = true ∧ j.header.accepted ≤ j.policy.depth)
  conservative : ∀ f j rs c, load f true j rs = some c → load f false j rs = some c
  failure : ∀ f j rs, load f false j rs = none → load f true j rs = none
  identical : ∀ f j rs, present rs → j.header.accepted ≤ j.policy.depth →
    load f true j rs = load f false j rs
  fixtureDepth : ∀ n, (load id true (fixture n) (archive n)).isSome = true ↔ 2 ≤ n
  fixtureLoose : ∀ n, (load id false (fixture n) (archive n)).isSome = true ↔ 1 ≤ n
  noSource : (load id false (fixture 4) ((archive 4).map eraseSource)).isSome ∧
    load id true (fixture 4) ((archive 4).map eraseSource) = none
  overflow : ∃ c, partialRead (fixture 1) = some c ∧ readJob (fixture 1) = none ∧
    (DFS.finish (cfg (fixture 1)) (DFS.start (cfg (fixture 1)) c)).core.bill.spent = 4
#guard (partialRead (fixture 1)).isSome && !(readJob (fixture 1)).isSome
#guard (readJob (fixture 2)).isSome
#guard ((partialRead (fixture 1)).map fun c =>
  (DFS.finish (cfg (fixture 1)) (DFS.start (cfg (fixture 1)) c)).core.bill.spent) == some 4
end Fidelity.Archive
