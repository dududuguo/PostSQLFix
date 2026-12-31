import Evidence.Authority
set_option autoImplicit false
namespace Evidence.Auth
open Suite Suite.Bag

abbrev Job := Request × Link
def jobs (ev : Suite.Evidence) : List Job :=
  ev.blocks.flatMap fun q => (q.links.filter fun l => (edgeVeto l).isSome).map (q,·)

def orient (l : Link) : Option Bool :=
  if l.old.lhs != l.next.lhs && l.old.rhs == l.next.rhs then some false
  else if l.old.rhs != l.next.rhs && l.old.lhs == l.next.lhs then some true
  else none

def dst (l : Link) (r : Bool) := if r then l.next.rhs else l.next.lhs

def checkJob (b : Book) (E : Environment) (id : Nat) (s : Session) (j : Job) := do
  let l := j.2
  guard (edgeVeto l == some Veto.redirect)
  let r ← orient l
  issue b (site E id s j.1 l r) (dst l r)

def collect (b : Book) (E : Environment) (id : Nat) (s : Session) (t : Tree) := do
  let ev ← E.compile s.current t
  (jobs ev).mapM (checkJob b E id s)

def gate (b : Book) (E : Environment) (id : Nat) (s : Session) (t : Tree)
    (c : Certificate) (ch : Channel) (r : Option ProofOfRun) := do
  let qs ← collect b E id s t
  admitRoute E qs s t c ch r

structure GateGoals : Prop where
  work : ∀ ev q l, (q,l) ∈ jobs ev ↔ q ∈ ev.blocks ∧ l ∈ q.links ∧ ¬ LinkOK l
  exact : ∀ b E id s t, (collect b E id s t).isSome ↔
    ∃ ev, E.compile s.current t = some ev ∧ ∀ j ∈ jobs ev, (checkJob b E id s j).isSome
  provenance : ∀ b E id s t qs, collect b E id s t = some qs → ∀ e,
    e ∈ qs ↔ ∃ ev, E.compile s.current t = some ev ∧
      ∃ j ∈ jobs ev, checkJob b E id s j = some e
  noDroppedSites : ∀ b E id s t qs ev, collect b E id s t = some qs →
    E.compile s.current t = some ev → qs.length = (jobs ev).length
  allCertified : ∀ b E id s t qs, collect b E id s t = some qs →
    certified qs = qs.map Test.label
  ordinary : ∀ b E id s t ev, E.compile s.current t = some ev →
    (∀ q ∈ ev.blocks, ∀ l ∈ q.links, LinkOK l) → ∀ c ch r,
    gate b E id s t c ch r = admitRoute E ([] : List (Test Nat Nat)) s t c ch r
  allBlocks : ∀ b E id s t c ch r u ev, gate b E id s t c ch r = some u →
    E.compile s.current t = some ev → ∀ q ∈ ev.blocks, ∀ l ∈ q.links, ¬ LinkOK l →
    Connect l ∧ ∃ side, orient l = some side ∧
      ∃ e, Justified b (site E id s q l side) (dst l side) e ∧
        ∀ outer, run outer e.expected e.left e.right = run outer e.actual e.left e.right
  atomicVeto : ∀ b E id s t ev, E.compile s.current t = some ev →
    ∀ q ∈ ev.blocks, ∀ l ∈ q.links, ¬ LinkOK l →
    l.old.lhs ≠ l.next.lhs → l.old.rhs ≠ l.next.rhs →
    ∀ c ch r, gate b E id s t c ch r = none
  localVeto : ∀ b E id s t ev, E.compile s.current t = some ev →
    ∀ j ∈ jobs ev, checkJob b E id s j = none → ∀ c ch r, gate b E id s t c ch r = none
  lowering : ∀ b E id s t c ch r u, gate b E id s t c ch r = some u →
    ∃ qs, collect b E id s t = some qs ∧ ∃ bs, bs.Sublist (menuOf E s) ∧
      accept (constrain E qs) s (proposed s t ch bs) r = some u
  noSideDoor : ∀ b E id s t c ch r other ch',
    gate b {E with redirects := other} id s t c ch r = gate b E id s t c ch' r
  frame : ∀ b E id s t c ch r u, gate b E id s t c ch r = some u →
    u.current = t ∧ u.initial = s.initial ∧
    ∀ p, image s.current p ≠ image u.current p ↔ ∃ x ∈ c.edits, x.addr = p
end Evidence.Auth
