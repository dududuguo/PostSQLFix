import Suite.Boundary
import Suite.Codec
import Suite.Lineage
import Transport
set_option autoImplicit false
namespace Suite
open PostSQLFix.Transport

/- The trusted surface is explicit. Compiling a pair produces concrete
   structural evidence, NEVER a boolean authorizing the whole candidate.
   Permissions and receipts come from the environment, not the draft. -/
structure Occurrence where
  id : Nat
  block : Nat
  role : String
  rule : String
  slot : Port
  deriving DecidableEq, Repr
structure Analysis where
  diagnostics : List Occurrence
  menu : Bundle
  deriving DecidableEq, Repr
def raw (a : Analysis) := (a.diagnostics.map Occurrence.id).toFinset

structure Evidence where
  blocks : List Request
  transport : List (Nat × Nat)
  deriving DecidableEq, Repr

structure Environment where
  snapshot : Nat
  executor : Nat
  analyze : Tree → Option Analysis
  compile : Tree → Tree → Option Evidence
  redirects : List Permit
  correspondence : List (Occurrence × Occurrence)

/-- Only a listed diagnostic pair whose two endpoints actually exist. -/
def existsPair (es : List (Occurrence × Occurrence)) (a b : Analysis) (p : Nat × Nat) :=
  es.any fun (x,y) => x.id == p.1 && y.id == p.2 &&
    a.diagnostics.contains x && b.diagnostics.contains y
def Corresponds (E : Environment) (a b : Analysis) (p : Nat × Nat) : Prop :=
  ∃ x y, (x,y) ∈ E.correspondence ∧ x.id = p.1 ∧ y.id = p.2 ∧
    x ∈ a.diagnostics ∧ y ∈ b.diagnostics

/-- Ordinary binding cannot borrow another operator's redirect authority. -/
def refCell (r : Ref) : Cell := some (leaf ⟨"ref",[r.role,r.col]⟩)
def carries (op : Op) (site other : Addr) (x y peer : Ref) :=
  x != y && op.writes.contains ⟨site,refCell x,refCell y⟩ &&
    op.reads.contains (other,refCell peer)
def coversRoute (bs : Bundle) (l : Link) :=
  bs.any fun op => op.family == .redirect && l.leftAddr != l.rightAddr &&
    (carries op l.leftAddr l.rightAddr l.old.lhs l.next.lhs l.old.rhs ||
     carries op l.rightAddr l.leftAddr l.old.rhs l.next.rhs l.old.lhs)

def checkBlock (E : Environment) (bs : Bundle) (q : Request) :=
  extended E.snapshot E.redirects q &&
  q.links.all fun l => (edgeVeto l).isNone || coversRoute bs l

def structural (E : Environment) (q t : Tree) (a b : Analysis) (ev : Evidence) (bs : Bundle) :=
  !bs.isEmpty && bs.all (fun op => a.menu.contains op && supported (image q) op) &&
  compatible bs && matchesTree q t (writesOf bs) &&
  ev.blocks.all (checkBlock E bs) &&
  ev.transport.all (existsPair E.correspondence a b)

def BlockRel (E : Environment) (bs : Bundle) (q : Request) : Prop :=
  (∀ e ∈ q.edits, EditOK q.sources e) ∧
  ∀ l ∈ q.links, LinkOK l ∨
    (Route E.snapshot E.redirects q.sources l ∧ coversRoute bs l = true)

def Structural (E : Environment) (q t : Tree) (a b : Analysis) (ev : Evidence) (bs : Bundle) : Prop :=
  Authorized (image q) (image t) a.menu bs ∧
  (∀ r ∈ ev.blocks, BlockRel E bs r) ∧
  ∀ p ∈ ev.transport, Corresponds E a b p

inductive ResultCode where
  | error | timeout | empty | rows
  deriving Repr, DecidableEq
structure ProofOfRun where
  snapshot : Nat
  executor : Nat
  origin : Tree
  sql : Tree
  result : ResultCode
  deriving DecidableEq, Repr

def usable (E : Environment) (initial candidate : Tree) (r : ProofOfRun) :=
  r.snapshot == E.snapshot && r.executor == E.executor && r.origin == initial &&
  r.sql == candidate && (r.result == .rows || r.result == .empty)

inductive Channel where
  | model | lookup | automatic | history | extracted
  deriving Repr, DecidableEq
structure Offer where
  source : Tree
  sql : Tree
  channel : Channel
  script : Bundle
  deriving DecidableEq, Repr
structure Session where
  initial : Tree
  current : Tree
  ledger : Snapshot
  ticket : Option ProofOfRun

def synced (E : Environment) (s : Session) : Prop :=
  (∃ a, E.analyze s.current = some a ∧ raw a = s.ledger.raw) ∧
  Disjoint (active s.ledger) s.ledger.history

def stagePlan (E : Environment) (s : Session) (o : Offer) : Option Snapshot := do
  if o.source != s.current then none else
  let a ← E.analyze s.current
  if raw a != s.ledger.raw then none else
  let b ← E.analyze o.sql
  let ev ← E.compile s.current o.sql
  if structural E s.current o.sql a b ev o.script then
    commit s.ledger (raw b) ev.transport
  else none

def accept (E : Environment) (s : Session) (o : Offer) (receipt : Option ProofOfRun) :
    Option Session := do
  let u ← stagePlan E s o
  if active u = ∅ then
    let r ← receipt
    if usable E s.initial o.sql r then return ⟨s.initial,o.sql,u,some r⟩ else none
  else return ⟨s.initial,o.sql,u,none⟩

def output (E : Environment) (s : Session) :=
  match s.ticket with
  | none => s.initial
  | some r => if decide (active s.ledger = ∅) && usable E s.initial s.current r
              then s.current else s.initial

def Checked (E : Environment) (s : Session) (o : Offer) (u : Snapshot) : Prop :=
  o.source = s.current ∧
  ∃ a b ev, E.analyze s.current = some a ∧ raw a = s.ledger.raw ∧
    E.analyze o.sql = some b ∧ E.compile s.current o.sql = some ev ∧
    Structural E s.current o.sql a b ev o.script ∧
    commit s.ledger (raw b) ev.transport = some u

structure IntegrationTargets : Prop where
  transfer : ∀ (E : Environment) a b p, existsPair E.correspondence a b p = true ↔ Corresponds E a b p
  block : ∀ E bs q, checkBlock E bs q = true ↔ BlockRel E bs q
  structuralIff : ∀ E q t a b e bs,
    structural E q t a b e bs = true ↔ Structural E q t a b e bs
  exact : ∀ E s o u, stagePlan E s o = some u ↔ Checked E s o u
  sourceIdentity : ∀ E s o r t, accept E s o r = some t → o.source = s.current ∧
    t.initial = s.initial ∧ t.current = o.sql
  privilege : ∀ E s o r ch, accept E s {o with channel := ch} r = accept E s o r
  stale : ∀ E s o r, o.source ≠ s.current → accept E s o r = none
  cannotRunOnClean : ∀ E s o r, active s.ledger = ∅ → accept E s o r = none
  noStutter : ∀ E s o r t, accept E s o r = some t → t.current ≠ s.current
  noOffPlan : ∀ E s o r t, accept E s o r = some t →
    ∀ p, image s.current p ≠ image t.current p →
      ∃ op ∈ o.script, ∃ w ∈ op.writes, w.pos = p ∧ w.old = image s.current p ∧
        w.next = image t.current p
  unchanged : ∀ E s o r t, accept E s o r = some t →
    ∀ p, (∀ op ∈ o.script, p ∉ slots op.writes) → image t.current p = image s.current p
  fresh : ∀ E s o r t, accept E s o r = some t → synced E t
  decrease : ∀ E s o r t, accept E s o r = some t →
    (active t.ledger).card < (active s.ledger).card
  retirement : ∀ E s o r t, accept E s o r = some t →
    t.ledger.history = s.ledger.history ∪ (active s.ledger \ active t.ledger)
  pairs : ∀ E s o r t ev, accept E s o r = some t →
    E.compile s.current o.sql = some ev → ∀ a b, (a,b) ∈ ev.transport →
    t.ledger.names a = some (key s.ledger.names a) ∧
    t.ledger.names b = some (key s.ledger.names a) ∧ key s.ledger.names a ∉ t.ledger.history
  locks : ∀ E s o r t, accept E s o r = some t →
    ∀ a b, s.ledger.names a = some b → t.ledger.names a = some b
  noImplicitRedirect : ∀ E s o r t ev, accept E s o r = some t →
    E.compile s.current o.sql = some ev → ∀ q ∈ ev.blocks, ∀ l ∈ q.links,
    ¬ LinkOK l → ∃ op ∈ o.script, op.family = .redirect
  noForeignEvidence : ∀ E s o r t ev, accept E s o r = some t →
    E.compile s.current o.sql = some ev → ∀ p ∈ ev.transport,
    ∃ x y, (x,y) ∈ E.correspondence ∧ x.id = p.1 ∧ y.id = p.2
  exactScript : ∀ E s o r t, accept E s o r = some t →
    (writesOf o.script).Perm (diff s.current t.current)
  partialNoTicket : ∀ E s o r t, accept E s o r = some t →
    active t.ledger ≠ ∅ → t.ticket = none ∧ output E t = s.initial
  receipt : ∀ E s o r t, accept E s o r = some t → active t.ledger = ∅ →
    ∃ a, r = some a ∧ t.ticket = some a ∧ a.origin = s.initial ∧
      a.sql = o.sql ∧ a.executor = E.executor ∧ a.snapshot = E.snapshot ∧
      (a.result = .rows ∨ a.result = .empty) ∧ output E t = o.sql
  missing : ∀ E s o u, stagePlan E s o = some u → active u = ∅ →
    accept E s o none = none
  atomic : ∀ E s o u r, stagePlan E s o = some u →
    (active u ≠ ∅ ∨ ∃ a, r = some a ∧ usable E s.initial o.sql a = true) →
    ∃ t, accept E s o r = some t ∧ t.ledger = u
  emptyAllowed : ∀ E s o u, stagePlan E s o = some u → active u = ∅ →
    (accept E s o (some ⟨E.snapshot,E.executor,s.initial,o.sql,.empty⟩)).isSome

end Suite
