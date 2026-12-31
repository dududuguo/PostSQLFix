import Continuity
set_option autoImplicit false

namespace P0.Bridge
open Eval Spec

/-- Decode a physical adapter key against ITS OWN query version. This decoder
    sees no Ref, Site, Hit, rows, matching graph, or persistent dictionary. -/
def unpack : Adapter.Path → Option Nat
  | ("block",some i)::_ => some i
  | _ => none
def decode (q : Query) (k : Raw) : Option Fault := do
  let .binding (.bound rp op (.physical table slot) col) := k | none
  let r ← unpack rp
  let i ← unpack op
  let b ← q[i]?
  let d ← b.sources[slot]?
  if r >= q.length || rp != path q r || op != path q i || table != d.table then none
  else
    let ordinal := ((b.sources.take slot).map Source.table).count table
    return ⟨⟨r,i,table,ordinal⟩,col⟩

/-- Encode stable roles in a separate namespace for the frozen ledger.
    These tokens are never passed off as raw AST locations. -/
def token (f : Fault) : Raw :=
  .binding (.bound [("reader",some f.role.reader)] [("owner",some f.role.owner)]
    (.physical f.role.table f.role.occurrence) f.field)
def decodeAll (q : Query) (xs : List Raw) : List Raw :=
  ((xs.filterMap (decode q)).map token).eraseDups
def input (c : Context) (s : State) (a : Offer) : Adapter.Ledger.Input :=
  let accepted := (active c.db s.point.tip).map token
  ⟨accepted, decodeAll s.point.tip a.proof.previous, decodeAll a.target a.proof.proposed,
    s.point.history.map token, [], []⟩
def project (c : Context) (s : State) : Adapter.Identity.State :=
  ⟨(active c.db s.point.tip).map token,fun _ => none,s.point.history.map token⟩

structure Targets : Prop where
  decodeExact : ∀ db q x f, Supported db q → At db q x f → decode q (raw q x) = some f
  decodable : ∀ db q k, Supported db q → Reported db q k →
    ∃ f, decode q k = some f ∧ Present db q f
  decodeIff : ∀ db q x t y f g, Supported db q → Supported db t →
    At db q x f → At db t y g →
    (decode q (raw q x) = decode t (raw t y) ↔ SameFault db q x t y)
  injective : Function.Injective token
  versioned : ∀ db q t e k u f, Supported db q → Supported db t →
    verify db q t e = true → (k,u) ∈ e.links → decode q k = some f → decode t u = some f
  total : ∀ db q xs, Supported db q → (∀ k, k ∈ xs ↔ Reported db q k) →
    (decodeAll q xs).Perm ((active db q).map token)
  oldGate : ∀ c s a, Supported c.db s.point.tip → Supported c.db a.target →
    verify c.db s.point.tip a.target a.proof = true →
    (Adapter.Ledger.check (input c s a) = true ↔
      Fewer c.db s.point.tip a.target ∧ (∀ f ∈ s.point.history, ¬Present c.db a.target f))
  frozenStep : ∀ c s a u, attempt c s a = some u →
    Adapter.Identity.Step (project c s) (project c u)
  frozenRun : ∀ c s xs, Adapter.Identity.Reach (project c s) (project c (scan c s xs))
  actualLedger : ∀ c s a u, attempt c s a = some u →
    let out := Adapter.Ledger.run (input c s a)
    Adapter.Identity.Same out.active (project c u).active ∧
    Adapter.Identity.Same out.history (project c u).history
end P0.Bridge
