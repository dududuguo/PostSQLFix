import Migration
set_option autoImplicit false
namespace P0
open Eval Spec

/- Identity comparison can tolerate a fresh prefix of other tables.
   Binding authorization separately forbids ANY change to FROM tables.
   A reference may be renamed but cannot silently change its source. -/
namespace Eval
def sameBlock (a b : Block) : Bool :=
  let front := b.sources.take (b.sources.length - a.sources.length)
  let tail := b.sources.drop front.length
  a.skeleton == b.skeleton && a.correlated == b.correlated &&
  a.refs.length == b.refs.length &&
  tail.map Source.table == a.sources.map Source.table &&
  front.all fun d => !(a.sources.map Source.table).contains d.table
def sameRead (db : Catalog) (q t : Query) (x y : Site) :=
  referent q x == referent t y && (x.ref.field == y.ref.field || (broken db q x).isSome)
def frameOK (db : Catalog) (q t : Query) :=
  q.length == t.length && (q.zip t).all (fun p =>
    sameBlock p.1 p.2 && p.1.sources.length == p.2.sources.length) &&
  ((sites q).zip (sites t)).all fun p => sameRead db q t p.1 p.2
end Eval

namespace Spec
def Supported (db : Catalog) (q : Query) :=
  q ≠ [] ∧
  (∀ b ∈ q, (b.sources.map Source.binder).Nodup ∧
    ∀ d ∈ b.sources, d.binder ≠ "" ∧ ∃ cols, db d.table = some cols) ∧
  ∀ x, Occurs q x → x.ref.field ≠ "" ∧ ∃ r, Reads q x r
def Extension (a b : Block) :=
  a.skeleton = b.skeleton ∧ a.correlated = b.correlated ∧ a.refs.length = b.refs.length ∧
  ∃ front, b.sources.map Source.table = front ++ a.sources.map Source.table ∧
    ∀ name ∈ front, name ∉ a.sources.map Source.table
def Paired {α : Type} (R : α → α → Prop) (xs ys : List α) :=
  xs.length = ys.length ∧ ∀ x y, (x,y) ∈ xs.zip ys → R x y
def Preserved (a b : Block) :=
  a.skeleton = b.skeleton ∧ a.correlated = b.correlated ∧ a.refs.length = b.refs.length ∧
    a.sources.map Source.table = b.sources.map Source.table
def FrameOK (db : Catalog) (q t : Query) :=
  Paired Preserved q t ∧ Paired (fun x y =>
    ∃ r, Reads q x r ∧ Reads t y r ∧
      (¬Missing db r x.ref.field → y.ref.field = x.ref.field)) (sites q) (sites t)
def Fewer (db : Catalog) (q t : Query) :=
  ∃ a b, Represents db q a ∧ Represents db t b ∧ b.length < a.length
end Spec

inductive Result where
  | sql | infra | malformed | empty | rows
  deriving Repr, DecidableEq
def success (r : Result) := r == .rows || r == .empty
structure Cursor where
  tip : Query
  history : List Fault
  commits : Nat
  retries : Nat
  spent : Nat
  deriving Repr, DecidableEq
structure Request where
  session : Nat
  executor : Nat
  snapshot : Option Nat
  origin : Query
  point : Cursor
  deriving Repr, DecidableEq
structure Receipt where
  request : Request
  result : Result
  deriving Repr, DecidableEq
/-- Only the external observer can supply an execution event. A missing
    snapshot denotes no database version guarantee. No draft carries a receipt. -/
structure Context where
  db : Catalog
  session : Nat
  executor : Nat
  snapshot : Option Nat
  origin : Query
  k : Nat
  limit : Nat
  observe : Request → Option Receipt
structure State where
  point : Cursor
  ticket : Option Receipt
  deriving Repr, DecidableEq
structure Offer where
  source : Request
  target : Query
  proof : Evidence
  deriving Repr, DecidableEq

def start (c : Context) : State := ⟨⟨c.origin,[],0,0,0⟩,none⟩
def request (c : Context) (p : Cursor) : Request :=
  ⟨c.session,c.executor,c.snapshot,c.origin,p⟩
def fetch (c : Context) (p : Cursor) : Option Receipt := do
  let a ← c.observe (request c p)
  if a.request == request c p then some a else none
def enabled (c : Context) (s : State) :=
  ((fetch c (start c).point).map Receipt.result == some .sql) &&
  s.ticket.isNone && s.point.retries < c.k && s.point.spent < c.limit &&
  supported c.db s.point.tip && !(active c.db s.point.tip).isEmpty

def candidate (c : Context) (p : Cursor) (t : Query) : Cursor :=
  let gone := (active c.db p.tip).filter fun f => !(active c.db t).contains f
  ⟨t,p.history ++ gone,p.commits+1,0,p.spent+1⟩

/-- Recompute the sets from both queries. Execution is consulted only at
    a clean target. An unsuccessful observation cannot install staged history. -/
def attempt (c : Context) (s : State) (a : Offer) : Option State := do
  let p := s.point
  let old := active c.db p.tip
  let next := active c.db a.target
  if !enabled c s || a.source != request c p || !supported c.db a.target ||
      !frameOK c.db p.tip a.target || !verify c.db p.tip a.target a.proof ||
      next.length >= old.length || next.any (fun k => p.history.contains k)
    then none
  else
    let t := candidate c p a.target
    if next.isEmpty then
      let r ← fetch c t
      if success r.result then some ⟨t,some r⟩ else none
    else some ⟨t,none⟩

def step (c : Context) (s : State) (a : Offer) :=
  if enabled c s then
    (attempt c s a).getD {s with point := {s.point with
      retries := s.point.retries + 1, spent := s.point.spent + 1}}
  else s
def scan (c : Context) (s : State) (xs : List Offer) := xs.foldl (step c) s
def run (c : Context) (xs : List Offer) := scan c (start c) xs
def tip (c : Context) (xs : List Offer) := (run c xs).point.tip

namespace Spec
def Observed (c : Context) (p : Cursor) (z : Result) :=
  let req : Request := ⟨c.session,c.executor,c.snapshot,c.origin,p⟩
  c.observe req = some ⟨req,z⟩
def Executed (c : Context) (p : Cursor) := Observed c p .rows ∨ Observed c p .empty
def HUpdate (db : Catalog) (p t : Cursor) :=
  ∀ f, f ∈ t.history ↔ f ∈ p.history ∨ (Present db p.tip f ∧ ¬Present db t.tip f)
def Allowed (c : Context) (s : State) (a : Offer) :=
  Observed c (start c).point .sql ∧ s.ticket = none ∧
  s.point.retries < c.k ∧ s.point.spent < c.limit ∧
  a.source = request c s.point ∧ Supported c.db s.point.tip ∧ Supported c.db a.target ∧
  FrameOK c.db s.point.tip a.target ∧ Faithful c.db s.point.tip a.target a.proof ∧
  Fewer c.db s.point.tip a.target ∧ (∀ f ∈ s.point.history, ¬Present c.db a.target f) ∧
  (Clean c.db a.target → Executed c (candidate c s.point a.target))
end Spec

structure GateTargets : Prop where
  parseDomain : ∀ db q, supported db q = true ↔ Supported db q
  extension : ∀ a b, sameBlock a b = true ↔ Extension a b
  frame : ∀ db q t, Supported db q → Supported db t →
    (frameOK db q t = true ↔ FrameOK db q t)
  progress : ∀ db q t, Fewer db q t ↔ (active db t).length < (active db q).length
  exactGate : ∀ c s a, (∃ u, attempt c s a = some u) ↔ Allowed c s a
  fromFixed : ∀ c s a u, attempt c s a = some u →
    s.point.tip.map (fun b => b.sources.map Source.table) =
      u.point.tip.map (fun b => b.sources.map Source.table)
  skeletonFixed : ∀ c s a u, attempt c s a = some u →
    s.point.tip.map Block.skeleton = u.point.tip.map Block.skeleton
  commit : ∀ c s a u, attempt c s a = some u →
    u.point.tip = a.target ∧ HUpdate c.db s.point u.point ∧
    u.point.commits = s.point.commits + 1 ∧ u.point.retries = 0 ∧
    u.point.spent = s.point.spent + 1
  noCapture : ∀ c s a u x y r, attempt c s a = some u →
    (x,y) ∈ (sites s.point.tip).zip (sites a.target) → Reads s.point.tip x r →
    Reads u.point.tip y r ∧ (¬Missing c.db r x.ref.field → y.ref.field = x.ref.field)
  noFakeProgress : ∀ c s a, (∀ f, Present c.db s.point.tip f → Present c.db a.target f) →
    attempt c s a = none
  strictRetirement : ∀ c s a u, attempt c s a = some u →
    ∃ f, Present c.db s.point.tip f ∧ ¬Present c.db u.point.tip f ∧ f ∈ u.point.history
  carried : ∀ c s a u x y f, attempt c s a = some u → At c.db s.point.tip x f →
    SameFault c.db s.point.tip x a.target y → f ∉ u.point.history
  rejected : ∀ c s a, attempt c s a = none →
    (step c s a).point.tip = s.point.tip ∧ (step c s a).point.history = s.point.history ∧
    (step c s a).point.commits = s.point.commits ∧ (step c s a).ticket = s.ticket
  stale : ∀ c s a, a.source ≠ request c s.point → attempt c s a = none
  lossless : ∀ c s a u, attempt c s a = some u →
    attempt c s {a with proof := evidence c.db s.point.tip a.target} = some u
  noSilentMove : ∀ c s a x y, SameFault c.db s.point.tip x a.target y →
    (raw s.point.tip x,raw a.target y) ∉ a.proof.links → attempt c s a = none
end P0
