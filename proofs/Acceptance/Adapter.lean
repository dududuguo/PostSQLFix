import Std

/- The boundary starts at parsed slots, interned *exact* values and
   observations. A Nat used as an object token is injective over live owners.
   Identifier folding takes place before the model, never on AST paths. -/
namespace Adapter
abbrev Path := List (String × Option Nat)
abbrev Name := String
inductive Source where
  | base (table : Name)
  | derived (producer : Path)
  deriving DecidableEq, Repr
abbrev Entry := Name × Source
structure Block where
  path : Path
  entries : List Entry
  deriving DecidableEq, Repr
structure Frame where
  block : Block
  visible : List Name
  deriving DecidableEq, Repr

namespace Scope
-- input order is SQLGlot selected_sources order. Never sort by alias.
def path (up : Path) : Path := up.reverse
def directory (xs : List Entry) : Option (List Entry) :=
  if (xs.map Prod.fst).Nodup then some xs else none
-- CTE candidates in enumeration order. A tie selects the later entry.
def prefer (old : Option Path) (p : Path) : Option Path :=
  match old with
  | none => some p
  | some q => if p.length ≥ q.length then some p else old
def cte (xs : List Path) := xs.foldl prefer none
def resolve (qualified : Bool) (src : Source) (xs : List Path) :=
  if qualified then src else (cte xs).map Source.derived |>.getD src

-- A comma resets the chain. The right operand is visible in its own ON.
structure Edge where
  comma : Bool
  alias : Name
  deriving Repr
def extend (xs : List Name) (j : Edge) := if j.comma then [j.alias] else xs ++ [j.alias]
def chain (xs : List Name) (js : List Edge) := js.foldl extend xs
def common (a : Name) (uses : List (List Name)) : Prop := ∀ xs ∈ uses, a ∈ xs
-- visible_entries restricts by prefix, separately from join_chain.
def restrictTo (all later : List Name) := all.filter fun a => decide (a ∉ later)
def slots (f : Frame) := f.block.entries.filter fun e => decide (e.1 ∈ f.visible)
def collect : List (Frame × Bool) → List Frame
  | [] => []
  | (f, allowOuter)::fs => f :: if allowOuter then collect fs else []
end Scope

inductive Role where
  | physical (table : Name) (baseOrdinal : Nat)
  | exported (producer : Path) (ordinal : Nat)
  deriving DecidableEq, Repr
inductive Binding where
  | bound (reader owner : Path) (role : Role) (field : Name)
  | unresolved (reader : Path) (alias field : Name)
  deriving DecidableEq, Repr
namespace Bind
open Scope
def physical (e : Entry) : Bool := match e.2 with
  | .base _ => true
  | _ => false
def role (before : List Entry) : Source → Role
  | .base t => .physical t (before.filter physical).length
  | .derived p => .exported p before.length
def locate (b : Block) (a : Name) : Option Role :=
  let before := b.entries.takeWhile fun e => decide (e.1 ≠ a)
  (b.entries.find? fun e => decide (e.1 = a)).map fun e => role before e.2
def pick (a : Name) (xs : List Entry) : Option Name :=
  if a = "" then match xs with
    | [e] => some e.1
    | _ => none
  else some a
def key (r : Path) (a c : Name) : List Frame → Binding
  | [] => .unresolved r a c
  | f :: fs =>
    let xs := slots f
    if xs = [] then key r a c fs else
    match pick a xs with
    | none => .unresolved r a c
    | some x =>
      if x ∈ xs.map Prod.fst then
        match locate f.block x with
        | some k => .bound r f.block.path k c
        | none => .unresolved r a c
      else key r a c fs
end Bind

-- Namespaced injective encodings of the python tuple variants.
inductive Key where
  | slot (slot : Nat)
  | binding (b : Binding)
  | grouping (component : Name) (table col : Option Name) (scope : Option Path)
  | function (identity : Option Name)
  | other (kind component target : Name) (scope : Nat)
  deriving DecidableEq, Repr
namespace Identity
-- fallback is already normalized by the dialect/grouping/generic branch.
def raw (recSlot : Option Nat) (binding : Option Binding) (fallback : Key) :=
  match recSlot, binding with
  | some i, _ => Key.slot i
  | none, some k => Key.binding k
  | none, none => fallback
abbrev Locks := Key → Option Key
def canon (m : Locks) (k : Key) := (m k).getD k
-- Only actionable diagnostics enter this input. Cardinality counts identities.
def keys (m : Locks) (xs : List Key) := (xs.map (canon m)).eraseDups
def Extends (m n : Locks) := ∀ k v, m k = some v → n k = some v
def Fresh (m n : Locks) (a b h : List Key) :=
  ∀ k v, m k = none → n k = some v →
  (k ∈ a ∨ k ∈ b) ∧ k ∉ h ∧ v ∈ keys m a ∧ v ∈ keys n b
def Stable (m n : Locks) (a : List Key) := ∀ k ∈ a, canon m k = canon n k
def Disjoint (h b : List Key) := ∀ k ∈ b, k ∉ h
def Same (xs ys : List Key) := ∀ k, k ∈ xs ↔ k ∈ ys
structure State where
  active : List Key
  locks : Locks
  history : List Key
def Gate (s : State) (previous : List Key) (t : State) : Prop :=
  Same previous s.active ∧ Extends s.locks t.locks ∧ Stable s.locks t.locks s.active ∧
  Fresh s.locks t.locks s.active t.active s.history ∧
  Disjoint s.history (keys t.locks t.active) ∧
  (keys t.locks t.active).length < (keys s.locks s.active).length
def Step (s t : State) := Gate s s.active t ∧
  ∀ k, k ∈ t.history ↔ k ∈ s.history ∨
    (k ∈ keys s.locks s.active ∧ k ∉ keys t.locks t.active)
inductive Reach : State → State → Prop
  | refl (s) : Reach s s
  | next {s t u} : Reach s t → Step t u → Reach s u
end Identity

namespace Receipt
-- Rows distinguish None, empty list/tuple, nonempty list/tuple and malformed.
inductive Rows where
  | absent | zero | many | invalid
  deriving DecidableEq, Repr
inductive Error where
  | none | empty | sql | infra | invalid
  deriving DecidableEq, Repr
inductive Result where
  | rows | empty | sql | infra | malformed
  deriving DecidableEq, Repr
def normalize (pair : Bool) (rs : Rows) (err : Error) : Result :=
  if !pair then .malformed else match rs, err with
  | .many, .none => .rows
  | .absent, .empty | .zero, .empty => .empty
  | .absent, .sql | .zero, .sql => .sql
  | .absent, .infra | .zero, .infra => .infra
  | _, _ => .malformed
def ok (r : Result) := r = .rows ∨ r = .empty
-- stamp fields are injective snapshots, not digests. Tip includes ledger_stamp.
structure Stamp where
  monitor : Nat
  tip : Nat
  executor : Nat
  snapshot : Option Nat
  deriving DecidableEq, Repr
structure Proof where
  sql : String
  status : Result
  deriving DecidableEq, Repr
structure View where
  initial : String
  original : String
  candidate : String
  tipSQL : String
  originSQL : String
  originOwner : Nat
  requestedOwner : Nat
  now : Stamp
  start : Result
  clean : Bool
  live : Bool
  deriving DecidableEq, Repr
-- MySQL, concrete orchestrator with an origin. Excludes legacy SQL callers.
def Owner (v : View) : Prop :=
  v.initial = v.original ∧ v.originSQL = v.original ∧ v.tipSQL = v.candidate ∧
  v.originOwner = v.requestedOwner ∧ v.now.executor = v.requestedOwner
def Base (v : View) (p : Proof) : Prop :=
  v.start = .sql ∧ v.original ≠ v.candidate ∧ v.clean = true ∧ v.live = true ∧
  Owner v ∧ p.sql = v.candidate ∧ ok p.status
def Old (v : View) (p : Proof) (st : Option Stamp) :=
  Base v p ∧ (st = none ∨ st = some v.now)
abbrev Seal := Option (Stamp × Proof)
def Issue (v : View) (p : Proof) : Seal := some (v.now,p)
def Publish (v : View) (p : Proof) (s : Seal) : Prop :=
  Base v p ∧ s = some (v.now,p)
instance (v : View) (p : Proof) (s : Seal) : Decidable (Publish v p s) := by
  unfold Publish Base Owner ok
  infer_instance
def deliver (v : View) (p : Proof) (s : Seal) : String × Result :=
  if _ : Publish v p s then (v.candidate,p.status) else (v.original,v.start)
end Receipt

namespace Scope
structure Targets : Prop where
  pathRoundtrip : ∀ xs, (path xs).reverse = xs
  pathInjective : ∀ xs ys, path xs = path ys → xs = ys
  pathChild : ∀ x xs, path (x::xs) = path xs ++ [x]
  directoryExact : ∀ xs ys, (directory xs = some ys ↔ (xs.map Prod.fst).Nodup ∧ ys = xs)
  directoryReject : ∀ xs, (directory xs = none ↔ ¬(xs.map Prod.fst).Nodup)
  duplicate : ∀ a s t l m r, directory (l ++ [(a,s)] ++ m ++ [(a,t)] ++ r) = none
  actualProducer : ∀ xs p, cte xs = some p → p ∈ xs
  deepest : ∀ xs p q, cte xs = some p → q ∈ xs → q.length ≤ p.length
  lastTie : ∀ xs p, (∀ q ∈ xs, q.length ≤ p.length) → cte (xs ++ [p]) = some p
  noProducer : ∀ xs, (cte xs = none ↔ xs = [])
  qualified : ∀ src xs, resolve true src xs = src
  resolveCte : ∀ src xs p, cte xs = some p → resolve false src xs = .derived p
  segment : ∀ xs js ks, chain xs (js ++ ks) = chain (chain xs js) ks
  commaReset : ∀ xs js a ks, chain xs (js ++ [⟨true,a⟩] ++ ks) = chain [a] ks
  explicit : ∀ xs js, (∀ j ∈ js, j.comma = false) → chain xs js = xs ++ js.map Edge.alias
  lastVisible : ∀ xs js j, j.alias ∈ chain xs (js ++ [j])
  commonSplit : ∀ a xs ys, (common a (xs ++ ys) ↔ common a xs ∧ common a ys)
  noCapture : ∀ a xs ys, ¬common a xs → ¬common a (xs ++ ys)
  prefixExact : ∀ a xs ys, (a ∈ restrictTo xs ys ↔ a ∈ xs ∧ a ∉ ys)
  slotsExact : ∀ f e, (e ∈ slots f ↔ e ∈ f.block.entries ∧ e.1 ∈ f.visible)
  barrier : ∀ xs f ys, collect (xs ++ [(f,false)] ++ ys) = collect (xs ++ [(f,false)])
  openChain : ∀ xs, collect (xs.map fun f => (f,true)) = xs
  order : ∀ xs, (collect xs).IsPrefix (xs.map Prod.fst)
  distinctOrders : ∃ xs j, restrictTo xs [] ≠ chain xs [j] ∧ j.comma = true
end Scope

namespace Bind
open Scope
structure Targets : Prop where
  baseOrdinal : ∀ xs t, role xs (.base t) = .physical t (xs.filter physical).length
  derivedOrdinal : ∀ xs p, role xs (.derived p) = .exported p xs.length
  selfJoin : ∀ xs a t ys, role xs (.base t) ≠ role (xs ++ [(a,.base t)] ++ ys) (.base t)
  skipDerived : ∀ xs a p t, role (xs ++ [(a,.derived p)]) (.base t) = role xs (.base t)
  splitLocate : ∀ p xs a s ys, a ∉ xs.map Prod.fst →
    locate ⟨p,xs ++ [(a,s)] ++ ys⟩ a = some (role xs s)
  absent : ∀ b a, (locate b a = none ↔ a ∉ b.entries.map Prod.fst)
  freshSuffix : ∀ b a k ys, locate b a = some k →
    locate {b with entries := b.entries ++ ys} a = some k
  emptyFrames : ∀ r a c, key r a c [] = .unresolved r a c
  skipHidden : ∀ r a c f fs, a ≠ "" → a ∉ (slots f).map Prod.fst →
    key r a c (f::fs) = key r a c fs
  nearest : ∀ r a c f fs k, a ≠ "" → a ∈ (slots f).map Prod.fst →
    locate f.block a = some k → key r a c (f::fs) = .bound r f.block.path k c
  qualifiedPrefix : ∀ r a c fs gs, a ≠ "" → (∀ f ∈ fs, a ∉ (slots f).map Prod.fst) →
    key r a c (fs ++ gs) = key r a c gs
  bareSingle : ∀ r c f fs e k, slots f = [e] → locate f.block e.1 = some k →
    key r "" c (f::fs) = .bound r f.block.path k c
  bareAmbiguous : ∀ r c f fs, 2 ≤ (slots f).length →
    key r "" c (f::fs) = .unresolved r "" c
  bareSkip : ∀ r c f fs, slots f = [] → key r "" c (f::fs) = key r "" c fs
  witness : ∀ r a c fs p k, key r a c fs = .bound r p k c →
    ∃ f ∈ fs, ∃ x ∈ (slots f).map Prod.fst, f.block.path = p ∧ locate f.block x = some k
  shadow : ∀ r a c f fs gs, a ≠ "" → a ∈ (slots f).map Prod.fst →
    key r a c (f::fs) = key r a c (f::gs)
  sameRole : ∀ r a b c p s fs gs, a ≠ "" → b ≠ "" →
    key r a c (⟨⟨p,[(a,s)]⟩,[a]⟩::fs) = key r b c (⟨⟨p,[(b,s)]⟩,[b]⟩::gs)
  readerSeparated : ∀ r q a b c d fs gs, key r a c fs = key q b d gs → r = q
  fieldSeparated : ∀ r q a b c d fs gs, key r a c fs = key q b d gs → c = d
  ownerSeparated : ∀ r p q k c, Binding.bound r p k c = .bound r q k c → p = q
  barrierStable : ∀ r a c xs f ys, key r a c (collect (xs ++ [(f,false)] ++ ys)) =
    key r a c (collect (xs ++ [(f,false)]))
  collisionExample : ∃ r a c f g, f.block.entries ≠ g.block.entries ∧
    key r a c [f] = key r a c [g] ∧ a ≠ "" ∧ slots f ≠ [] ∧ slots g ≠ []
end Bind

namespace Identity
structure Targets : Prop where
  recursiveFirst : ∀ i b k, raw (some i) b k = .slot i
  bindingFirst : ∀ b k, raw none (some b) k = .binding b
  diagnosticNoise : ∀ b k l, raw none (some b) k = raw none (some b) l
  bindingDistinct : ∀ b c k l, (raw none (some b) k = raw none (some c) l ↔ b = c)
  disjointTags : ∀ i b k, raw (some i) (some b) k ≠ raw none (some b) k
  groupingScope : ∀ t c p q a, Key.grouping a t c p = .grouping a t c q → p = q
  unlocked : ∀ m k, m k = none → canon m k = k
  flat : ∀ m k v, m k = some v → canon m k = v
  membership : ∀ k m xs, (k ∈ keys m xs ↔ ∃ x ∈ xs, canon m x = k)
  noDuplicates : ∀ m xs, (keys m xs).Nodup
  quotient : ∀ m xs ys, Same xs ys → (keys m xs).Perm (keys m ys)
  stableCount : ∀ m n xs, Stable m n xs → keys m xs = keys n xs
  lockPersistence : ∀ m n k v, Extends m n → m k = some v → canon n k = v
  freshSupported : ∀ s prev t k v, Gate s prev t → s.locks k = none → t.locks k = some v →
    (k ∈ s.active ∨ k ∈ t.active) ∧ k ∉ s.history ∧ v ∈ keys s.locks s.active ∧ v ∈ keys t.locks t.active
  rawRequired : ∀ s prev t, ¬Same prev s.active → ¬Gate s prev t
  historyVeto : ∀ s prev t k, k ∈ s.history → k ∈ keys t.locks t.active → ¬Gate s prev t
  noRelabel : ∀ s prev t k, Gate s prev t → k ∈ s.active → canon s.locks k = canon t.locks k
  terminal : ∀ s t, s.active = [] → ¬Step s t
  descent : ∀ s t, Step s t → (keys t.locks t.active).length < (keys s.locks s.active).length
  exactRetire : ∀ s t k, Step s t → k ∉ s.history →
    (k ∈ t.history ↔ k ∈ keys s.locks s.active ∧ k ∉ keys t.locks t.active)
  reachLocks : ∀ s t, Reach s t → Extends s.locks t.locks
  reachHistory : ∀ s t k, Reach s t → k ∈ s.history → k ∈ t.history
  reachClean : ∀ s t, Reach s t → Disjoint s.history (keys s.locks s.active) →
    Disjoint t.history (keys t.locks t.active)
  lockedNeverReturns : ∀ s t u k v, Step s t → Reach t u → t.locks k = some v →
    v ∈ t.history → k ∉ u.active
  noCycle : ∀ s t, Step s t → ¬Reach t s
  noPhantomProgress : ∀ s t, Same s.active t.active → ¬Step s t
  rawMismatchExample : ∃ s t xs, keys s.locks xs = keys s.locks s.active ∧
    Step s t ∧ ¬Gate s xs t
  moveExample : ∃ s t a b, a ≠ b ∧ s.active ≠ [] ∧ t.active = [b] ∧
    a ∈ s.active ∧ b ∉ s.active ∧ s.locks b = none ∧ t.locks b = some a ∧
    Step s t ∧ a ∉ t.history
  replacementAllowed : ∃ s t k, Step s t ∧ k ∈ keys t.locks t.active ∧ k ∉ keys s.locks s.active
end Identity

namespace Receipt
structure Targets : Prop where
  exactRows : ∀ b r e, (normalize b r e = .rows ↔ b = true ∧ r = .many ∧ e = .none)
  exactEmpty : ∀ b r e, (normalize b r e = .empty ↔ b = true ∧ (r = .zero ∨ r = .absent) ∧ e = .empty)
  exactSql : ∀ b r e, (normalize b r e = .sql ↔ b = true ∧ (r = .zero ∨ r = .absent) ∧ e = .sql)
  exactInfra : ∀ b r e, (normalize b r e = .infra ↔ b = true ∧ (r = .zero ∨ r = .absent) ∧ e = .infra)
  invalidPair : ∀ r e, normalize false r e = .malformed
  conflicting : ∀ e, e ≠ .none → normalize true .many e = .malformed
  silentEmpty : normalize true .zero .none = .malformed
  absentRows : normalize true .absent .none = .malformed
  malformedVeto : ∀ b e, ¬ok (normalize b .invalid e)
  infraVeto : ∀ b r, ¬ok (normalize b r .infra)
  exactSeal : ∀ v p w q, (Publish v p (Issue w q) ↔ Base v p ∧ w.now = v.now ∧ q = p)
  canIssue : ∀ v p, Base v p → Publish v p (Issue v p)
  noMissing : ∀ v p, ¬Publish v p none
  noSwap : ∀ v p q s, Publish v p s → Publish v q s → p = q
  noRetag : ∀ v p q, p.status ≠ q.status → ¬Publish v p (Issue v q)
  byteExact : ∀ v p s, Publish v p s → p.sql = v.candidate ∧ v.tipSQL = v.candidate
  ownerExact : ∀ v p s, Publish v p s → v.originOwner = v.now.executor ∧ v.requestedOwner = v.now.executor
  staleMonitor : ∀ v w p q, w.now.monitor ≠ v.now.monitor → ¬Publish v p (Issue w q)
  staleTip : ∀ v w p q, w.now.tip ≠ v.now.tip → ¬Publish v p (Issue w q)
  staleSnapshot : ∀ v w p q, w.now.snapshot ≠ v.now.snapshot → ¬Publish v p (Issue w q)
  staleExecutor : ∀ v w p q, w.now.executor ≠ v.now.executor → ¬Publish v p (Issue w q)
  originalProtected : ∀ v p s, ok v.start → deliver v p s = (v.original,v.start)
  outage : ∀ v p s, v.start = .infra → deliver v p s = (v.original,v.start)
  dirty : ∀ v p s, v.clean = false → ¬Publish v p s
  deadTip : ∀ v p s, v.live = false → ¬Publish v p s
  noChange : ∀ v p s, v.original = v.candidate → ¬Publish v p s
  publishIff : ∀ v p s, ((deliver v p s).1 ≠ v.original ↔ Publish v p s)
  preserveOutcome : ∀ v p s, Publish v p s → deliver v p s = (p.sql,p.status) ∧ ok p.status
  rollback : ∀ v p s, ¬Publish v p s → deliver v p s = (v.original,v.start)
  refines : ∀ v p s, Publish v p s → Old v p (s.map Prod.fst)
  lostSealExample : ∃ v p, Old v p none ∧ ¬Publish v p none
  retagExample : ∃ v p q, p.status = .rows ∧ q.status = .empty ∧
    Publish v p (Issue v p) ∧ Old v q (some v.now) ∧ ¬Publish v q (Issue v p)
  absentSnapshotExample : ∃ v p, v.now.snapshot = none ∧ Publish v p (Issue v p)
end Receipt

namespace Pipeline
open Scope Bind Identity Receipt
structure Site where
  reader : Path
  alias : Name
  field : Name
  frames : List (Frame × Bool)
  slot : Option Nat
def extract (x : Site) : Key :=
  raw x.slot (some (key x.reader x.alias x.field (collect x.frames))) (.function none)
def activeKeys (m : Locks) (xs : List Site) := keys m (xs.map extract)
-- The outer verifier supplies a frame-checked transition, not just a draft.
def Eligible (s t : State) (xs : List Site) (v : View) (p : Proof) (stamp : Seal) :=
  Step s t ∧ Same t.active (xs.map extract) ∧
  (v.clean = true ↔ keys t.locks t.active = []) ∧ Publish v p stamp
def Runs : State → List State → State → Prop
  | s, [], t => s = t
  | s, u::us, t => Step s u ∧ Runs u us t

structure Targets : Prop where
  slotDominates : ∀ (s t : Site) i, s.slot = some i → t.slot = some i → extract s = extract t
  pathWitness : ∀ x p k, extract x = .binding (.bound x.reader p k x.field) →
    ∃ f ∈ collect x.frames, ∃ a ∈ (slots f).map Prod.fst, f.block.path = p ∧ locate f.block a = some k
  captureAvoided : ∀ (x : Site) fs f outer, x.frames = fs ++ [(f,false)] →
    extract {x with frames := x.frames ++ outer} = extract x
  aliasStable : ∀ r a b c p s fs gs, a ≠ "" → b ≠ "" →
    extract ⟨r,a,c,(⟨⟨p,[(a,s)]⟩,[a]⟩,true)::fs,none⟩ =
    extract ⟨r,b,c,(⟨⟨p,[(b,s)]⟩,[b]⟩,true)::gs,none⟩
  foldOrder : ∀ (xs ys : List Site) m, xs.Perm ys → (activeKeys m xs).Perm (activeKeys m ys)
  historyBlock : ∀ (s t : State) x, extract x ∈ t.active → canon t.locks (extract x) ∈ s.history → ¬Step s t
  carry : ∀ s t x y, Step s t → extract x ∈ s.active → extract y ∈ t.active →
    canon s.locks (extract x) = canon t.locks (extract y) →
    canon s.locks (extract x) ∉ t.history
  noReturn : ∀ s t u x k, Step s t → Reach t u → t.locks (extract x) = some k →
    k ∈ t.history → extract x ∉ u.active
  runsReach : ∀ s xs t, Runs s xs t → Reach s t
  lengthBound : ∀ s xs t, Runs s xs t →
    xs.length + (keys t.locks t.active).length ≤ (keys s.locks s.active).length
  cleanTerminal : ∀ s xs t, Runs s xs t → t.active = [] → ∀ u us, ¬Runs s (xs ++ [u]) us
  noOutstanding : ∀ s t xs v p stamp, Eligible s t xs v p stamp → xs = [] ∧ t.active = []
  retiredAll : ∀ s t xs v p stamp, Eligible s t xs v p stamp →
    ∀ k ∈ keys s.locks s.active, k ∈ t.history
  noMissing : ∀ s t xs v p, ¬Eligible s t xs v p none
  noPartial : ∀ s t x xs v p stamp, ¬Eligible s t (x::xs) v p stamp
  exactOrigin : ∀ s t xs v p w q, Eligible s t xs v p (Issue w q) →
    v.now = w.now ∧ p = q ∧ p.sql = v.candidate ∧ v.initial = v.original
  success : ∀ s t xs v p stamp, Eligible s t xs v p stamp →
    deliver v p stamp = (v.candidate,p.status) ∧ ok p.status
  examplePair : ∃ s t v p q, s.history = [] ∧ s.active.length = 1 ∧
    p.status = .rows ∧ q.status = .empty ∧ Eligible s t [] v p (Issue v p) ∧
    Eligible s t [] v q (Issue v q) ∧ ¬Eligible s t [] v q (Issue v p)
end Pipeline

namespace Ledger
open Identity
-- A Python dict is exported once, with unique keys and no tombstones.
abbrev Map := List (Key × Key)
def read (m : Map) (k : Key) : Option Key :=
  (m.find? fun e => decide (e.1 = k)).map Prod.snd
def Domain (m : Map) := m.map Prod.fst
structure Input where
  accepted : List Key
  previous : List Key
  proposed : List Key
  retired : List Key
  locked : Map
  staged : Map
def before (i : Input) : State := ⟨i.accepted, read i.locked, i.retired⟩
def after (i : Input) : State := ⟨i.proposed, read i.staged, []⟩
def subset (xs ys : List Key) := xs.all fun k => decide (k ∈ ys)
def sameRaw (i : Input) := subset i.accepted i.previous && subset i.previous i.accepted
def retains (i : Input) := (Domain i.locked).all fun k => decide (read i.locked k = read i.staged k)
def stableRaw (i : Input) := i.accepted.all fun k =>
  decide (canon (read i.locked) k = canon (read i.staged) k)
def oldKeys (i : Input) := keys (read i.locked) i.previous
def newKeys (i : Input) := keys (read i.staged) i.proposed
def supported (i : Input) := (Domain i.staged).all fun k =>
  match read i.locked k, read i.staged k with
  | none, some v => decide ((k ∈ i.accepted ∨ k ∈ i.proposed) ∧ k ∉ i.retired ∧
                             v ∈ oldKeys i ∧ v ∈ newKeys i)
  | _, _ => true
def safe (i : Input) := (newKeys i).all fun k => decide (k ∉ i.retired)
def check (i : Input) := sameRaw i && retains i && stableRaw i && supported i &&
  safe i && decide ((newKeys i).length < (oldKeys i).length)
def commit (i : Input) : State :=
  {after i with history := i.retired ++ (oldKeys i).filter (fun k => decide (k ∉ newKeys i))}
def run (i : Input) := if check i then commit i else before i
structure Targets : Prop where
  support : ∀ m k, (read m k = none ↔ k ∉ Domain m)
  permutation : ∀ (m n : Map), (Domain m).Nodup → m.Perm n → read m = read n
  rawExact : ∀ i, (sameRaw i = true ↔ Same i.previous i.accepted)
  retainsExact : ∀ i, (retains i = true ↔ Extends (read i.locked) (read i.staged))
  stableExact : ∀ i, (stableRaw i = true ↔ Stable (read i.locked) (read i.staged) i.accepted)
  freshExact : ∀ i, sameRaw i = true →
    (supported i = true ↔ Fresh (read i.locked) (read i.staged) i.accepted i.proposed i.retired)
  fastPath : ∀ i, (Domain i.locked).Nodup → (Domain i.staged).Nodup →
    retains i = true → i.locked.length = i.staged.length → supported i = true
  vetoExact : ∀ i, (safe i = true ↔ Disjoint i.retired (newKeys i))
  refine : ∀ i, (check i = true ↔ Gate (before i) i.previous (after i))
  exactUpdate : ∀ i, check i = true → Step (before i) (commit i)
  exactRun : ∀ i, (check i = true ↔ Step (before i) (run i))
  rollback : ∀ i, check i = false → run i = before i
  acceptedOrSame : ∀ i, Reach (before i) (run i)
  reorder : ∀ i (m n : Map), (Domain i.locked).Nodup → (Domain i.staged).Nodup →
    i.locked.Perm m → i.staged.Perm n → check {i with locked := m, staged := n} = check i
  rejectedLock : ∀ i k v, check i = false → read i.locked k = none → read i.staged k = some v →
    (run i).locks k = none
end Ledger

structure Targets : Prop where
  ledger : Ledger.Targets
  pipeline : Pipeline.Targets
  scope : Scope.Targets
  binding : Bind.Targets
  identity : Identity.Targets
  receipt : Receipt.Targets

end Adapter
