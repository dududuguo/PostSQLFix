import Suite.Scope
set_option autoImplicit false
namespace Suite
open Lean

/- Input units are the two traversals in repair/binding_contract.py.
   Keep the two orders separate. Edges are in JOIN order, edits in AST order.
   Names are folded for comparison by the adapter. A role string "" means bare. -/
structure Edge where
  lhs : Ref
  rhs : Ref
  deriving DecidableEq, Repr, FromJson, ToJson
structure Link where
  block : Nat
  ordinal : Nat
  leftAddr : List String
  rightAddr : List String
  visible : List String
  introduced : String
  old : Edge
  next : Edge
  deriving DecidableEq, Repr, FromJson, ToJson
structure Change where
  old : Ref
  next : Ref
  deriving DecidableEq, Repr, FromJson, ToJson
structure Request where
  sources : Level
  links : List Link
  edits : List Change
  deriving DecidableEq, Repr, FromJson, ToJson

inductive Veto where
  | unqualified | collapse | invisible | disconnect | redirect | bound | unresolved
  deriving DecidableEq, Repr
def pinned (l : Link) (x y : Ref) := !l.visible.contains x.role || x.role == y.role

def firstVeto {α : Type} (f : α → Option Veto) : List α → Option Veto
  | [] => none
  | x::xs => (f x).or (firstVeto f xs)

def topology (l : Link) : Option Veto :=
  if l.old == l.next then none
  else if l.next.lhs.role == "" || l.next.rhs.role == "" then some .unqualified
  else if l.next.lhs.role == l.next.rhs.role then some .collapse
  else if !l.visible.contains l.next.lhs.role || !l.visible.contains l.next.rhs.role then some .invisible
  else if l.introduced != l.next.lhs.role && l.introduced != l.next.rhs.role then some .disconnect
  else none

def edgeVeto (l : Link) : Option Veto :=
  (topology l).or <|
    if pinned l l.old.lhs l.next.lhs && pinned l l.old.rhs l.next.rhs then none else some .redirect

def localBound (ss : Level) (r : Ref) :=
  r.role != "" && ss.any (fun s => s.role == r.role && s.cols.contains r.col)
def editVeto (ss : Level) (e : Change) : Option Veto :=
  if e.old == e.next then none
  else if localBound ss e.old then some .bound
  else if !localBound ss e.next then some .unresolved
  else none

def boundary (q : Request) :=
  (firstVeto edgeVeto q.links).or (firstVeto (editVeto q.sources) q.edits)

def ValidRole (ss : Level) (r : Ref) :=
  r.role ≠ "" ∧ ∃ s ∈ ss, s.role = r.role ∧ r.col ∈ s.cols
def EditOK (ss : Level) (e : Change) :=
  e.old = e.next ∨ (¬ ValidRole ss e.old ∧ ValidRole ss e.next)
def Connect (l : Link) :=
  l.next.lhs.role ≠ "" ∧ l.next.rhs.role ≠ "" ∧
  l.next.lhs.role ≠ l.next.rhs.role ∧ l.next.lhs.role ∈ l.visible ∧
  l.next.rhs.role ∈ l.visible ∧ (l.introduced = l.next.lhs.role ∨ l.introduced = l.next.rhs.role)
def Fixed (l : Link) :=
  (l.old.lhs.role ∈ l.visible → l.old.lhs.role = l.next.lhs.role) ∧
  (l.old.rhs.role ∈ l.visible → l.old.rhs.role = l.next.rhs.role)
def LinkOK (l : Link) := l.old = l.next ∨ (Connect l ∧ Fixed l)
def Ordinary (q : Request) :=
  (∀ l ∈ q.links, LinkOK l) ∧ (∀ e ∈ q.edits, EditOK q.sources e)

/- Separate proposed relation-repair operator. Each permit pins the exact
   source slot, aliases, columns, and snapshot. Its truth is an independent
   schema/domain obligation. An observed nonempty join is never a permit. -/
structure Permit where
  snapshot : Nat
  block : Nat
  ordinal : Nat
  fromRef : Ref
  toRef : Ref
  peer : Ref
  deriving DecidableEq, Repr

def menu (db : Nat) (ps : List Permit) (l : Link) (x peer : Ref) :=
  ((ps.filter fun p => p.snapshot == db && p.block == l.block && p.ordinal == l.ordinal &&
    p.fromRef == x && p.peer == peer).map Permit.toRef).eraseDups
def sideOK (db : Nat) (ps : List Permit) (ss : Level) (l : Link) (a b c d : Ref) :=
  b == d && a.role != c.role && l.visible.contains a.role &&
  !localBound ss a && localBound ss c && localBound ss b &&
  menu db ps l a b == [c]
def redirect (db : Nat) (ps : List Permit) (ss : Level) (l : Link) :=
  edgeVeto l == some .redirect &&
    (sideOK db ps ss l l.old.lhs l.old.rhs l.next.lhs l.next.rhs ||
     sideOK db ps ss l l.old.rhs l.old.lhs l.next.rhs l.next.lhs)
def extended (db : Nat) (ps : List Permit) (q : Request) :=
  q.links.all (fun l => (edgeVeto l).isNone || redirect db ps q.sources l) &&
  (firstVeto (editVeto q.sources) q.edits).isNone

def Supported (db : Nat) (ps : List Permit) (l : Link) (x b y : Ref) :=
  (Permit.mk db l.block l.ordinal x y b) ∈ ps
def OneSide (db : Nat) (ps : List Permit) (ss : Level) (l : Link) (a b c d : Ref) :=
  b = d ∧ a.role ≠ c.role ∧ a.role ∈ l.visible ∧ ¬ ValidRole ss a ∧
  ValidRole ss c ∧ ValidRole ss b ∧ Supported db ps l a b c ∧
  ∀ y, Supported db ps l a b y → y = c
def Route (db : Nat) (ps : List Permit) (ss : Level) (l : Link) :=
  Connect l ∧ (OneSide db ps ss l l.old.lhs l.old.rhs l.next.lhs l.next.rhs ∨
    OneSide db ps ss l l.old.rhs l.old.lhs l.next.rhs l.next.lhs)

structure BoundaryTargets : Prop where
  first : ∀ {α : Type} (f : α → Option Veto) xs, firstVeto f xs = none ↔ ∀ x ∈ xs, f x = none
  reason : ∀ {α : Type} (f : α → Option Veto) xs v, firstVeto f xs = some v ↔
    ∃ pre : List α, ∃ x post, xs = pre ++ x::post ∧ (∀ y ∈ pre, f y = none) ∧ f x = some v
  append : ∀ {α : Type} (f : α → Option Veto) xs ys,
    firstVeto f (xs ++ ys) = (firstVeto f xs).or (firstVeto f ys)
  valid : ∀ s r, localBound s r = true ↔ ValidRole s r
  edit : ∀ s e, editVeto s e = none ↔ EditOK s e
  shape : ∀ l, topology l = none ↔ l.old = l.next ∨ Connect l
  edge : ∀ l, edgeVeto l = none ↔ LinkOK l
  exact : ∀ q, boundary q = none ↔ Ordinary q
  priority : ∀ q v, firstVeto edgeVeto q.links = some v → boundary q = some v
  noInvalidHop : ∀ q e, boundary q = none → e ∈ q.edits → e.old ≠ e.next →
    ¬ ValidRole q.sources e.old ∧ ValidRole q.sources e.next
  links : ∀ q l, boundary q = none → l ∈ q.links → l.old ≠ l.next → Connect l ∧ Fixed l
  permitExact : ∀ db ps l x b y, y ∈ menu db ps l x b ↔ Supported db ps l x b y
  unique : ∀ db ps l x b y, menu db ps l x b = [y] ↔
    Supported db ps l x b y ∧ ∀ z, Supported db ps l x b z → z = y
  independent : ∀ db (ps qs : List Permit) l x b, ps.Perm qs →
    ∀ y, menu db ps l x b = [y] ↔ menu db qs l x b = [y]
  route : ∀ db ps ss l, redirect db ps ss l = true ↔ Route db ps ss l
  full : ∀ db ps q, extended db ps q = true ↔
    (∀ e ∈ q.edits, EditOK q.sources e) ∧
    (∀ l ∈ q.links, LinkOK l ∨ Route db ps q.sources l)
  conservative : ∀ db ps q, boundary q = none → extended db ps q = true
  empty : ∀ db q, extended db [] q = true ↔ boundary q = none
  noDisconnected : ∀ db ps q l, extended db ps q = true → l ∈ q.links →
    l.old ≠ l.next → Connect l
  separation : ∀ db ps ss l, redirect db ps ss l = true → edgeVeto l = some .redirect
  noDouble : ∀ db ps ss l, redirect db ps ss l = true →
    (l.old.lhs = l.next.lhs ∧ l.old.rhs ≠ l.next.rhs) ∨
    (l.old.rhs = l.next.rhs ∧ l.old.lhs ≠ l.next.lhs)
  snapshot : ∀ db ps ss l, redirect db ps ss l = true →
    ∃ p ∈ ps, p.snapshot = db ∧ p.block = l.block ∧ p.ordinal = l.ordinal

end Suite
