import Suite.Scope
set_option autoImplicit false
namespace Suite
open Lean

/- A slot is a structural address including scope and field indices. An atom
   includes its type. None is absence, not a SQL NULL literal. Array length
   and shape have their own slots; inserting an AST subtree must list all
   changed slots, including its ancestors' arities. -/
abbrev Addr := List String
structure Atom where
  tag : String
  fields : List String
  deriving DecidableEq, Repr, FromJson, ToJson
abbrev Cell := Option Atom
abbrev Image := Addr → Cell
structure Write where
  pos : Addr
  old : Cell
  next : Cell
  deriving DecidableEq, Repr, FromJson, ToJson
abbrev Script := List Write

def put (s : Image) (w : Write) : Image := fun p => if p = w.pos then w.next else s p
def applyAll (s : Image) (xs : Script) : Image := xs.foldl put s
def slots (xs : Script) := xs.map Write.pos
def valid (s : Image) (xs : Script) :=
  decide (slots xs).Nodup && xs.all fun w => s w.pos == w.old && w.old != w.next
def patch (s : Image) (xs : Script) : Option Image :=
  if valid s xs then some (applyAll s xs) else none
def Represents (s t : Image) (xs : Script) : Prop :=
  (slots xs).Nodup ∧
  (∀ w ∈ xs, s w.pos = w.old ∧ t w.pos = w.next ∧ w.old ≠ w.next) ∧
  ∀ p, p ∉ slots xs → s p = t p

def delta (s t : Image) (ps : List Addr) : Script :=
  (ps.eraseDups.filter fun p => s p != t p).map fun p => ⟨p,s p,t p⟩
def squash (s : Image) (xs ys : Script) : Script :=
  delta s (applyAll (applyAll s xs) ys) (slots xs ++ slots ys)

/-- An atomic operator can require several writes and unchanged reads.
    It is never legal to take only its convenient half. -/
inductive Family where
  | binding | redirect | lookup | fkPath | group | window | lift | header
  | setPad | recursion | dialect | alignment | syntax | other (id : Nat)
  deriving DecidableEq, Repr
structure Op where
  family : Family
  reads : List (Addr × Cell)
  writes : Script
  deriving DecidableEq, Repr
abbrev Bundle := List Op
def writesOf (bs : Bundle) := bs.flatMap Op.writes
def readsOf (bs : Bundle) := bs.flatMap Op.reads
def supported (s : Image) (b : Op) : Bool :=
  !b.writes.isEmpty && b.reads.all (fun p => s p.1 == p.2) && valid s b.writes
def apart (a b : Op) : Bool :=
  (slots a.writes).all fun p => !(slots b.writes).contains p && !(b.reads.map Prod.fst).contains p
def independent (a b : Op) := apart a b && apart b a
def compatible : Bundle → Bool
  | [] => true
  | b::bs => bs.all (independent b) && compatible bs
def assemble (s : Image) (book bs : Bundle) : Option Image :=
  if !bs.isEmpty && bs.all (fun b => book.contains b && supported s b) && compatible bs
  then patch s (writesOf bs) else none

def DisjointAccess (a b : Op) : Prop :=
  ∀ p ∈ slots a.writes, p ∉ slots b.writes ∧ ∀ c, (p,c) ∉ b.reads
def Authorized (s t : Image) (book bs : Bundle) : Prop :=
  bs ≠ [] ∧ (∀ b ∈ bs, b ∈ book ∧ b.writes ≠ [] ∧ ∀ p c, (p,c) ∈ b.reads → s p = c) ∧
  bs.Pairwise (fun a b => DisjointAccess a b ∧ DisjointAccess b a) ∧
  Represents s t (writesOf bs)

def serial : Image → Bundle → Option Image
  | s, [] => some s
  | s, b::bs => if supported s b then serial (applyAll s b.writes) bs else none

/-- Exhaustive spec oracle for small menus. Never used as an unbounded
    production algorithm. Inputs are whole operations, not individual writes. -/
def choices : Bundle → List Bundle
  | [] => [[]]
  | x::xs => let rest := choices xs; rest ++ rest.map (x :: ·)
def fits (draft : Image) (bs : Bundle) :=
  (writesOf bs).all fun w => draft w.pos == w.next
def feasible (s draft : Image) (book : Bundle) :=
  (choices book).filter fun bs => (assemble s book bs).isSome && fits draft bs
def top (s draft : Image) (book : Bundle) :=
  let fs := feasible s draft book
  fs.filter fun bs => fs.all fun cs => decide ((slots (writesOf cs)).length ≤ (slots (writesOf bs)).length)

/- The analyzer supplies a finite authorization book. The draft supplies
   desired values, never new grants. More than one maximum means abstain. -/
def extract (s draft : Image) (book : Bundle) : Option Bundle :=
  match top s draft book with
  | [bs] => some bs
  | _ => none

structure PatchTargets : Prop where
  last : ∀ s w, put s w w.pos = w.next
  other : ∀ s w p, p ≠ w.pos → put s w p = s p
  commute : ∀ s a b, a.pos ≠ b.pos → put (put s a) b = put (put s b) a
  exact : ∀ s t xs, patch s xs = some t ↔ Represents s t xs
  changed : ∀ s t xs, patch s xs = some t → ∀ p, s p ≠ t p ↔ p ∈ slots xs
  noDrift : ∀ s t xs, patch s xs = some t → ∀ w ∈ xs, s w.pos = w.old ∧ t w.pos = w.next
  permutation : ∀ s (xs ys : Script), xs.Perm ys → patch s xs = patch s ys
  replay : ∀ s t xs, patch s xs = some t → xs ≠ [] → patch t xs = none
  unique : ∀ s t xs ys, Represents s t xs → Represents s t ys → xs.Perm ys
  deltaExact : ∀ s t ps, patch s (delta s t ps) = some t ↔ ∀ p, s p ≠ t p → p ∈ ps
  deltaDomain : ∀ s t ps p, p ∈ slots (delta s t ps) ↔ p ∈ ps ∧ s p ≠ t p
  compose : ∀ a b c xs ys, patch a xs = some b → patch b ys = some c →
    patch a (squash a xs ys) = some c
  cancel : ∀ a b xs ys, patch a xs = some b → patch b ys = some a → squash a xs ys = []
  associate : ∀ a b c d xs ys zs, patch a xs = some b → patch b ys = some c →
    patch c zs = some d → (squash a (squash a xs ys) zs).Perm (squash a xs (squash b ys zs))
  segment : ∀ a b c xs ys, patch a xs = some b → patch b ys = some c →
    ∀ p, p ∈ slots (squash a xs ys) ↔ (p ∈ slots xs ∨ p ∈ slots ys) ∧ a p ≠ c p

structure BundleTargets : Prop where
  conflict : ∀ x y, apart x y = true ↔ DisjointAccess x y
  compatibleIff : ∀ bs, compatible bs = true ↔
    bs.Pairwise (fun a b => DisjointAccess a b ∧ DisjointAccess b a)
  exact : ∀ s t book bs, assemble s book bs = some t ↔ Authorized s t book bs
  permutation : ∀ s book (bs cs : Bundle), bs.Perm cs → assemble s book bs = assemble s book cs
  orderFree : ∀ s t book bs cs, assemble s book bs = some t → bs.Perm cs → serial s cs = some t
  monotoneAuthority : ∀ s t book more bs, assemble s book bs = some t →
    assemble s (book ++ more) bs = some t
  subplan : ∀ s t book bs cs, assemble s book bs = some t →
    cs.Sublist bs → cs ≠ [] → ∃ u, assemble s book cs = some u
  unchanged : ∀ s t book bs p, assemble s book bs = some t →
    (∀ b ∈ bs, p ∉ slots b.writes) → t p = s p
  provenance : ∀ s t book bs p, assemble s book bs = some t → s p ≠ t p →
    ∃ b ∈ book, b ∈ bs ∧ ∃ w ∈ b.writes, w.pos = p ∧ w.old = s p ∧ w.next = t p
  footprint : ∀ s t book bs, assemble s book bs = some t →
    ∀ p, s p ≠ t p ↔ ∃ b ∈ bs, p ∈ slots b.writes
  nontrivial : ∀ s t book bs, assemble s book bs = some t → s ≠ t
  enumerate : ∀ bs book, bs ∈ choices book ↔ bs.Sublist book
  cardinality : ∀ book, (choices book).length = 2 ^ book.length
  exactSearch : ∀ s d book bs, bs ∈ feasible s d book ↔
    bs.Sublist book ∧ (∃ t, Authorized s t book bs) ∧
    ∀ w ∈ writesOf bs, d w.pos = w.next
  maximum : ∀ s d book bs, bs ∈ top s d book ↔ bs ∈ feasible s d book ∧
    ∀ cs ∈ feasible s d book, (writesOf cs).length ≤ (writesOf bs).length
  sound : ∀ s d book bs, extract s d book = some bs → ∃ t, Authorized s t book bs
  faithful : ∀ s d book bs t, extract s d book = some bs → assemble s book bs = some t →
    ∀ p, s p ≠ t p → t p = d p
  tied : ∀ s d book x y, x ∈ top s d book → y ∈ top s d book → x ≠ y →
    extract s d book = none
  irrelevantDraft : ∀ s d e book, (∀ b ∈ book, ∀ p ∈ slots b.writes, d p = e p) →
    extract s d book = extract s e book
  noAuthorityLeak : ∀ s d book bs, extract s d book = some bs →
    ∀ b ∈ bs, b ∈ book ∧ b.writes ≠ []

end Suite
