import Evidence.Index
set_option autoImplicit false
namespace Evidence.Auth
open Suite Suite.Bag

/- A trusted policy indexes the old query, never the proposed target.
   An address is an operand path, not just a JOIN ordinal. -/
structure Site where
  snapshot : Nat
  engine : Nat
  question : Nat
  initial : Tree
  source : Tree
  level : Level
  block : Nat
  ordinal : Nat
  addr : Addr
  other : Addr
  old : Ref
  peer : Ref
  deriving DecidableEq

def site (E : Environment) (id : Nat) (s : Session) (q : Request) (l : Link) (right : Bool) : Site :=
  ⟨E.snapshot,E.executor,id,s.initial,s.current,q.sources,l.block,l.ordinal,
    if right then l.rightAddr else l.leftAddr, if right then l.leftAddr else l.rightAddr,
    if right then l.old.rhs else l.old.lhs, if right then l.old.lhs else l.old.rhs⟩

def tag (i : Site) (y : Ref) : Permit := ⟨i.snapshot,i.block,i.ordinal,i.old,y,i.peer⟩

/- Row IDs denote occurrences, including duplicates. The provider must
   supply the whole prefix and right input from the same snapshot.
   expected is an independent relationship, not the missing column. -/
structure Domain where
  left : List Nat
  right : List Nat
  expected : Nat → Option Nat
  peer : Nat → Option Nat
  guard : Pred Nat Nat
  column : Ref → Option (Nat → Option Nat)
  allowed : List Ref

abbrev Book := Site → Option Domain

def test (d : Domain) (i : Site) (y : Ref) (k : Nat → Option Nat) : Test Nat Nat :=
  ⟨tag i y,Index.guarded (Index.eqOn d.expected d.peer) d.guard,
    Index.guarded (Index.eqOn k d.peer) d.guard,d.left,d.right⟩

def issue (b : Book) (i : Site) (y : Ref) : Option (Test Nat Nat) := do
  let d ← b i
  guard (i.addr != i.other && d.allowed.eraseDups == [y])
  let k ← d.column y
  guard (Index.fast d.left (Index.supported d.right d.peer) d.expected k)
  let e := test d i y k
  guard (evidenceOK e)
  return e

def Justified (b : Book) (i : Site) (y : Ref) (e : Test Nat Nat) :=
  ∃ d, b i = some d ∧ i.addr ≠ i.other ∧ y ∈ d.allowed ∧
  (∀ z ∈ d.allowed, z = y) ∧ ∃ k, d.column y = some k ∧ e = test d i y k ∧
    (∀ l ∈ d.left, ∀ r ∈ d.right, sqlEq (d.expected l) (d.peer r) = .yes ↔
      sqlEq (k l) (d.peer r) = .yes) ∧
    ∃ l ∈ d.left, ∃ r ∈ d.right, sqlEq (d.expected l) (d.peer r) = .yes ∧ d.guard l r = .yes

structure Goals : Prop where
  exact : ∀ b i y e, issue b i y = some e ↔ Justified b i y e
  unique : ∀ b i x y e f, issue b i x = some e → issue b i y = some f → x = y ∧ e = f
  label : ∀ b i y e, issue b i y = some e → e.label = tag i y
  certifiedTest : ∀ b i y e, issue b i y = some e → evidenceOK e = true
  bags : ∀ b i y e, issue b i y = some e → ∀ outer,
    run outer e.expected e.left e.right = run outer e.actual e.left e.right
  veto : ∀ (b : Book) i y d, b i = some d → ∀ z ∈ d.allowed, z ≠ y → issue b i y = none
  collision : ∀ (i j : Site) y, i.addr ≠ j.addr → tag i y = tag j y →
    ∀ b, (∀ t, t ≠ i → b t = none) → issue b j y = none
  isolate : ∀ (i j : Site), i.snapshot ≠ j.snapshot ∨ i.engine ≠ j.engine ∨
    i.question ≠ j.question ∨ i.initial ≠ j.initial ∨ i.source ≠ j.source ∨
    i.level ≠ j.level ∨ i.block ≠ j.block ∨ i.ordinal ≠ j.ordinal ∨
    i.addr ≠ j.addr ∨ i.other ≠ j.other ∨ i.old ≠ j.old ∨ i.peer ≠ j.peer →
    ∀ b : Book, (∀ t, t ≠ i → b t = none) → ∀ y, issue b j y = none
  missingColumn : ∀ (b : Book) i d y, b i = some d → d.column y = none → issue b i y = none
  independent : ∀ (b c : Book) i, b i = c i → ∀ y, issue b i y = issue c i y
  nonvacuous : ∃ (b : Book), ∃ i y e, issue b i y = some e ∧ i.old.role ≠ y.role ∧
    e.left.length ≥ 2 ∧ e.right.length ≥ 2 ∧ ∃ j, tag i y = tag j y ∧ issue b j y = none
end Evidence.Auth
