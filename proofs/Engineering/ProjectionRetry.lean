import Std
set_option autoImplicit false
namespace ProjectionRetry

/- A single direct projection of a qualified missing column. The original
   slot and the selected physical column are identified by an independent
   resolver. All other expressions must pass the ordinary binding frame.
   A normalized Name represents one MySQL identifier in a fixed catalog.
   Body is opaque. Only compare the body of a selected edit, never invent it. -/
abbrev Name := Nat
inductive Item where
  | field (name : Name)
  | labelled (name label : Name)
  deriving DecidableEq, Repr

def visible : Item → Name
  | .field n => n
  | .labelled _ a => a

def plain : Item → Name
  | .field n | .labelled n _ => n

structure Choice where
  old : Name
  selected : Name
  left : List Item
  right : List Item
  deriving Repr, DecidableEq

def place (x : Choice) (item : Item) := x.left ++ item :: x.right

def original (x : Choice) := place x (.field x.old)
def draft (x : Choice) := place x (.field x.selected)
def restore (x : Choice) := place x (.labelled x.selected x.old)

/-- Independent positional contract. Any label is allowed at the edited
    slot provided the selected field stays and all visible names agree. -/
def Allowed (x : Choice) (ys : List Item) :=
  (∃ a, ys = x.left ++ Item.labelled x.selected a :: x.right) ∧
  ys.map visible = (original x).map visible

theorem exact (x : Choice) (ys : List Item) :
    ys = restore x ↔ Allowed x ys := by
  constructor
  · rintro rfl
    exact ⟨⟨x.old,rfl⟩,by simp [restore,place,original,visible]⟩
  · rintro ⟨⟨a,rfl⟩,h⟩
    simp [original,place,visible] at h
    subst a
    rfl

theorem selectedBody (x : Choice) :
    (restore x).map plain = (draft x).map plain := by
  simp [restore,draft,place,plain]

theorem reader (x : Choice) (n : Name) :
    ((restore x).map visible).idxOf n = ((original x).map visible).idxOf n := by
  rw [((exact x _).mp rfl).2]

/-- Keep a pre-existing recovery route. All remaining diagnostics must
    name direct, consumed slots of the same producer. Slot extraction
    from syntax and the old planner are external observations. -/
def schedule (reserved : Bool) (block : Nat) (used : List Name)
    (issues : List (Nat × Name)) : Bool :=
  !reserved && !issues.isEmpty && issues.all (fun x => x.1 == block && used.contains x.2)

theorem priority (block : Nat) (used : List Name) (issues : List (Nat × Name)) :
    schedule true block used issues = false := by simp [schedule]

theorem mixedSource (block : Nat) (used : List Name) (issues : List (Nat × Name))
    (other field : Nat) (h : (other,field) ∈ issues) (bad : other ≠ block ∨ field ∉ used) :
    schedule false block used issues = false := by
  apply Bool.eq_false_iff.mpr
  intro seen
  simp only [schedule, Bool.and_eq_true, List.all_eq_true] at seen
  have g := seen.2 (other,field) h
  simp only [beq_iff_eq, List.contains_iff_mem] at g
  exact bad.elim (fun e => e g.1) (fun e => e g.2)

inductive Series : List Item → List Item → Prop
  | initial (a) : Series a a
  | retry {a b} (x : Choice) (prev : Series a (original x)) (checked : Allowed x b) : Series a b

theorem anyLength {a b : List Item} (h : Series a b) :
    a.map visible = b.map visible := by
  induction h with
  | initial => rfl
  | retry x _ checked ih => exact ih.trans checked.2.symm

theorem plainLoses (x : Choice) (h : ((original x).map visible).Nodup)
    (hchange : x.selected ≠ x.old) :
    x.old ∈ (original x).map visible ∧ x.old ∉ (draft x).map visible := by
  simp [original,place,visible,List.nodup_append] at h
  simp [original,draft,place,visible,Ne.symm hchange]
  exact ⟨fun y hy => (h.2.2 y hy).1, h.2.1.1⟩

/-- An observed refusal is not a source of new rights. The four comparisons
    with before, menu, plain and label are separate from the consumer. -/
structure Input where
  menu : Option Name
  current : Name
  chosen : Name
  declined : Name
  label : Name
  owner : Name
  targetOwner : Name
  uses : List Name
  output : List Name
  budget : Nat
  deriving DecidableEq, Repr

def offer (i : Input) : Bool :=
  i.budget > 0 && i.menu == some i.chosen && i.declined == i.chosen &&
  i.owner == i.targetOwner && i.label == i.current && i.chosen != i.current &&
  i.uses.contains i.current && i.output.contains i.current &&
  decide i.output.Nodup

def Eligible (i : Input) :=
  (∃ x, i.menu = some x ∧ x = i.declined ∧ x = i.chosen) ∧
  i.owner = i.targetOwner ∧ i.label = i.current ∧ i.current ≠ i.chosen ∧
  i.current ∈ i.uses ∧ i.current ∈ i.output ∧ i.output.Nodup ∧
  ∃ n, i.budget = n + 1

theorem eligible (i : Input) : offer i = true ↔ Eligible i := by
  simp only [offer,Eligible,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,
    bne_iff_ne,List.contains_iff_mem,and_assoc]
  constructor
  · rintro ⟨budget,m,d,o,l,n,u,v,nd⟩
    exact ⟨⟨i.chosen,m,d.symm,rfl⟩,o,l,Ne.symm n,u,v,nd,⟨i.budget-1,by omega⟩⟩
  · rintro ⟨⟨x,m,d,k⟩,o,l,n,u,v,nd,⟨a,ha⟩⟩
    exact ⟨by omega,k ▸ m,d.symm.trans k,o,l,Ne.symm n,u,v,nd⟩

#print axioms exact
#print axioms selectedBody
#print axioms reader
#print axioms plainLoses
#print axioms eligible
#print axioms priority
#print axioms mixedSource
#print axioms anyLength

-- Inputs for differential tests. Every bit is an independent observation.
def sample (bits : Nat) : Input where
  menu := if bits.testBit 0 then none else some 1
  current := 0
  chosen := 1
  declined := if bits.testBit 1 then 2 else 1
  label := if bits.testBit 2 then 2 else 0
  owner := 0
  targetOwner := if bits.testBit 3 then 1 else 0
  uses := if bits.testBit 4 then [2] else [0]
  output := if bits.testBit 5 then [0,0] else [0,1]
  budget := if bits.testBit 6 then 0 else 1

#guard offer (sample 0)
#guard !(offer (sample 1))
#guard !(offer (sample 64))
#guard (restore ⟨0,1,[],[.field 1]⟩).map visible == [0,1]
#guard (draft ⟨0,1,[],[.field 1]⟩).map visible == [1,1]
end ProjectionRetry

def main : IO Unit := do
  for bits in [:128] do
    IO.println s!"retry {bits} {ProjectionRetry.offer (ProjectionRetry.sample bits)}"
