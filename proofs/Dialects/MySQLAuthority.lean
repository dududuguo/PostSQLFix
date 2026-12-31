import Std

/-!
Only the decision between a diagnostic and a single authorized proposal.
The adapter must supply the raw occurrence and a fresh receipt for this SQL.
Rendering a target, SQL semantics and engine behavior are external premises.
Publication still requires the existing monitor and a terminal execution receipt.
-/
namespace MySQLAuthority

inductive Origin where
  | absent | curated | learned
  deriving BEq, DecidableEq, Repr

/-- Which source defines a key, for one reviewed file at a time. -/
def resolve (base approved present : Bool) : Origin :=
  if base then .curated else if approved && present then .learned else .absent

theorem baseProtected (a p : Bool) : resolve true a p = .curated := by rfl

theorem quarantined (b p : Bool) :
    resolve b false p = resolve b false false := by cases b <;> rfl

theorem learnedIff (b a p : Bool) :
    resolve b a p = .learned ↔ b = false ∧ a = true ∧ p = true := by
  cases b <;> cases a <;> cases p <;> decide

inductive Decision where
  | ignore | diagnose | propose
  deriving DecidableEq, Repr

/-- A static registration alone cannot justify an executable edit. -/
def route (registered bare isolated confirmed unique supported : Bool) : Decision :=
  if !registered || !bare then .ignore
  else if isolated && confirmed && unique && supported then .propose
  else .diagnose

theorem offerIff (r b i c u s : Bool) :
    route r b i c u s = .propose ↔
      r = true ∧ b = true ∧ i = true ∧ c = true ∧ u = true ∧ s = true := by
  cases r <;> cases b <;> cases i <;> cases c <;> cases u <;> cases s <;> decide

theorem warningOnly (i u s : Bool) :
    route true true i false u s = .diagnose := by simp [route]

theorem noAuthority (r b i c u s : Bool)
    (h : i = false ∨ c = false ∨ u = false ∨ s = false) :
    route r b i c u s ≠ .propose := by
  intro hp
  obtain ⟨_,_,hi,hc,hu,hs⟩ := (offerIff ..).mp hp
  simp [hi,hc,hu,hs] at h

/-- A single source span and its proposed replacement, in code points. -/
structure Site where
  left : List Char
  call : List Char
  right : List Char
  replacement : List Char

def exact (p : Site) (old new : List Char) : Bool :=
  old == p.left ++ p.call ++ p.right &&
  new == p.left ++ p.replacement ++ p.right

theorem protectsContext (p : Site) (old new : List Char) :
    exact p old new = true ↔
      old = p.left ++ p.call ++ p.right ∧ new = p.left ++ p.replacement ++ p.right := by
  simp [exact]

theorem uniqueCandidate (p : Site) (q a b : List Char)
    (ha : exact p q a) (hb : exact p q b) : a = b := by
  exact ((protectsContext ..).mp ha).2.trans ((protectsContext ..).mp hb).2.symm

/-- A second, independent failure must not be smuggled into the same plan. -/
theorem unrelatedChange (p : Site) (old new : List Char)
    (h : new ≠ p.left ++ p.replacement ++ p.right) : exact p old new = false := by
  simp only [exact, Bool.and_eq_false_iff, beq_eq_false_iff_ne]
  exact Or.inr h

def decisions : List String := (List.range 64).map fun n =>
  let r := n.testBit 5
  let b := n.testBit 4
  let i := n.testBit 3
  let c := n.testBit 2
  let u := n.testBit 1
  let s := n.testBit 0
  let tag := match route r b i c u s with
    | .ignore => "ignore"
    | .diagnose => "diagnose"
    | .propose => "propose"
  String.intercalate "\t" (([r,b,i,c,u,s].map fun x => if x then "1" else "0") ++ [tag])

end MySQLAuthority
