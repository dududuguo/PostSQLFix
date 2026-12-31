import Suite.Scope
set_option autoImplicit false
namespace Suite

/- Finite dataflow for CTEs, aliases, UNION branches and recursion.
   An edge connects one input slot to one output slot that reads it.
   A cycle does not, by itself, create any reachable base attribute. -/
structure Port where
  scope : Nat
  slot : Nat
  deriving DecidableEq, Repr
structure Graph where
  nodes : Finset Port
  arcs : List (Port × Port)
def edge (g : Graph) (a b : Port) : Prop :=
  a ∈ g.nodes ∧ b ∈ g.nodes ∧ (a,b) ∈ g.arcs
def grow (g : Graph) (s : Finset Port) : Finset Port :=
  s ∪ g.nodes.filter fun p => ∃ q ∈ s, (q,p) ∈ g.arcs
def rounds (g : Graph) (seeds : Finset Port) : Nat → Finset Port
  | 0 => seeds ∩ g.nodes
  | n+1 => grow g (rounds g seeds n)
def closure (g : Graph) (seeds : Finset Port) := rounds g seeds g.nodes.card

inductive Flow (g : Graph) (seeds : Finset Port) : Port → Prop
  | start {a} : a ∈ seeds → a ∈ g.nodes → Flow g seeds a
  | via {a b} : Flow g seeds a → edge g a b → Flow g seeds b

def Closed (g : Graph) (s : Finset Port) : Prop :=
  ∀ a b, a ∈ s → edge g a b → b ∈ s

/-- Column labels are positional. No duplicate elimination to make an
    ambiguous interface appear valid. A header overrides the first arm. -/
structure Exports where
  header : Option (List String)
  first : List String
  otherArities : List Nat
  deriving DecidableEq, Repr
def exported (e : Exports) := e.header.getD e.first
def validExports (e : Exports) :=
  let ns := exported e
  !ns.isEmpty && !ns.contains "" && decide ns.Nodup &&
  ns.length == e.first.length && e.otherArities.all (· == ns.length)
def soundExports (e : Exports) :=
  let ns := exported e
  ns ≠ [] ∧ "" ∉ ns ∧ ns.Nodup ∧ ns.length = e.first.length ∧
    ∀ n ∈ e.otherArities, n = ns.length
def bindPort (scope : Nat) (e : Exports) (name : String) : Option Port :=
  if validExports e && (exported e).contains name then
    some ⟨scope,(exported e).idxOf name⟩
  else none

structure LineageTargets : Prop where
  growMono : ∀ g a b, a ⊆ b → grow g a ⊆ grow g b
  extensive : ∀ g s, s ⊆ grow g s
  finite : ∀ g s n, rounds g s n ⊆ g.nodes
  nested : ∀ g s i j, i ≤ j → rounds g s i ⊆ rounds g s j
  witnessed : ∀ g s n a, a ∈ rounds g s n → Flow g s a
  stabilizes : ∀ g s, grow g (closure g s) = closure g s
  bound : ∀ g s n, g.nodes.card ≤ n → rounds g s n = closure g s
  closed : ∀ g s, Closed g (closure g s)
  least : ∀ g s t, s ∩ g.nodes ⊆ t → Closed g t → closure g s ⊆ t
  exact : ∀ g s a, a ∈ closure g s ↔ Flow g s a
  idem : ∀ g s, closure g (closure g s) = closure g s
  monotone : ∀ g a b, a ⊆ b → closure g a ⊆ closure g b
  distributed : ∀ g a b, closure g (a ∪ b) = closure g a ∪ closure g b
  noSeed : ∀ g, closure g ∅ = ∅
  noContamination : ∀ g s t, Closed g t → Disjoint s t →
    (∀ a b, edge g a b → b ∈ t → a ∈ t) → Disjoint (closure g s) t
  order : ∀ g arcs s, g.arcs.Perm arcs → closure {g with arcs := arcs} s = closure g s
  interfaceIff : ∀ e, validExports e = true ↔ soundExports e
  resolves : ∀ i e n p, bindPort i e n = some p ↔
    soundExports e ∧ p.scope = i ∧ (exported e)[p.slot]? = some n
  noMerge : ∀ i e a b p, bindPort i e a = some p → bindPort i e b = some p → a = b
  headerWins : ∀ e ns, e.header = some ns → exported e = ns
  invalidArm : ∀ i e n k, k ∈ e.otherArities → k ≠ e.first.length → bindPort i e n = none
  rename : ∀ i a b (k : Nat) x y, validExports a → validExports b →
    (exported a)[k]? = some x → (exported b)[k]? = some y → bindPort i a x = bindPort i b y
end Suite
