import Evidence.Decision
set_option autoImplicit false
namespace Evidence.Ceiling
open Suite

/- Counterfactual only. Never pass these synthetic labels to the monitor.
   Find a smallest support book for the *whole* submitted packet, if any. -/
def demand (db : Nat) (l : Link) : Option Permit :=
  if (edgeVeto l).isNone then none else
  match Auth.orient l with
  | none => none
  | some false => some ⟨db,l.block,l.ordinal,l.old.lhs,l.next.lhs,l.old.rhs⟩
  | some true => some ⟨db,l.block,l.ordinal,l.old.rhs,l.next.rhs,l.old.lhs⟩

def needs (db : Nat) (qs : List Request) :=
  ((qs.flatMap Request.links).filterMap (demand db)).eraseDups
def possible (db : Nat) (qs : List Request) :=
  qs.all (extended db (needs db qs))

structure Goals : Prop where
  required : ∀ db ps q l p, extended db ps q → l ∈ q.links → demand db l = some p → p ∈ ps
  minimal : ∀ db ps qs, (∀ q ∈ qs, extended db ps q = true) → needs db qs ⊆ ps
  reduce : ∀ db ps qs, (∀ q ∈ qs, extended db ps q = true) →
    ∀ rs, needs db qs ⊆ rs → rs ⊆ ps → ∀ q ∈ qs, extended db rs q = true
  exact : ∀ db qs, possible db qs = true ↔ ∃ ps, ∀ q ∈ qs, extended db ps q = true
  uniqueMinimum : ∀ db qs ps, (∀ q ∈ qs, extended db ps q = true) →
    (∀ rs, (∀ q ∈ qs, extended db rs q = true) → ps ⊆ rs) →
    ∀ p, p ∈ ps ↔ p ∈ needs db qs
  downward : ∀ db qs rs, possible db qs → rs ⊆ qs → possible db rs = true
  noRepair : ∀ b (E : Environment) id (s : Session) t (ev : Suite.Evidence), E.compile s.current t = some ev → possible E.snapshot ev.blocks = false →
    ∀ c ch r, Auth.gate b E id s t c ch r = none
  ordinary : ∀ db qs, (possible db qs = true ∧ needs db qs = []) ↔ ∀ q ∈ qs, Ordinary q
  incompatible : ∃ a b, possible 0 [a] = true ∧ possible 0 [b] = true ∧
    possible 0 [a,b] = false
  insufficient : ∃ q, possible 0 [q] = true ∧ extended 0 [] q = false
end Evidence.Ceiling

structure Evidence.Targets : Prop where
  index : Evidence.Index.Goals
  authority : Evidence.Auth.Goals
  gate : Evidence.Auth.GateGoals
  binding : Evidence.Binding.Goals
  decision : Evidence.Decision.Goals
  ceiling : Evidence.Ceiling.Goals
