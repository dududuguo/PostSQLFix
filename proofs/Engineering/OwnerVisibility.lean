import Evidence.Work.Binding
import Proofs.ScopeCTE.Exports
set_option autoImplicit false
namespace OwnerVisibility
open Evidence.Binding

/-- Screen each physical owner against every actual site, including early ON. -/
def eligible (atSelect : Use) (onSites : List Use) :=
  (choicesAt atSelect).filter fun o => onSites.all fun u => fits u o

theorem exact (s : Use) (xs : List Use) (o : Owner) :
    o ∈ eligible s xs ↔ Eligible (s :: xs) o :=
  Proof.intersection (s :: xs) o

theorem restrictSites (s u : Use) (xs : List Use) :
    eligible s (u::xs) = (eligible s xs).filter (fits u) := by
  simp [eligible,List.filter_filter]

theorem rejectedAtOneSite {u : Use} {xs : List Use} {o : Owner}
    (h : u ∈ xs) (bad : fits u o = false) (s : Use) :
    o ∉ eligible s xs := by
  intro hy
  have ok := List.all_eq_true.mp (List.mem_filter.mp hy).2 u h
  simp [bad] at ok

theorem noRedirect {s : Use} {xs : List Use} (empty : eligible s xs = []) :
    propose (s::xs) = none := by
  cases hp : propose (s::xs) with
  | none => rfl
  | some o =>
    have hm := (exact s xs o).mpr ((Proof.unique _ _).mp hp).2.1
    simp [empty] at hm

theorem order (s : Use) {xs ys : List Use} (h : xs.Perm ys) :
    eligible s xs = eligible s ys := by
  unfold eligible
  have ho (o : Owner) : xs.all (fun u => fits u o) = ys.all (fun u => fits u o) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true,h.mem_iff]
  simp only [ho]

namespace Expose
open PostSQLFix.ScopeCTE.Exports PostSQLFix.Contracts.Lift

/-- The consumer wants the same field on the same role. A direct new
    private export must come from a uniquely resolved source. -/
def expose (base exposed : Schema) (k : String) : Option Schema := do
  guard (k ∉ exposed.map Prod.fst)
  let f ← unique base k
  return exposed ++ [(k,f)]

theorem effect {base prior out : Schema} {k : String} (ok : expose base prior k = some out) :
    ∃ f, unique base k = some f ∧ out = prior ++ [(k,f)] ∧
      unique out k = some f ∧ ∀ x, x ≠ k → unique out x = unique prior x := by
  unfold expose at ok
  by_cases hk : k ∈ prior.map Prod.fst
  · simp [hk,guard] at ok
  · cases hf : unique base k with
    | none => simp [hk,hf,guard] at ok
    | some f =>
      simp [hk,hf,guard] at ok
      subst out
      refine ⟨f,rfl,rfl,?_,?_⟩
      · have h : prior.filter (fun p => p.1 == k) = [] := by
          simp [List.filter_eq_nil_iff]
          simp at hk
          grind
        simp [unique,h]
      · intro x hx
        simp [unique,Ne.symm hx]

theorem preserveRead {base prior out t v : Schema} {k : String} {ls : List Layer}
    (ok : expose base prior k = some out)
    (old : run prior ls = some t) (new : run out ls = some v)
    (x : String) (unchanged : trace x ls ≠ some k) : unique t x = unique v x := by
  obtain ⟨_,_,_,_,saved⟩ := effect ok
  rw [Proofs.lineage _ _ _ old,Proofs.lineage _ _ _ new]
  cases hs : trace x ls with
  | none => rfl
  | some a =>
    have h : a ≠ k := by grind
    exact (saved a h).symm
end Expose

#print axioms exact
#print axioms restrictSites
#print axioms rejectedAtOneSite
#print axioms noRedirect
#print axioms order
#print axioms Expose.effect
#print axioms Expose.preserveRead
end OwnerVisibility
