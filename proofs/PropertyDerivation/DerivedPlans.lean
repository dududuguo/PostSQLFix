import PropertyDerivation
import PathReplay
set_option autoImplicit false
namespace PostSQLFix.Derivation
open AbstractAC PlanRealization Repairability

variable {K A I Q F R L V : Type} [DecidableEq K] [DecidableEq A]

/-- Keep whole explanations as well as the operator pool. The latter
    alone cannot distinguish two mutually exclusive ways of fixing a site. -/
def pool (sets : Finset (Row K A)) := sets.biUnion id

theorem pool_iff {s : Store K A} {can : Permit K A} {g : Goal K A} {e : Edit K A} :
    e ∈ pool (derive s can g) ↔ ∃ p ∈ derive s can g, e ∈ p := by
  simp [pool]

def explains (s : Store K A) (can : Permit K A) (g : Goal K A) :=
  fun p : Row K A => decide (p ∈ derive s can g)

section SingleGoal
variable [DecidableEq Q] (s : Store K A) (can : Permit K A)
    (goal : Goal K A) {contract : Contract Q R L V} {checks : LocalChecks Q R L}
    {gen : Generator (Edit K A) Q R} {q : Q}

/-- Local completeness of one joint intervention, relative to licensed
    changes, one shared ordering and the chosen terminal test. -/
theorem plan_exact (laws : RuleLaws contract checks)
    (cov : Covers contract gen q (pool (derive s can goal)))
    (just : Justified contract gen q (pool (derive s can goal)))
    (finish : PlanRealization.Final Q R) (p : Row K A) :
    p ∈ (joint gen checks q (pool (derive s can goal)) [explains s can goal] finish).rows ↔
      p ∈ derive s can goal ∧
      ∃ trace, Matches gen.op p trace ∧ PlanSpec.Legal contract q (PlanSpec.last q trace) trace ∧
        finish trace = true := by
  rw [joint_exact _ _ laws cov just]
  simp only [Feasible, List.mem_singleton, forall_eq, explains, decide_eq_true_eq]
  exact ⟨fun h => h.2,fun h => ⟨fun _ e => pool_iff.mpr ⟨p,h.1,e⟩,h⟩⟩

theorem minimal_plan (laws : RuleLaws contract checks)
    (cov : Covers contract gen q (pool (derive s can goal)))
    (just : Justified contract gen q (pool (derive s can goal)))
    (finish : PlanRealization.Final Q R) (p : Row K A) (sol : Minimal s can goal p)
    (run : ∃ trace, Matches gen.op p trace ∧
        PlanSpec.Legal contract q (PlanSpec.last q trace) trace ∧ finish trace = true) :
    p ∈ (joint gen checks q (pool (derive s can goal)) [explains s can goal] finish).rows :=
  (plan_exact s can goal laws cov just finish p).mpr
    ⟨(Finset.mem_filter.mp ((minimal_exact ..).mpr sol)).1,run⟩
end SingleGoal

/-- Current source facts, property descriptions and a frame policy. The
    observation of the old SQL is fixed for the entire plan. -/
structure Model (K A Q F : Type) where
  read : Q → Store K A
  property : Q → F → Goal K A
  can : Q → Permit K A

variable (m : Model K A Q F)
def candidates (q : Q) (f : F) := derive (m.read q) (m.can q) (m.property q f)

def instances (requirements : Q → List F) (q : Q) :=
  ((requirements q).map fun f => pool (candidates m q f)).foldr (· ∪ ·) ∅

theorem instance_iff (req : Q → List F) (q : Q) (e : Edit K A) :
    e ∈ instances m req q ↔ ∃ f ∈ req q, ∃ p ∈ candidates m q f, e ∈ p := by
  unfold instances
  induction req q with
  | nil => simp
  | cons f fs ih =>
    simp only [List.map_cons,List.foldr_cons,Finset.mem_union,ih,List.mem_cons,or_and_right,
      exists_or,exists_eq_left]
    simp [pool]

variable (d : Domain (Edit K A) Q F R L V)

/-- Replace the old operator pool, retaining the original rule contracts,
    transition predicates, monitor policy and receipt service. -/
def install := { d with authorized := instances m d.requirements }

def Accurate := ∀ q f, f ∈ d.requirements q →
  (d.holds q f = true ↔ Holds (m.read q) (m.property q f))

theorem authorized (faith : Accurate m d) (q : Q) {e : Edit K A}
    (h : e ∈ (install m d).authorized q) :
    m.can q e.1 e.2 = true ∧ ∃ f, Violation d q f ∧
      ∃ p, e ∈ p ∧ Solution (m.read q) (m.can q) (m.property q f) p := by
  obtain ⟨f,req,p,hp,he⟩ := (instance_iff ..).mp h
  have sol := Derivation.sound hp
  refine ⟨sol.2.1 _ he,f,⟨req,?_⟩,p,he,sol⟩
  cases hq : d.holds q f with
  | false => rfl
  | true => exact False.elim (sol.1 ((faith q f req).mp hq))

theorem includes_minimal {q : Q} {f : F} (req : f ∈ d.requirements q)
    {p : Row K A} (h : Minimal (m.read q) (m.can q) (m.property q f) p) :
    p ⊆ (install m d).authorized q := by
  intro e he
  exact (instance_iff ..).mpr ⟨f,req,p,(Finset.mem_filter.mp ((minimal_exact ..).mpr h)).1,he⟩

/-- Every selected occurrence in a successful repair has a source-side
    explanation. This does not infer that the occurrence works alone. -/
theorem path_explained [DecidableEq F] (faith : Accurate m d) {h : List Q} {q : Q}
    {xs : List (Offer (Edit K A) Q R)} {sql}
    (path : Path (install m d) h q xs sql) :
    ∀ p ∈ xs, ∀ e ∈ p.selection,
      m.can p.source e.1 e.2 = true ∧ ∃ f, Violation d p.source f ∧
        ∃ u, e ∈ u ∧ Solution (m.read p.source) (m.can p.source) (m.property p.source f) u := by
  have edge : ∀ past x a, Edge (install m d) past x a → ∀ e ∈ a.selection,
      m.can a.source e.1 e.2 = true ∧ ∃ f, Violation d a.source f ∧
        ∃ u, e ∈ u ∧ Solution (m.read a.source) (m.can a.source) (m.property a.source f) u := by
    intro past x a ha e he
    rw [ha.1.1]
    exact authorized m d faith x (ha.2.2.2.1.1 he)
  induction path with
  | last e _ => simpa only [List.mem_singleton,forall_eq] using edge _ _ _ e
  | step e _ _ ih =>
    intro p hp
    rcases List.mem_cons.mp hp with rfl|mem
    · exact edge _ _ _ e
    · exact ih p mem

#check pool_iff
#print axioms pool_iff
#check plan_exact
#print axioms plan_exact
#check minimal_plan
#print axioms minimal_plan
#check instance_iff
#print axioms instance_iff
#check authorized
#print axioms authorized
#check includes_minimal
#print axioms includes_minimal
#check path_explained
#print axioms path_explained

end PostSQLFix.Derivation
