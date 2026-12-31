import DeriveDomains
import DeriveRelations

/- Grouping and FK adapters for the engineering projection. A failed binding
   occurrence carries a finite relation of (whole route, normalized field).
   The field guard is imposed by the fixed-name repair contract. -/
set_option autoImplicit false
namespace PostSQLFix.Derivation.Projection
open Sites

variable {K P C : Type} [DecidableEq K] [DecidableEq P] [DecidableEq C]

def grouped (old : Finset K) (reads : List K) (editable : K → Bool) (k : K) :=
  domain (fun i => decide (i ∈ old)) (fun i v => editable i && v)
    (reads.map fun i => (i,[true])) k

omit [DecidableEq P] [DecidableEq C] in
theorem grouped_iff (old : Finset K) (reads : List K) (editable : K → Bool) (k : K) :
    true ∈ grouped old reads editable k ↔ k ∈ reads ∧ k ∉ old ∧ editable k = true := by
  rw [grouped,domain_iff]
  simp [Meets,and_assoc]

abbrev Providers (K P C : Type) := Facts K (Option (P × C))
def vacant : Store K (Option (P × C)) := fun _ => none

def sameField (wanted : K → C) (k : K) : Option (P × C) → Bool
  | none => false
  | some (_,c) => decide (c = wanted k)

def providers (wanted : K → C) (facts : Providers K P C) (k : K) :=
  domain vacant (sameField wanted) facts k

/-- The use list is divided by key, not unioned by table name. A bad
    spelling at a different key cannot invalidate an exact-name witness. -/
theorem provider_iff (wanted : K → C) (facts : Providers K P C) (k : K) (p : P) (c : C) :
    some (p,c) ∈ providers wanted facts k ↔
      (∃ u ∈ facts, u.1 = k ∧ none ∉ u.2) ∧
      (∀ u ∈ facts, u.1 = k → some (p,c) ∈ u.2) ∧ c = wanted k := by
  rw [providers,domain_iff]
  simp only [vacant,Meets,sameField,decide_eq_true_eq]
  push Not
  rfl

theorem independent (wanted : K → C) (facts : Providers K P C) (k other : K) (options : List (Option (P × C)))
    (ne : other ≠ k) :
    providers wanted ((other,options)::facts) k = providers wanted facts k := by
  have h : ((other,options)::facts).filter (fun u => u.1 == k) =
      facts.filter (fun u => u.1 == k) := by simp [ne]
  unfold providers domain
  rw [h]

theorem separate_routes :
    let facts : Providers Bool Nat Nat :=
      [(true,[some (0,1),some (1,1)]),(false,[some (0,1)]),(true,[some (1,1)])]
    let name := fun k => if k then 1 else 2
    providers name facts true = [some (1,1)] ∧ providers name facts false = [] := by decide

#check grouped_iff
#print axioms grouped_iff
#check provider_iff
#print axioms provider_iff
#check independent
#print axioms independent
#check separate_routes
#print axioms separate_routes

end PostSQLFix.Derivation.Projection
