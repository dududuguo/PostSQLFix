/- In a block with no grouping aggregate, MySQL ANY_VALUE adds a scalar
   projection. Assume ordinary projection without DISTINCT or LIMIT. -/
namespace AnyValueProjection
variable {R V K C : Type}

def FD (rows : List R) (key : R → K) (col : R → C) : Prop :=
  ∀ x ∈ rows, ∀ y ∈ rows, key x = key y → col x = col y

def extend (rows : List R) (value : R → V) := rows.map fun r => (r, value r)

theorem length_preserved (rows : List R) (value : R → V) :
    (extend rows value).length = rows.length := by simp [extend]

theorem original_dependencies (rows : List R) (value : R → V) (key : R → K) (col : R → C) :
    FD (extend rows value) (fun r => key r.1) (fun r => col r.1) ↔ FD rows key col := by
  simp [extend, FD]

example : ¬ FD (extend [(5,1),(5,2)] id) (fun r => r.1.1) (fun r => r.1.2) := by
  rw [original_dependencies _ _ Prod.fst Prod.snd]
  intro h
  have bad := h (5,1) (by simp) (5,2) (by simp) rfl
  contradiction

#print axioms length_preserved
#print axioms original_dependencies
end AnyValueProjection
