/- One traversal, with a fixed catalog and resolver. A key denotes a resolved
producer scope. The consumer's role is applied only after the lookup.
The Python scope-to-key correspondence is an external premise. -/
namespace GroupScopeReuse
variable {F R O : Type}

def Valid (compute : Nat → F) (cache : Nat → Option F) : Prop :=
  ∀ k v, cache k = some v → v = compute k

def read (compute : Nat → F) (cache : Nat → Option F) (k : Nat) :=
  (cache k).getD (compute k)

def save (compute : Nat → F) (cache : Nat → Option F) (k : Nat) :=
  fun j => if j = k then some (compute k) else cache j

theorem save_valid {compute : Nat → F} {cache : Nat → Option F}
    (h : Valid compute cache) (k : Nat) : Valid compute (save compute cache k) := by
  intro j v hv
  by_cases hj : j = k
  · subst j
    simp [save] at hv
    exact hv.symm
  · exact h j v (by simpa [save, hj] using hv)

theorem roles_exact {compute : Nat → F} {cache : Nat → Option F}
    (h : Valid compute cache) (project : R → F → O) (uses : List (R × Nat)) :
    uses.map (fun p => project p.1 (read compute cache p.2)) =
    uses.map (fun p => project p.1 (compute p.2)) := by
  apply List.map_congr_left
  intro p _
  unfold read
  cases e : cache p.2 with
  | none => rfl
  | some v => simp [h _ _ e]

#print axioms save_valid
#print axioms roles_exact
end GroupScopeReuse
