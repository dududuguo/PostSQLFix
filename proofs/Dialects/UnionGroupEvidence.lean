/- New probe route only. A site is a resolved (role,column) identifier.
The caller supplies all possible owners of the engine's projection position.
Scope extraction, read-only execution, and the ordinary final gate are external. -/
namespace UnionGroupEvidence

structure Plan where
  arm : Bool
  code : Nat
  sites : List Nat
  previous : List Nat
  bindingArm : Bool

structure Receipt where
  owners : List Bool
  code : Nat
  site : Nat

def subset (xs ys : List Nat) := xs.all (fun x => ys.contains x)

def eligible (p : Plan) (r : Receipt) (extra : List Nat) : Bool :=
  p.bindingArm == p.arm && r.owners == [p.arm] && r.code == p.code &&
  (p.code == 1140 || (p.code == 1055 && p.previous.isEmpty && extra.isEmpty)) &&
  p.sites.contains r.site && subset p.previous p.sites && subset extra p.sites

theorem exact_check (p : Plan) (r : Receipt) (xs : List Nat) :
    eligible p r xs = true ↔
    ((((((p.bindingArm = p.arm ∧ r.owners = [p.arm]) ∧ r.code = p.code) ∧
      (p.code = 1140 ∨ ((p.code = 1055 ∧ p.previous = []) ∧ xs = []))) ∧
      r.site ∈ p.sites) ∧ (∀ x ∈ p.previous, x ∈ p.sites)) ∧
      (∀ x ∈ xs, x ∈ p.sites)) := by
  simp [eligible, subset, List.all_eq_true]

theorem unique_arm {p : Plan} {r : Receipt} {xs : List Nat}
    (h : eligible p r xs = true) : r.owners = [p.bindingArm] := by
  obtain ⟨⟨⟨⟨⟨⟨a,b⟩,_⟩,_⟩,_⟩,_⟩,_⟩ := (exact_check p r xs).mp h
  rw [a, b]

theorem no_extra_grant {p : Plan} {r : Receipt} {xs : List Nat}
    (h : eligible p r xs = true) : ∀ x ∈ r.site :: xs, x ∈ p.sites := by
  obtain ⟨⟨⟨_,site⟩,_⟩,more⟩ := (exact_check p r xs).mp h
  simpa using And.intro site more

theorem old_group_unchanged {p : Plan} {r : Receipt} {xs : List Nat}
    (h : eligible p r xs = true) (code : r.code = 1055) : xs = [] ∧ p.previous = [] := by
  obtain ⟨⟨⟨⟨⟨_,e⟩,cases⟩,_⟩,_⟩,_⟩ := (exact_check p r xs).mp h
  rw [← e, code] at cases
  simp at cases
  exact cases.symm

def publish (p : Plan) (r : Receipt) (xs : List Nat)
    (current budget frame gate : Bool) : Bool :=
  current && budget && frame && eligible p r xs && gate

theorem no_bypass (p : Plan) (r : Receipt) (xs : List Nat) (s b f g : Bool)
    (h : publish p r xs s b f g = true) :
    s = true ∧ b = true ∧ f = true ∧ g = true := by
  simp [publish] at h
  exact ⟨h.1.1.1.1,h.1.1.1.2,h.1.1.2,h.2⟩

#guard eligible ⟨false,1140,[1,2],[2],false⟩ ⟨[false],1140,1⟩ [2]
#guard !(eligible ⟨false,1140,[1,2],[2],false⟩ ⟨[true,false],1140,1⟩ [2])
#guard !(eligible ⟨false,1140,[1,2],[2],false⟩ ⟨[false],1140,1⟩ [3])
#print axioms exact_check
#print axioms unique_arm
#print axioms no_extra_grant
#print axioms old_group_unchanged
#print axioms no_bypass
end UnionGroupEvidence
