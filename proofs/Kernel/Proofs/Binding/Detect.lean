import Binding

set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace PostSQLFix.Binding.Proofs
open PostSQLFix PostSQLFix.Binding

private lemma mem_roles (r : Role) : r ∈ roles := by
  cases r <;> simp [roles]

private lemma mem_columns_iff (r : Role) (name : String) :
    name ∈ columns r ↔ Exposes r name := by
  cases r <;> simp [columns, Exposes]

private lemma mem_refs_iff (q : Query) (x : Ref) : x ∈ refs q ↔ Occurs q x := by
  constructor
  · intro h
    simp only [refs, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact ⟨.first, rfl⟩
    · exact ⟨.second, rfl⟩
    · exact ⟨.filterCol, rfl⟩
  · rintro ⟨i, rfl⟩
    cases i <;> simp [refs, atSite]

theorem mem_owners_iff (x : Ref) (r : Role) : r ∈ owners x ↔ Resolves x r := by
  simp [owners, mem_roles, Resolves, mem_columns_iff]

theorem r1 : R1 := by
  intro x
  let p : Role → Bool := fun r =>
    (x.qualifier == none || x.qualifier == some r) && (columns r).contains x.column
  have hp : ∀ r, p r = true ↔ Resolves x r := fun r => by
    have h := mem_owners_iff x r
    simpa [owners, p, mem_roles] using h
  have hlen : (owners x).length = (roles.filter p).length := rfl
  rw [hlen, roles]
  cases hf : p .floor <;> cases hb : p .building
  · simp [hf, hb, Bound]
    rintro ⟨r, hr, _⟩
    cases r
    · exact absurd ((hp .floor).mpr hr) (by simp [hf])
    · exact absurd ((hp .building).mpr hr) (by simp [hb])
  · simp [hf, hb, Bound]
    refine ⟨.building, (hp .building).mp hb, ?_⟩
    intro r hr
    cases r
    · exact absurd ((hp .floor).mpr hr) (by simp [hf])
    · rfl
  · simp [hf, hb, Bound]
    refine ⟨.floor, (hp .floor).mp hf, ?_⟩
    intro r hr
    cases r
    · rfl
    · exact absurd ((hp .building).mpr hr) (by simp [hb])
  · simp [hf, hb, Bound]
    rintro ⟨r, _, huniq⟩
    have h1 := huniq .floor ((hp .floor).mp hf)
    have h2 := huniq .building ((hp .building).mp hb)
    have : Role.floor = Role.building := h1.trans h2.symm
    cases this

theorem mem_invalid_iff (q : Query) (x : Ref) : x ∈ invalid q ↔ Occurs q x ∧ ¬ Bound x := by
  have hx := r1 x
  simp [invalid, mem_refs_iff, hx]

theorem detection : Detection := by
  intro q x
  simp [violations, mem_invalid_iff]

theorem candidates : Candidates := by
  intro q e
  rcases e with ⟨x, r⟩
  simp [choices, Applicable, mem_invalid_iff, mem_roles, mem_columns_iff, and_assoc]

theorem a1 : A1 environment specification := by
  intro q v i hAn _ hNotBound
  simp only [environment, Option.some.injEq] at hAn
  subst hAn
  simp only [specification] at hNotBound ⊢
  exact (detection q (atSite q i)).mpr ⟨⟨i, rfl⟩, hNotBound⟩

theorem identityAdequate : IdentityAdequate environment faults := by
  refine ⟨?_, ?_⟩
  · intro x y h
    cases h
    rfl
  · intro q v hAn x
    simp only [environment, Option.some.injEq] at hAn
    subst hAn
    exact (detection q x).symm

end PostSQLFix.Binding.Proofs
