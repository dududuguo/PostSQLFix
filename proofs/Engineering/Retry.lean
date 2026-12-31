import Menu
set_option autoImplicit false
namespace PromptRetry
open PromptMenu
variable {K : Type} [DecidableEq K]

/- xs is a ranked stream of complete rendered SQL keys for one family
   after frame validation. A key is scoped to one committed state. -/
def menu (limit : Nat) (seen xs : List K) := (fresh seen xs).take limit

theorem exclusion {k : K} {n seen xs} (h : k ∈ menu n seen xs) :
    k ∈ xs ∧ k ∉ seen :=
  (freshExact seen xs k).mp (List.mem_of_mem_take h)

theorem nodup (n : Nat) (seen xs : List K) : (menu n seen xs).Nodup :=
  (noDuplicate seen xs).sublist (List.take_sublist ..)

theorem count (n : Nat) (seen xs : List K) :
    (menu n seen xs).length = min n (fresh seen xs).length := by
  simp [menu]

theorem fill {n : Nat} {seen xs : List K} (h : n ≤ (fresh seen xs).length) :
    (menu n seen xs).length = n := by
  rw [count, min_eq_left h]

theorem deadPrefix {seen : List K} {k : K} (hk : k ∈ seen) (xs : List K) (n : Nat) :
    menu n seen (k::xs) = menu n seen xs := by simp [menu,fresh,hk]

theorem complete {n : Nat} {seen xs : List K} (h : (fresh seen xs).length ≤ n) (k : K) :
    k ∈ menu n seen xs ↔ k ∈ xs ∧ k ∉ seen := by
  rw [menu,List.take_of_length_le h,freshExact]

theorem decode {n : Nat} {seen xs : List K} {i : Nat} {k : K}
    (h : (menu n seen xs)[i]? = some k) :
    i < n ∧ (fresh seen xs)[i]? = some k ∧ k ∉ seen := by
  have hi : i < (menu n seen xs).length := by
    by_contra! he
    rw [List.getElem?_eq_none he] at h
    contradiction
  rw [count] at hi
  have h' : i < n := (lt_min_iff.mp hi).1
  exact ⟨h',by simpa [menu,List.getElem?_take,h'] using h,
    (exclusion (List.mem_of_getElem? h)).2⟩

-- Rejection of slot 0 must not suppress the first undisplayed option.
theorem witness :
    fresh [0] ([0,1,2,3,4,5].take 5) = [1,2,3,4] ∧
    menu 5 [0] [0,1,2,3,4,5] = [1,2,3,4,5] := by decide

#print axioms exclusion
#print axioms nodup
#print axioms count
#print axioms fill
#print axioms deadPrefix
#print axioms complete
#print axioms decode
#print axioms witness
end PromptRetry
