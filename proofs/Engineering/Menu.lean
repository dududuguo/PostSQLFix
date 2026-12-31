import Submission

set_option autoImplicit false
namespace PromptMenu
open Suite

/- Each entry describes the simultaneous replacement at all uses of ONE
   reference in one block. Each request is compiled from the committed AST.
   The list rank carries no authorization. -/
structure OptionEdit where
  sites : List Request
  deriving Lean.FromJson

def passes (o : OptionEdit) :=
  !o.sites.isEmpty && o.sites.all (fun q => (boundary q).isNone)

def safe (o : OptionEdit) : Prop :=
  o.sites ≠ [] ∧ ∀ q ∈ o.sites, Ordinary q

def offered (n : Nat) (xs : List OptionEdit) := (xs.filter passes).take n

theorem exact (o : OptionEdit) : passes o = true ↔ safe o := by
  simp [passes,safe,List.all_eq_true,Suite.Solution.all.boundary.exact]

theorem sound {n xs o} (h : o ∈ offered n xs) : o ∈ xs ∧ safe o := by
  have hx := List.mem_of_mem_take h
  exact (List.mem_filter.mp hx).imp_right (exact o).mp

theorem allEdges {n xs o} (h : o ∈ offered n xs) {q} (hq : q ∈ o.sites)
    {l} (hl : l ∈ q.links) (changed : l.old ≠ l.next) : Connect l ∧ Fixed l :=
  (((sound h).2.2 q hq).1 l hl).resolve_left changed

theorem boundEdit {n xs o} (h : o ∈ offered n xs) {q} (hq : q ∈ o.sites)
    {e} (he : e ∈ q.edits) (changed : e.old ≠ e.next) :
    ¬ ValidRole q.sources e.old ∧ ValidRole q.sources e.next :=
  (((sound h).2.2 q hq).2 e he).resolve_left changed

theorem noStarvation {xs ys : List OptionEdit} {o} {n}
    (h : safe o) (room : (xs.filter passes).length < n) :
    o ∈ offered n (xs ++ o :: ys) := by
  simp only [offered,List.filter_append,List.filter_cons_of_pos ((exact o).mpr h)]
  rw [List.take_append, List.take_of_length_le (Nat.le_of_lt room)]
  have : ∃ m, n - (xs.filter passes).length = m + 1 := by
    exact ⟨n - (xs.filter passes).length - 1, by omega⟩
  obtain ⟨m,hm⟩ := this
  simp [hm]

theorem firstBadDoesNotBlock {xs : List OptionEdit} {o} (h : ¬ safe o) (n : Nat) :
    offered n (o :: xs) = offered n xs := by
  simp [offered,exact,h]

/- Keys represent complete rendered SQL at this committed state. A failed
   query does not blacklist one of its column names in other candidates. -/
def fresh {K : Type} [DecidableEq K] (seen : List K) : List K → List K
  | [] => []
  | k :: ks => if k ∈ seen then fresh seen ks else k :: fresh (k::seen) ks

theorem freshExact {K : Type} [DecidableEq K] (seen xs : List K) (k : K) :
    k ∈ fresh seen xs ↔ k ∈ xs ∧ k ∉ seen := by
  induction xs generalizing seen with
  | nil => simp [fresh]
  | cons x xs ih =>
    by_cases h : x ∈ seen
    · simp only [fresh, if_pos h, ih, List.mem_cons]
      grind
    · simp only [fresh, if_neg h, List.mem_cons, ih]
      grind

theorem noDuplicate {K : Type} [DecidableEq K] (seen xs : List K) :
    (fresh seen xs).Nodup := by
  induction xs generalizing seen with
  | nil => simp [fresh]
  | cons x xs ih =>
    by_cases h : x ∈ seen
    · simp [fresh,h,ih]
    · simp [fresh,h,ih,freshExact]

theorem nextState {K : Type} [DecidableEq K] (xs : List K) (k : K) :
    k ∈ fresh [] xs ↔ k ∈ xs := by simp [freshExact]

#print axioms freshExact
#print axioms noDuplicate
#print axioms nextState
#print axioms exact
#print axioms sound
#print axioms allEdges
#print axioms boundEdit
#print axioms noStarvation
#print axioms firstBadDoesNotBlock
end PromptMenu
