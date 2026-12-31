import Proofs.Contracts.Lookup

/-! A grouped CTE viewed as (visible key, hidden key, aggregate value).
    The visible equality already exists. A repair may only add the hidden
    equality, and only for the same row source. Both use SQL '='.
    The theorem needs actual uniqueness on the complete key. -/
set_option autoImplicit false
namespace CompleteKey
open PostSQLFix.Contracts.Lookup

variable {A B V : Type} [DecidableEq A] [DecidableEq B]

abbrev Row (A B V : Type) := (Option A × Option B) × V

def old (rows : List (Row A B V)) (x : Option A) :=
  rows.filter (fun r => hit x r.1.1)

def fixed (rows : List (Row A B V)) (x : Option A) (y : Option B) :=
  (old rows x).filter (fun r => hit y r.1.2)

theorem subquery (rows : List (Row A B V)) (x : Option A) (y : Option B) :
    (fixed rows x y).Sublist (old rows x) := List.filter_sublist

theorem fullKey {rows : List (Row A B V)} {x : Option A} {y : Option B}
    {r : Row A B V} (h : r ∈ fixed rows x y) :
    r ∈ rows ∧ r.1 = (x,y) ∧ x ≠ none ∧ y ≠ none := by
  obtain ⟨⟨a,b⟩,v⟩ := r
  cases x <;> cases y <;> cases a <;> cases b <;>
    simp_all [fixed,old,hit]

theorem atMostOne (rows : List (Row A B V)) (x : Option A) (y : Option B)
    (unique : (rows.map Prod.fst).Nodup) :
    (fixed rows x y).length ≤ 1 := by
  have sub : (fixed rows x y).Sublist rows :=
    (subquery rows x y).trans List.filter_sublist
  have nd := unique.sublist (sub.map Prod.fst)
  have keys : ∀ r ∈ fixed rows x y, r.1 = (x,y) :=
    fun _ hr => (fullKey hr).2.1
  generalize fixed rows x y = ys at keys nd ⊢
  match ys with
  | [] => simp
  | [r] => simp
  | a :: b :: tail =>
    have h : a.1 = b.1 := (keys a (by simp)).trans (keys b (by simp)).symm
    simp [h] at nd

theorem nonempty {rows : List (Row A B V)} {x : A} {y : B} {v : V}
    (unique : (rows.map Prod.fst).Nodup)
    (w : ((some x,some y),v) ∈ rows) :
    fixed rows (some x) (some y) = [((some x,some y),v)] := by
  have h := atMostOne rows (some x) (some y) unique
  have p : ((some x,some y),v) ∈ fixed rows (some x) (some y) := by simp [fixed,old,hit,w]
  generalize fixed rows (some x) (some y) = ys at h p ⊢
  match ys with
  | [] => contradiction
  | [a] => simp at p; rw [p]
  | a :: b :: _ => simp at h

theorem nullOuter (rows : List (Row A B V)) (x : Option A) :
    fixed rows x none = [] := by simp [fixed, hit]

example : let rs := [((some 1,some 2),4), ((some 1,some 3),9)]
          (old rs (some 1)).length = 2 ∧ (fixed rs (some 1) (some 3)).map Prod.snd = [9] := by
  decide

#print axioms subquery
#print axioms fullKey
#print axioms atMostOne
#print axioms nonempty
#print axioms nullOuter
end CompleteKey
