import Std
set_option autoImplicit false

/- The adapter associates a trace with one statement and one attempt.
   A successful prepare alone, a partial fetch or a late error is insufficient. -/
namespace SQLiteReceipt
inductive Step where
  | row | done | fault
  deriving DecidableEq, Repr

def drained : List Step → Bool
  | [.done] => true
  | .row :: xs => drained xs
  | _ => false

/-- Zero rows is a successful execution. The first non-row must be DONE. -/
theorem drained_iff (xs : List Step) :
    drained xs = true ↔ ∃ n, xs = List.replicate n Step.row ++ [.done] := by
  induction xs with
  | nil =>
    simp [drained]
  | cons x xs ih =>
    constructor
    · cases x with
      | row =>
        intro h
        obtain ⟨n, rfl⟩ := ih.mp h
        exact ⟨n+1, by simp [List.replicate_succ]⟩
      | done =>
        cases xs with
        | nil => exact fun _ => ⟨0, rfl⟩
        | cons => simp [drained]
      | fault => simp [drained]
    · rintro ⟨n, h⟩
      cases n with
      | zero => rw [h]; rfl
      | succ n =>
        rw [List.replicate_succ, List.cons_append] at h
        obtain ⟨h1, h2⟩ := List.cons.inj h
        subst x
        exact ih.mpr ⟨n, h2⟩

#guard drained [.done]
#guard drained [.row,.row,.done]
#guard !drained [.row,.fault]
#guard !drained [.row]
#guard !drained [.done,.done]
#print axioms drained_iff
end SQLiteReceipt
