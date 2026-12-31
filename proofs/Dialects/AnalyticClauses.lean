import Std
namespace AnalyticClauses

-- A partition is already ordered, with NULLs and collation folded into
-- peer keys. Rows ties are resolved once, before adding any hidden slot.
inductive FunctionKind where
  | denseRank | rank | rowNumber | frameSum | firstValue
  deriving DecidableEq

def ignoresFrame : FunctionKind → Bool
  | .denseRank | .rank | .rowNumber => true
  | _ => false

structure Current where
  prior : List Nat
  peer : Nat
  frame : List Nat

def result (k : FunctionKind) (s : Current) : Option Nat :=
  match k with
  | .denseRank => some ((s.prior.filter (· != s.peer)).eraseDups.length+1)
  | .rank => some ((s.prior.filter (· != s.peer)).length+1)
  | .rowNumber => some (s.prior.length+1)
  | .frameSum => if s.frame.isEmpty then none else some s.frame.sum
  | .firstValue => s.frame.head?

theorem independent (k : FunctionKind) (s : Current) (f : List Nat)
    (ok : ignoresFrame k = true) :
    result k s = result k {s with frame := f} := by
  cases k <;> first | rfl | contradiction

theorem characterization (k : FunctionKind) :
    ignoresFrame k = true ↔ ∀ s f, result k s = result k {s with frame := f} := by
  constructor
  · intro h s f; exact independent k s f h
  · intro h
    specialize h ⟨[],0,[]⟩ [3]
    cases k <;> first | rfl | contradiction

theorem peerAndCounterexample :
    let s : Current := ⟨[1,1,2],2,[2]⟩
    result .denseRank s = some 2 ∧ result .rank s = some 3 ∧ result .rowNumber s = some 4 ∧
    result .frameSum s ≠ result .frameSum {s with frame := [1,1,2,2]} := by decide

-- SQL NULL in a condition is not TRUE. The stored slot carries the value
-- of the same window occurrence, so no tie is evaluated a second time.
def keep (b : Option Bool) : Bool := b == some true

variable {R V A : Type}
def qualify (input : List R) (windowAt : R → V) (test : V → Option Bool) (out : R → V → A) :=
  input.filterMap fun r => let v := windowAt r; if keep (test v) then some (out r v) else none

def project (input : List R) (windowAt : R → V) (out : R → V → A) :=
  input.map fun r => let v := windowAt r; (out r v,v)

def postFilter (xs : List (A × V)) (test : V → Option Bool) :=
  (xs.filter (fun r => keep (test r.2))).map Prod.fst

theorem afterWindow (input : List R) (windowAt : R → V) (test : V → Option Bool)
    (out : R → V → A) :
    postFilter (project input windowAt out) test = qualify input windowAt test out := by
  induction input with
  | nil => rfl
  | cons x xs ih =>
    cases eq : keep (test (windowAt x)) <;> simp [postFilter,project,qualify,eq] at ih ⊢ <;> exact ih

theorem presentation (input : List R) (windowAt : R → V) (test : V → Option Bool)
    (out : R → V → A) (sortLimit : List A → List A) :
    sortLimit (postFilter (project input windowAt out) test) =
      sortLimit (qualify input windowAt test out) := by rw [afterWindow]

theorem earlyLimitCounterexample :
    let xs := [(1,0),(2,1)]
    let ok := fun n : Nat => some (n == 1)
    (postFilter xs ok).take 1 ≠ postFilter (xs.take 1) ok := by decide

-- Conditional aggregation changes the vector of arguments, not the
-- partition's rows. The reduction may be any function on non-NULL inputs.
def masked (xs : List R) (test : R → Option Bool) (read : R → Option A) :=
  xs.map fun x => if keep (test x) then read x else none

theorem nonNullArguments (xs : List R) (test : R → Option Bool) (read : R → Option A) :
    (masked xs test read).filterMap id =
      (xs.filter fun x => keep (test x)).filterMap read := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases eq : keep (test x) <;> simp [masked,eq] at ih ⊢
    · exact ih
    · cases rx : read x <;> simp [rx,ih]

theorem retainRows (xs : List R) (test : R → Option Bool) (read : R → Option A) :
    (masked xs test read).length = xs.length := by simp [masked]

#print axioms independent
#print axioms characterization
#print axioms peerAndCounterexample
#print axioms afterWindow
#print axioms presentation
#print axioms earlyLimitCounterexample
#print axioms nonNullArguments
#print axioms retainRows
end AnalyticClauses
