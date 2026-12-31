import Std
set_option autoImplicit false
namespace RepairOrder

/- One nonrecursive UNION ALL producer with explicit column names. Widths
   are analyzer outputs. Neither use of the CTE nor SQL evaluation is inferred.
   A legal change of width may only add or drop trailing bare NULLs. -/
structure Shape where
  names : Nat
  left : Nat
  right : Nat
  deriving DecidableEq

def eligible (s : Shape) : Bool := decide (0 < s.left ∧ s.left < s.right ∧ s.names = s.right)
def pad (s : Shape) : Shape := {s with left := s.left + (s.right - s.left)}
def trim (s : Shape) : Shape := {s with names := s.left}
def clean (s : Shape) := s.names = s.left ∧ s.left = s.right
def errors (s : Shape) := (if s.names = s.left then 0 else 1) +
  (if s.left = s.right then 0 else 1)
def consumer (s : Shape) (i : Nat) := i < s.names
def canPad (s : Shape) := s.left < s.right ∧ s.names = s.right
def canDrop (s : Shape) (suffix : Nat) :=
  s.left < s.right ∧ s.names = s.left ∧ s.right - s.left ≤ suffix

theorem exact (s : Shape) : eligible s = true ↔ 0 < s.left ∧ canPad s := by
  simp [eligible,canPad]
theorem finishes {s : Shape} (h : eligible s) : clean (pad s) := by
  simp [eligible] at h
  simp [clean,pad]; omega
theorem interface (s : Shape) (i : Nat) : consumer (pad s) i ↔ consumer s i := Iff.rfl
theorem uniqueWidth {s : Shape} (h : eligible s) (w : Nat)
    (ok : clean {s with left := w}) : w = (pad s).left := by
  exact ok.2.trans (finishes h).2.symm
theorem strict {s : Shape} (h : eligible s) : errors (pad s) < errors s := by
  have hc := finishes h
  simp [eligible] at h
  simp [errors,hc.1,hc.2,show s.names ≠ s.left by omega,show s.left ≠ s.right by omega]
theorem deceptive {s : Shape} (h : eligible s) :
    errors (trim s) < errors s ∧ ¬ clean (trim s) := by
  simp [eligible] at h
  simp [trim,errors,clean,show s.names ≠ s.left by omega,show s.left ≠ s.right by omega]
theorem losesRead {s : Shape} (h : eligible s) :
    ∃ i, consumer s i ∧ ¬ consumer (trim s) i := by
  simp [eligible] at h
  exact ⟨s.left,by simp [consumer,trim]; omega⟩
theorem blocked {s : Shape} (h : eligible s) (suffix : Nat)
    (real : suffix < s.right - s.left) :
    ¬ canPad (trim s) ∧ ¬ canDrop (trim s) suffix := by
  simp [eligible] at h
  simp [canPad,canDrop,trim]; omega
theorem prefixPreserved {α : Type} (xs : List (Option α)) (n : Nat) :
    (xs ++ List.replicate n none).take xs.length = xs := by simp

#print axioms exact
#print axioms finishes
#print axioms interface
#print axioms uniqueWidth
#print axioms strict
#print axioms deceptive
#print axioms losesRead
#print axioms blocked
#print axioms prefixPreserved
end RepairOrder
