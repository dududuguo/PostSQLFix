import Std

/- Reporting policy for the public validator. An input is a strict error
   stream, not a list of all findings. Existing warnings are kept separately. -/
namespace SQLiteRisk
set_option autoImplicit false

inductive Mode where
  | strict | standard
  deriving DecidableEq

inductive Kind where
  | divisionRisk | incompatibleFunction | other
  deriving DecidableEq

variable {D K : Type} (kind : D → Kind)

def demote (sqlite : Bool) (m : Mode) (d : D) : Bool :=
  sqlite && m == .standard && kind d == .divisionRisk

def errors (sqlite : Bool) (m : Mode) (xs : List D) :=
  xs.filter fun d => !(demote kind sqlite m d)

def warnings (sqlite : Bool) (m : Mode) (xs ws : List D) :=
  ws ++ xs.filter (demote kind sqlite m)

theorem strict_default (sqlite : Bool) (xs ws : List D) :
    errors kind sqlite .strict xs = xs ∧ warnings kind sqlite .strict xs ws = ws := by
  simp [errors, warnings, demote]

theorem other_dialects (m : Mode) (xs ws : List D) :
    errors kind false m xs = xs ∧ warnings kind false m xs ws = ws := by
  simp [errors, warnings, demote]

theorem standard_errors (xs : List D) (d : D) :
    d ∈ errors kind true .standard xs ↔ d ∈ xs ∧ kind d ≠ .divisionRisk := by
  simp [errors, demote]

theorem standard_warnings (xs ws : List D) (d : D) :
    d ∈ warnings kind true .standard xs ws ↔
    d ∈ ws ∨ (d ∈ xs ∧ kind d = .divisionRisk) := by
  simp [warnings, demote]

theorem lossless (sqlite : Bool) (m : Mode) (xs ws : List D) :
    (errors kind sqlite m xs).length + (warnings kind sqlite m xs ws).length =
    xs.length + ws.length := by
  unfold warnings errors
  rw [List.length_append]
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases h : demote kind sqlite m x <;> simp [List.filter, h] at * <;> omega

/-- The monitor ignores both non-actionable kinds. The reporting policy
    demotes only one of them. The identity map may depend on scope aliases. -/
def keys (key : D → K) (xs : List D) :=
  (xs.filter fun d => kind d == .other).map key

theorem keys_same (sqlite : Bool) (m : Mode) (key : D → K) (xs : List D) :
    keys kind key (errors kind sqlite m xs) = keys kind key xs := by
  unfold keys errors demote
  rw [List.filter_filter]
  apply congrArg (List.map key)
  apply congrArg (fun p => List.filter p xs)
  funext d
  cases kind d <;> cases sqlite <;> cases m <;> decide

/-- All decisions based on these key streams are unchanged, for arbitrary
    histories and distinct before/after identity maps. Other inputs are fixed. -/
theorem decision_same {H R : Type} (before after : D → K) (xs ys : List D)
    (history : H) (gate : List K → List K → H → R) :
    gate (keys kind before (errors kind true .standard xs))
         (keys kind after (errors kind true .standard ys)) history =
    gate (keys kind before xs) (keys kind after ys) history := by
  rw [keys_same, keys_same]

example : errors id true .standard [.divisionRisk, .incompatibleFunction, .other] =
    [.incompatibleFunction, .other] := by decide
end SQLiteRisk
