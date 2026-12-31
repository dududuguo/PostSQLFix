import Std

namespace FinalMenu
-- Scope: optional menus. Deterministic total projections are handled
-- before this scheduler. No attempt can substitute for a queued choice.
def run (used limit : Nat) (queued stopped : Bool) :=
  used < limit && !queued && (stopped || (limit == 5 && used == 4))

theorem noPreemption (u k : Nat) (q : Bool) (h : run u k q false) :
    u = 4 ∧ k = 5 ∧ q = false := by
  simp [run] at h
  grind

theorem protectsMenu (u k : Nat) (s : Bool) : run u k true s = false := by simp [run]

theorem fallback (u k : Nat) :
    run u k false true ↔ u < k := by simp [run]

theorem cost (u k : Nat) (q s : Bool) (h : run u k q s) :
    u + 1 ≤ k ∧ run k k q s = false := by
  simp [run] at *
  omega

-- A successful fourth repair or a fifth queued choice must remain reachable.
theorem fourth : run 3 5 false false = false := by decide
theorem fifth : run 4 5 true false = false := by decide

#print axioms noPreemption
#print axioms protectsMenu
#print axioms fallback
#print axioms cost
#print axioms fourth
#print axioms fifth
-- Only the selected, finished code can authorize a choice. Normalizing
-- transport errors or truncated generations to acceptance is forbidden.
def decode (finished : Bool) (s : String) : Option Nat :=
  if !finished then none
  else if s = "1" then some 1 else if s = "0" then some 0 else none

theorem onlyOne (f : Bool) (s : String) :
    decode f s = some 1 ↔ f = true ∧ s = "1" := by
  unfold decode
  split <;> simp_all <;> split <;> simp_all
theorem refusal : decode true "0" = some 0 := by decide
theorem truncated (s : String) : decode false s = none := rfl
#print axioms onlyOne
#print axioms refusal
#print axioms truncated
end FinalMenu
