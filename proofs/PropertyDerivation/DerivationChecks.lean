import DeriveEffects
import DeriveStructure
import DeriveDomains
set_option autoImplicit false
namespace PostSQLFix.Derivation.Tests

def old : Store Bool Nat := fun _ => 0
def openBoth : Permit Bool Nat := fun _ _ => true
def two : Goal Bool Nat := .both (.eq false 1) (.eq true 2)
def cross : Goal Bool Nat := .either two (.both (.eq false 3) (.eq true 4))

/-- An edit authorized in one branch is not interchangeable with an edit
    of another branch. Both must satisfy the same witness. -/
theorem incompatible_mix :
    derive old openBoth cross = {{(false,1),(true,2)},{(false,3),(true,4)}} ∧
    {(false,1),(true,4)} ⊆ pool (derive old openBoth cross) ∧
    explains old openBoth cross {(false,1),(true,4)} = false := by decide

theorem immutability :
    derive old openBoth two = {{(false,1),(true,2)}} ∧
    derive old (fun k _ => k) two = ∅ ∧
    derive old openBoth (.both (.eq false 0) (.eq false 1)) = ∅ := by decide

/-- No solver taking just the property and the current observations can
    be both sound and complete for every possible frame policy. -/
theorem policy_needed :
    ¬∃ solve : Store Bool Nat → Goal Bool Nat → Finset (Row Bool Nat),
      ∀ s g can, solve s g = derive s can g := by
  rintro ⟨solve,h⟩
  have same := (h old two openBoth).symm.trans (h old two (fun k _ => k))
  rw [immutability.1,immutability.2.1] at same
  simp at same

/-- The current value can satisfy the left branch. Keeping only that
    branch before combining the second obligation would lose the repair. -/
def left : Goal Bool Nat := .either (.eq false 0) two
theorem guard_before_projection :
    derive old openBoth left = ∅ ∧
    derive old openBoth (.both left (.eq false 1)) = {{(false,1),(true,2)}} ∧
    derive old openBoth (.both (.eq false 1) left) = {{(false,1),(true,2)}} := by decide

namespace Cast
open PropertyOptions.Types
def input : Sig := ⟨"old_fn","old_ty",([],[])⟩
def expected : Sig := ⟨"new_fn","new_ty",([],[])⟩
def rule : Template := ⟨"transfer","new_fn",([],[])⟩
theorem paired :
    options ⟨{expected},{"new_ty"},{rule}⟩ input = ∅ ∧
    Typing.candidates input [expected] [rule] {"new_ty"} =
      {{.inl (some rule),.inr "new_ty"}} ∧
    Typing.candidates input [expected] [rule] ∅ = ∅ := by decide
end Cast

private def palette (n : Nat) := [0,1,2].filter (fun i => n.testBit i)
private def vectors : IO Unit := do
  for a in [:8] do
    for b in [:8] do
      for c in [:8] do
        for v in [:4] do
          let facts : Sites.Facts Bool Nat := [(true,palette a),(false,[2]),(true,palette b)]
          let res := Sites.domain (fun _ => v) (fun _ x => c.testBit x) facts true
          let mask := res.foldl (fun acc i => acc + 2^i) 0
          IO.println s!"domain {a} {b} {c} {v} {mask}"

#check incompatible_mix
#print axioms incompatible_mix
#check immutability
#print axioms immutability
#check policy_needed
#print axioms policy_needed
#check guard_before_projection
#print axioms guard_before_projection
#check Cast.paired
#print axioms Cast.paired

#eval vectors
end PostSQLFix.Derivation.Tests
