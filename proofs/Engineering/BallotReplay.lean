import Std
namespace BallotReplay

-- The archive identifies one transition. A positive intervention does
-- not grant a new trial or relax any monitor or execution requirement.
structure Step where
  state : Nat
  attempt : Nat
  kind : Nat
  sql : Option String
  accepted : Bool
  deriving DecidableEq

structure Anchor where
  prefixTrace : List Step
  state : Nat
  attempt : Nat
  current : String
  proposal : String
  deriving DecidableEq

def vote (original observed : Anchor) (approved already : Bool) : Bool :=
  approved && !already && decide (observed = original) &&
    decide (1 ≤ original.attempt ∧ original.attempt ≤ 5)

theorem samePoint (x y : Anchor) (a b : Bool) :
    vote x y a b = true ↔
      a = true ∧ b = false ∧ y = x ∧ 1 ≤ x.attempt ∧ x.attempt ≤ 5 := by
  simp [vote, and_assoc]

theorem noSecond (x y : Anchor) (a : Bool) : vote x y a true = false := by
  simp [vote]

theorem wrongPrefix (x y : Anchor) (a b : Bool)
    (ne : x.prefixTrace ≠ y.prefixTrace) : vote x y a b = false := by
  have h : y ≠ x := by intro h; exact ne (congrArg Anchor.prefixTrace h.symm)
  simp [vote,h]

def outcome (x : Anchor) (events : List Step) (final : String) (receipt : Bool) : Prop :=
  receipt = true ∧ final = x.proposal ∧ final ≠ x.current ∧
    events = x.prefixTrace ++ [⟨x.state,x.attempt,1,some final,true⟩]

theorem exactlyOne (x : Anchor) (events : List Step) (final : String) (r : Bool)
    (ok : outcome x events final r) :
    events.length = x.prefixTrace.length + 1 ∧ x.prefixTrace <+: events := by
  rw [ok.2.2.2]
  exact ⟨by simp, ⟨_,rfl⟩⟩

theorem independentReceipt (x : Anchor) (events : List Step) (final : String) :
    ¬ outcome x events final false := by simp [outcome]

theorem unrelatedSuccess (x : Anchor) (events : List Step) (final : String) (r : Bool)
    (ne : final ≠ x.proposal) : ¬ outcome x events final r := by
  intro h; exact ne h.2.1

#print axioms samePoint
#print axioms noSecond
#print axioms wrongPrefix
#print axioms exactlyOne
#print axioms independentReceipt
#print axioms unrelatedSuccess
end BallotReplay
