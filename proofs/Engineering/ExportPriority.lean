import Std
namespace ExportPriority

-- Each producer on the path has a source count and the kinds of all its
-- existing outputs. An alias on a direct column remains a direct read.
structure Block where
  sources : Nat
  direct : List Bool

def simple (p : List Block) := p.all (fun b => b.sources == 1 && b.direct.all id)

inductive Phase where | initial | next | stopped deriving DecidableEq

-- "left" is the minimum of all applicable remaining proposal budgets.
def due (plain : Bool) (phase : Phase) (left : Nat) : Bool :=
  left > 0 && if plain then phase == .initial
              else (phase == .stopped || (phase == .next && left == 1))

theorem zero (b : Bool) (p : Phase) : due b p 0 = false := by simp [due]

theorem immediate (p : List Block) (n : Nat) :
    due (simple p) .initial (n+1) = true ↔
      ∀ b ∈ p, b.sources = 1 ∧ ∀ item ∈ b.direct, item = true := by
  simp [due,simple]

theorem noPreempt (n : Nat) : due false .next (n+2) = false := by simp [due]

theorem fallback (n : Nat) : due false .stopped (n+1) = true := by simp [due]

theorem finalSlot (n : Nat) : due false .next n = true ↔ n = 1 := by
  simp [due]
  omega

theorem noRetryOfImmediate (n : Nat) :
    due true .next n = false ∧ due true .stopped n = false := by simp [due]

theorem fitsBoth (localLeft globalLeft : Nat) (b : Bool) (p : Phase)
    (ok : due b p (min localLeft globalLeft)) :
    1 ≤ localLeft ∧ 1 ≤ globalLeft := by
  have bound : 0 < min localLeft globalLeft := of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1
  omega

-- If a prior local step commits while spare budget remains, the deferred
-- branch was never taken anywhere in that successful prefix.
theorem oldPrefix (n : Nat) (before : List Nat)
    (spare : ∀ used ∈ before, used + 1 < n) :
    (before.filter (fun used => due false .next (n-used))) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro k h
  obtain ⟨old,fired⟩ := List.mem_filter.mp h
  have h₁ := (finalSlot _).mp fired
  have h₂ := spare k old
  omega

#print axioms zero
#print axioms immediate
#print axioms noPreempt
#print axioms fallback
#print axioms finalSlot
#print axioms noRetryOfImmediate
#print axioms fitsBoth
#print axioms oldPrefix
end ExportPriority
