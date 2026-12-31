import Std
/- The adapter supplies in-scope, table-specific role facts for a changed
   equality operand. A profile is a snapshot of ordinary SQL equality,
   grouped by the peer code using the same type and collation. -/
namespace EndpointRoles

structure Evidence where
  rows : Nat
  hits : Nat
  peak : Nat
  conflicts : Nat
  deriving Repr

def supported (e : Evidence) : Bool :=
  decide (0 < e.hits ∧ e.hits ≤ e.rows ∧ e.peak = 1 ∧ e.conflicts = 0)

-- Only the explicit role mismatch vetoes a binding. Rank 0 is best;
-- rank 2 keeps a neutral choice. Rank 3 withholds a profiled suggestion.
def rank (edited clash mapped : Bool) (profile : Option Evidence) : Nat :=
  if !edited then 2 else if clash then 4 else if !mapped then 2 else
  match profile with
  | none => 2
  | some e => if supported e then (if e.hits = e.rows then 0 else 1) else 3

def allow (xs : List Nat) := xs.all (· != 4)
def offer (xs : List Nat) := xs.all (· < 3)
def worst (xs : List Nat) := xs.foldr Nat.max 0

theorem veto (e c m : Bool) (p : Option Evidence) :
    rank e c m p = 4 ↔ e = true ∧ c = true := by
  cases e <;> cases c <;> cases m <;> cases p <;> simp [rank] <;> split
  · split <;> decide
  · decide

theorem unchanged (c m : Bool) (p : Option Evidence) : rank false c m p = 2 := by rfl
theorem unmeasured : rank true false true none = 2 := by rfl
theorem noBlanketVeto (p : Evidence) (m : Bool) : rank true false m (some p) ≠ 4 := by
  simp [veto]
theorem zero (n peak bad : Nat) : rank true false true (some ⟨n,0,peak,bad⟩) = 3 := by
  simp [rank,supported]
theorem priority (p : Evidence) :
    rank true false true (some p) < 2 ↔
    0 < p.hits ∧ p.hits ≤ p.rows ∧ p.peak = 1 ∧ p.conflicts = 0 := by
  simp only [rank, supported, Bool.not_true, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
  split <;> simp_all <;> split <;> decide
theorem full (p : Evidence) :
    rank true false true (some p) = 0 ↔ supported p = true ∧ p.hits = p.rows := by
  simp [rank]
  split <;> simp_all
theorem noExpansion (p : Evidence) (counts : List Nat)
    (upper : ∀ n ∈ counts, n ≤ p.peak)
    (h : rank true false true (some p) < 2) : ∀ n ∈ counts, n ≤ 1 := by
  have a := ((priority p).mp h).2.2.1
  exact fun n hn => a ▸ upper n hn
theorem conflictDominates (xs ys : List Nat) : allow (xs ++ 4 :: ys) = false := by
  simp [allow]
theorem offeredAllowed (xs : List Nat) (h : offer xs = true) : allow xs = true := by
  simp [offer,allow] at *
  intro x hx
  have := h x hx
  omega
theorem bound (xs : List Nat) (k : Nat) :
    worst xs ≤ k ↔ ∀ n ∈ xs, n ≤ k := by
  induction xs with
  | nil => simp [worst]
  | cons a xs ih =>
    change max a (worst xs) ≤ k ↔ _
    rw [List.forall_mem_cons, ← ih]
    omega
theorem orderIndependent (xs ys : List Nat) (h : xs.Perm ys) :
    worst xs = worst ys := by
  apply Nat.le_antisymm
  · rw [bound]
    exact fun n hn => (bound ys _).mp (Nat.le_refl _) n (h.mem_iff.mp hn)
  · rw [bound]
    exact fun n hn => (bound xs _).mp (Nat.le_refl _) n (h.mem_iff.mpr hn)

def table : List String :=
  [false,true].flatMap fun a => [false,true].flatMap fun b =>
  [false,true].flatMap fun c => (List.range 4).flatMap fun r =>
  (List.range 5).flatMap fun h => (List.range 3).flatMap fun p =>
  (List.range 2).map fun n =>
    s!"{a} {b} {c} {r} {h} {p} {n} {rank a b c (some ⟨r,h,p,n⟩)}"

end EndpointRoles
