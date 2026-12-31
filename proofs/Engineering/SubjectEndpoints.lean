import Std
/- Inputs describe a *changed* direct equality operand at a missing
   qualified field. Only a reviewed pair of physical roles can veto.
   The profile is from a grouped peer and the original source bag. -/
namespace SubjectEndpoints

structure Stats where
  rows : Nat
  hits : Nat
  peak : Nat
  conflicts : Nat

def usable (e : Stats) : Bool :=
  decide (e.hits ≤ e.rows ∧ e.peak = 1 ∧ 2 * e.conflicts < e.hits)

def rank (localPair excluded mapped : Bool) (sample : Option Stats) : Nat :=
  if !localPair then 2 else if excluded then 4 else
  match sample with
  | none => 2
  | some e => if mapped && usable e then 1 else 2

theorem veto (a b c : Bool) (s : Option Stats) :
    rank a b c s = 4 ↔ a = true ∧ b = true := by
  cases a <;> cases b <;> cases c <;> cases s <;> simp [rank] <;> split <;> decide

theorem external (b c : Bool) (s : Option Stats) : rank false b c s = 2 := by rfl

theorem exact (e : Stats) :
    rank true false true (some e) = 1 ↔
    e.hits ≤ e.rows ∧ e.peak = 1 ∧ 2 * e.conflicts < e.hits := by
  simp [rank,usable]

theorem noFabricatedSupport (e : Stats) : rank true false false (some e) = 2 := by
  simp [rank]

theorem noSample (m : Bool) : rank true false m none = 2 := by rfl

theorem noOverlap (n p c : Nat) :
    rank true false true (some ⟨n,0,p,c⟩) = 2 := by simp [rank,usable]

theorem supportNotAuthority (m : Bool) (s : Option Stats) :
    rank true false m s ≠ 4 := by simp [veto]

theorem partialIsNotTotal :
    rank true false true (some ⟨695,66,1,3⟩) = 1 ∧
    rank true false true (some ⟨695,236,1,234⟩) = 2 := by decide

theorem strictMajority (e : Stats) (h : rank true false true (some e) = 1) :
    e.hits - e.conflicts > e.conflicts := by
  have := ((exact e).mp h).2.2
  omega

theorem fanout (e : Stats) (h : 1 < e.peak) : rank true false true (some e) = 2 := by
  simp [rank,usable,show e.peak ≠ 1 by omega]

theorem allPeers (e : Stats) (counts : List Nat) (bound : ∀ n ∈ counts, n ≤ e.peak)
    (h : rank true false true (some e) = 1) : ∀ n ∈ counts, n ≤ 1 := by
  have := ((exact e).mp h).2.1
  exact fun n hn => this ▸ bound n hn

theorem contradictory (e : Stats) (h : e.hits ≤ 2 * e.conflicts) :
    rank true false true (some e) = 2 := by
  simp [rank,usable,show ¬2 * e.conflicts < e.hits by omega]

def table : List String :=
  [false,true].flatMap fun a => [false,true].flatMap fun b =>
  [false,true].flatMap fun c => (List.range 5).flatMap fun r =>
  (List.range 6).flatMap fun h => (List.range 3).flatMap fun p =>
  (List.range 4).map fun n =>
    s!"{a} {b} {c} {r} {h} {p} {n} {rank a b c (some ⟨r,h,p,n⟩)}"

end SubjectEndpoints
