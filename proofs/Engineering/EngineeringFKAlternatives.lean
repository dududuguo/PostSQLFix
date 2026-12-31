import Proofs

/-! A path through tables is a list of pools of already certified FK pairs.
The adapter supplies an identifier per oriented column pair. This checks the
untruncated plan space, not the top-k display or model choices. -/
set_option autoImplicit false
namespace EngineeringFKAlternatives
open PostSQLFix

def expand : List (List Nat) → List (List Nat)
  | [] => [[]]
  | pool :: pools => pool.flatMap fun edge => (expand pools).map (edge :: ·)

def legal : List (List Nat) → List Nat → Prop
  | [], [] => True
  | xs :: xss, y :: ys => y ∈ xs ∧ legal xss ys
  | _, _ => False

theorem exactPaths (pools : List (List Nat)) (path : List Nat) :
    path ∈ expand pools ↔ legal pools path := by
  induction pools generalizing path with
  | nil => cases path <;> simp [expand,legal]
  | cons p ps ih =>
    cases path <;> simp [expand,legal,ih]

theorem preservesPath (p q : List (List Nat)) (path : List Nat)
    (more : List.Forall₂ (fun a b => a ⊆ b) p q)
    (found : path ∈ expand p) : path ∈ expand q := by
  rw [exactPaths] at *
  induction more generalizing path with
  | nil => exact found
  | cons h _ ih =>
    cases path with
    | nil => exact False.elim found
    | cons a xs => exact ⟨h found.1,ih xs found.2⟩

/-- A larger menu cannot lose an accepted transition if the original plan
still passes with the same analysis. We make no completeness assumption. -/
theorem retainedCommit {Q K Op Hint : Type} [DecidableEq K] [DecidableEq Op]
    (E F : Env Q K Op Hint) (s : State Q K) (t : Q) (h : Hint)
    (L : Finset Op) (u : State Q K)
    (ok : gate E s (.candidate t h) = .accept L u)
    (same : F.analyze t = E.analyze t)
    (keep : ∀ p ∈ E.enumerate s.q t h, Pass E s.q t p →
       p ∈ F.enumerate s.q t h ∧ Pass F s.q t p) :
    ∃ p, gate F s (.candidate t h) = .accept p u := by
  obtain ⟨t',h',w,eq,ha,lt,hd,mem,pass,rfl⟩ := PostSQLFix.Proofs.gate_eq_accept E ok
  cases eq
  exact PostSQLFix.Proofs.gate_accepts_of F (same.trans ha) lt hd ⟨L,keep L mem pass⟩

def anchor (roles : List String) (qualifier : Option String) : Option String :=
  match roles with
  | [r] => some r
  | rs => match rs.filter (fun r => some r == qualifier) with
    | [r] => some r
    | _ => none

theorem explicitRole (roles : List String) (q : Option String) (r : String)
    (ambiguous : roles.length ≠ 1) (picked : anchor roles q = some r) :
    r ∈ roles ∧ q = some r := by
  have eq : roles.filter (fun x => some x == q) = [r] := by
    unfold anchor at picked
    split at picked
    · simp_all
    · split at picked <;> simp_all
  have mem : r ∈ roles.filter (fun x => some x == q) := by simp [eq]
  obtain ⟨member, same⟩ := List.mem_filter.mp mem
  exact ⟨member, (beq_iff_eq.mp same).symm⟩

#guard expand [[0,1],[2,3]] == [[0,2],[0,3],[1,2],[1,3]]
#guard expand [[0,1],[]] == []
#guard anchor ["p","q"] (some "q") == some "q"
#guard anchor ["p","q"] none == none
#guard anchor ["p","q"] (some "s") == none

def dump : IO Unit := do
  for i in [0:4] do
    for j in [0:4] do
      let x := [0,1].filter fun n => i.testBit n
      let y := [0,1].filter fun n => j.testBit n
      IO.println (s!"{i}\t{j}\t" ++ String.intercalate "," ((expand [x,y]).map fun row =>
        String.join (row.map toString)))
end EngineeringFKAlternatives
