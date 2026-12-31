import PlanRealization

/- Additional BEAVER FK plans, relative to the committed diagnostics.
   A hop is oriented in traversal order. The key on its *destination*
   must be unique even when traversing a foreign key in reverse.
   Existing grants are separate. This is a search model for new offers,
   not a new commit rule. Parser, catalog and execution are external. -/
set_option autoImplicit false
namespace FKPlanRecovery

structure Hop where
  witnessed : Bool
  uniqueTarget : Bool
  deriving DecidableEq

def eligible (exactOwner : Bool) (path : List Hop) :=
  exactOwner && !path.isEmpty && path.all fun h => h.witnessed && h.uniqueTarget

theorem route_iff (exactOwner : Bool) (path : List Hop) :
    eligible exactOwner path = true ↔
    exactOwner = true ∧ path ≠ [] ∧ ∀ h ∈ path, h.witnessed = true ∧ h.uniqueTarget = true := by
  simp [eligible, List.all_eq_true, and_assoc]

/-- Reranking the providers cannot remove any eligible alternative. -/
theorem reorder (a b : List (Bool × List Hop)) (h : a.Perm b) :
    (a.filter (fun p => eligible p.1 p.2)).Perm (b.filter (fun p => eligible p.1 p.2)) :=
  h.filter _

variable {K A : Type}

/-- K is a diagnosed binding identity. Distinct uses of one K form one edit. -/
def split (keys : Finset K) :=
  keys.powerset.filter fun s => s.Nonempty

theorem split_exact (keys s : Finset K) :
    s ∈ split keys ↔ s ⊆ keys ∧ s.Nonempty := by
  simp [split]

theorem same_key (pick : Finset K) (key : A → K) (a b : A) (h : key a = key b) :
    key a ∈ pick ↔ key b ∈ pick := by rw [h]

/-- Each pool is for one distinct block. Do not test the partial result
    against a predicate that only holds on a complete repair. -/
def product : List (List A) → List (List A)
  | [] => [[]]
  | xs :: rest => xs.flatMap fun x => (product rest).map (x :: ·)

def batches (pools : List (List A)) (finalOK : List A → Bool) :=
  (product pools).filter finalOK

theorem product_exact (pools : List (List A)) (plan : List A) :
    plan ∈ product pools ↔ List.Forall₂ (fun p a => a ∈ p) pools plan := by
  induction pools generalizing plan with
  | nil => cases plan <;> simp [product]
  | cons xs tail ih =>
    cases plan <;> simp [product,List.mem_flatMap,ih]

theorem batch_exact (pools : List (List A)) (plan : List A) (finalOK : List A → Bool) :
    plan ∈ batches pools finalOK ↔
      List.Forall₂ (fun p a => a ∈ p) pools plan ∧ finalOK plan = true := by
  simp [batches,product_exact]

/-- The display cap is applied after screening inspected offers. -/
def ballot (xs : List A) (ok : A → Bool) := (xs.filter ok).take 8

theorem nonempty_iff (xs : List A) (ok : A → Bool) :
    ballot xs ok ≠ [] ↔ ∃ x ∈ xs, ok x = true := by
  simp [ballot,List.filter_eq_nil_iff]

def screen (fresh frame progress history joint clean : Bool) :=
  fresh && frame && progress && history && (!joint || clean)

theorem screen_iff (f b p h j c : Bool) :
    screen f b p h j c = true ↔
      f = true ∧ b = true ∧ p = true ∧ h = true ∧ (j = true → c = true) := by
  cases j <;> simp [screen,and_assoc]

/- An earlier retry can consume the budget or change the state from which
   a verified source extension was available. Do not displace that route
   or a queued local binding. No SQL result is assumed for either one. -/
def fallback (queued terminal : Bool) (extra : List A) :=
  if queued || terminal then [] else extra

theorem fallback_iff (queued terminal : Bool) (xs : List A) (a : A) :
    a ∈ fallback queued terminal xs ↔
    queued = false ∧ terminal = false ∧ a ∈ xs := by
  cases queued <;> cases terminal <;> simp [fallback]

theorem keeps_complete (xs : List A) (queued : Bool) :
    fallback queued true xs = [] := by simp [fallback]

def bit (n k : Nat) := n.testBit k

-- Small decision table for the Python adapter. The inputs are verdicts
-- on the materialized query, not promises about individual fragments.
#eval show IO Unit from do
  for n in List.range 64 do
    IO.println s!"screen {n} {screen (bit n 0) (bit n 1) (bit n 2) (bit n 3) (bit n 4) (bit n 5)}"
  for n in List.range 32 do
    IO.println s!"route {n} {eligible (bit n 0) [⟨bit n 1,bit n 2⟩,⟨bit n 3,bit n 4⟩]}"
  for n in List.range 4 do
    IO.println s!"fallback {n} {!(fallback (bit n 0) (bit n 1) [1]).isEmpty}"

open AbstractAC PostSQLFix.PlanRealization
variable {Q R L V : Type} [DecidableEq K] [DecidableEq Q]

/-- Assigning a single accepted state update to many local edits.
    The last check can depend on the ordered witness, never an isolated prefix. -/
theorem complete_plan (g : Generator K Q R) (s : Contract Q R L V)
    (c : LocalChecks Q R L) (q : Q) (U S : Finset K)
    (laws : RuleLaws s c) (cov : Covers s g q U) (deps : Justified s g q U)
    (finalOK : Final Q R) :
    S ∈ (joint g c q U [] finalOK).rows ↔
    S ⊆ U ∧ ∃ p, Matches g.op S p ∧ PlanSpec.Legal s q (PlanSpec.last q p) p ∧ finalOK p = true := by
  rw [joint_exact [] finalOK laws cov deps]
  simp [Feasible]

theorem examples :
    eligible true [⟨true,true⟩,⟨true,false⟩] = false ∧
    eligible true [⟨true,true⟩,⟨true,true⟩] = true ∧
    ({1} : Finset Nat) ∈ split {1,2} ∧
    batches [[1],[2],[3]] (fun p => p.length == 3) = [[1,2,3]] ∧
    batches [[1]] (fun p => p.length == 3) = [] ∧
    ballot (List.replicate 32 false ++ [true]) id = [true] := by decide

#check route_iff
#check reorder
#check split_exact
#check same_key
#check product_exact
#check batch_exact
#check nonempty_iff
#check screen_iff
#check fallback_iff
#check keeps_complete
#check complete_plan
#check examples
#print axioms route_iff
#print axioms reorder
#print axioms split_exact
#print axioms same_key
#print axioms product_exact
#print axioms batch_exact
#print axioms nonempty_iff
#print axioms screen_iff
#print axioms fallback_iff
#print axioms keeps_complete
#print axioms complete_plan
#print axioms examples
end FKPlanRecovery
