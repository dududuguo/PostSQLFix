import PathReplay
import PlanRealizationCases

/- A mixed-rule CQS instance. Names denote query shapes, not live SQL. -/
set_option autoImplicit false
namespace PostSQLFix.Repairability.Cases
open AbstractAC AbstractAC.Mixed AbstractAC.Mixed.Op
open AbstractWork.MixedProof (localLaws)
open PlanRealization.Cases (rules covers justified chain)

inductive Key where
  | source | binding | typing
  deriving DecidableEq, Repr

abbrev D := Domain Op Query Key Op Loc Val
def task (staged : Bool) (budget : Nat) (receipt : Observation) : D where
  root := q
  text x := if x = t then "typed" else if x = q then "raw" else
    if x = j then "joined" else if x = b then "bound" else "other"
  supported x := x.filter
  requirements _ := [.source, .binding, .typing]
  holds x
    | .source => x.joined
    | .binding => x.expr != .missing
    | .typing => x.expr == .typed
  observe text := if text = "typed" then receipt else .sqlError
  contract := spec
  authorized x := if staged then
      if !x.joined then {add} else if x.expr == .missing then {bind} else {Op.cast}
    else chain
  op _ := id
  transport x _ y := x.role == y.role
  k := 5
  limit := budget

variable (s : Bool) (n : Nat) (o : Observation)

def detector : Adapter (task s n o) where
  checks := checks
  report x := if x.filter then some (
    (if x.joined then [] else [.source,.source]) ++
    (match x.expr with
    | .missing => [.binding,.typing]
    | .bound => [.typing]
    | .typed => [])) else none

theorem faithful : Faithful (task s n o) (detector s n o) where
  domain := by intro x; cases h : x.filter <;> simp [detector,h,task]
  detects := by
    intro x xs f h
    rcases x with ⟨j',r',e,p⟩
    cases p <;> cases j' <;> cases e <;> simp [detector] at h <;> subst xs <;>
      cases f <;> simp [Violation,task]
  rules := localLaws

def gen : Search (task s n o) where
  needs x := if x = q then rules.needs else fun _ => ∅
  next _ := rules.next

theorem adequate : Adequate (task s n o) (gen s n o) where
  coverage x _ := covers x _
  ordering := by
    intro x _
    by_cases h : x = q
    · subst x
      simpa only [generator,gen,if_pos rfl,task,rules] using
        justified ((task s n o).authorized q)
    · intro _ _ _ hh
      simp [generator,gen,h] at hh

theorem correspondence (sql : String) :
    (sql ∈ outputs (task s n o) (detector s n o) (gen s n o) ↔ Repairable (task s n o) sql) ∧
    (Repairable (task s n o) sql ↔ ∃ xs, run (task s n o) (detector s n o) xs = some sql) :=
  closed_loop _ _ _ (faithful s n o) (adequate s n o) sql

abbrev solve := outputs (task s n o) (detector s n o) (gen s n o)
abbrev play := run (task s n o) (detector s n o)
def joint : Offer Op Query Op := ⟨q,0,chain,good,t⟩
def first : Offer Op Query Op := ⟨q,0,{add},added,j⟩
def second : Offer Op Query Op := ⟨j,1,{bind},bound,b⟩
def third : Offer Op Query Op := ⟨b,2,{Op.cast},typed,t⟩

set_option maxHeartbeats 1500000 in
theorem split_or_joint :
    solve false 1 .rows = {"typed"} ∧ solve true 2 .rows = ∅ ∧
    solve true 3 .empty = {"typed"} := by decide

theorem failed_sample :
    Repairable (task true 3 .rows) "typed" ∧ play true 3 .rows [first,third] = none := by
  constructor
  · exact ((correspondence true 3 .rows "typed").2).mpr ⟨[first,second,third], by decide⟩
  · decide

theorem receipt_required :
    play false 1 .rows [joint] = some "typed" ∧ play false 1 .empty [joint] = some "typed" ∧
    play false 1 .unavailable [joint] = none ∧ play false 1 .unchecked [joint] = none := by
  decide

theorem incomplete_menu :
    let d := task false 1 .rows
    let cut : Search d := { gen false 1 .rows with next := fun _ _ _ => ∅ }
    outputs d (detector false 1 .rows) cut = ∅ ∧ Repairable d "typed" := by
  constructor
  · decide
  · exact ((correspondence false 1 .rows "typed").2).mpr ⟨[joint],receipt_required.1⟩

#check faithful
#check adequate
#check correspondence
#check split_or_joint
#check failed_sample
#check receipt_required
#check incomplete_menu
#print axioms faithful
#print axioms adequate
#print axioms correspondence
#print axioms split_or_joint
#print axioms failed_sample
#print axioms receipt_required
#print axioms incomplete_menu

/-- The rejected premature cast costs one attempt but does not advance
    the committed revision. The last offer comes too late with cap 3. -/
theorem charged_retry :
    play true 4 .rows [third,first,second,third] = some "typed" ∧
    play true 3 .rows [third,first,second,third] = none ∧
    CanRepair (task true 3 .rows) := by
  exact ⟨by decide,by decide,"typed",failed_sample.1⟩

theorem budget_boundary :
    ¬ CanRepair (task true 2 .rows) ∧ CanRepair (task false 1 .rows) := by
  have ex := (Certificate.can_repair _ _ _ (faithful true 2 .rows) (adequate true 2 .rows)).1
  rw [ex]
  change ¬ (solve true 2 .rows).Nonempty ∧ _
  rw [split_or_joint.2.1]
  exact ⟨by simp, "typed", incomplete_menu.2⟩

#check charged_retry
#check budget_boundary
#print axioms charged_retry
#print axioms budget_boundary

end PostSQLFix.Repairability.Cases
