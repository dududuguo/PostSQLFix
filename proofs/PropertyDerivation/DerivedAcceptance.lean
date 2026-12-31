import DerivedPlans
import RepairabilityCases

/- A mixed end-to-end instance. The required shape is an in-scope,
   bound and typed expression. One failed obligation, three editable facts.
   The scheduler receives no hand-written precedence list. -/
set_option autoImplicit false
namespace PostSQLFix.Derivation.MixedCase
open AbstractAC AbstractAC.Mixed Repairability
open Repairability.Cases (Key)
open PlanRealization.Cases (change unique_step)
open AbstractWork.MixedProof (localLaws)

def valid : Goal Key Bool :=
  .both (.eq .source true) (.both (.eq .binding true) (.eq .typing true))

def model : Model Key Bool Query Unit where
  read x
    | .source => x.joined
    | .binding => x.expr != .missing
    | .typing => x.expr == .typed
  property _ _ := valid
  can _ _ b := b

def op : Edit Key Bool → Op
  | (.source,_) => .add
  | (.binding,_) => .bind
  | (.typing,_) => .cast

abbrev D := Domain (Edit Key Bool) Query Unit Op Loc Val

def job : D where
  root := q
  text := (Repairability.Cases.task false 1 .rows).text
  observe := (Repairability.Cases.task false 1 .rows).observe
  supported x := x.filter
  requirements _ := [()]
  holds x _ := x.joined && x.expr == .typed
  authorized := instances model (fun _ => [()])
  op _ := op
  contract := spec
  transport x _ y := x.role == y.role
  k := 5
  limit := 1

theorem aligned : Accurate model job := by
  intro x _ _
  cases h : x.expr <;> simp [job,model,valid,Holds,h]

def checker : Adapter job where
  checks := checks
  report x := if !x.filter then none else
    match x.expr with
    | .typed => if x.joined then some [] else some [()]
    | _ => some [(),()]

theorem faithful : Faithful job checker where
  domain := by
    intro x
    cases hf : x.filter <;> cases he : x.expr <;> cases hj : x.joined <;>
      simp [job,checker,hf,he,hj]
  detects := by
    intro x xs f h
    cases hf : x.filter <;> cases he : x.expr <;> cases hj : x.joined <;>
      simp [checker,hf,he,hj] at h <;> subst xs <;> simp [Violation,job,he,hj]
  rules := localLaws

def search : Search job where
  needs _ _ := ∅
  next _ x i := {change x (op i)}

theorem adequate : Adequate job search where
  coverage := by
    intro root _ i _ x y localStep
    exact Finset.mem_singleton.mpr (unique_step root x y (op i) localStep)
  ordering := by
    intro x _ _ _ _ member
    simp [generator,search] at member

def batch : Row Key Bool := {(.source,true),(.binding,true),(.typing,true)}
def offer : Offer (Edit Key Bool) Query Op := ⟨q,0,batch,good,t⟩

theorem generated :
    candidates model q () = {batch} ∧ job.authorized q = batch ∧
    job.authorized j = {(.binding,true),(.typing,true)} ∧
    job.authorized b = {(.typing,true)} ∧ job.authorized t = ∅ := by decide

set_option maxHeartbeats 1500000 in
theorem scheduled :
    PlanRealization.realize (generator job search q) checks q batch =
      {[((.source,true),j),((.binding,true),b),((.typing,true),t)]} := by decide

theorem publishes : Repairability.run job checker [offer] = some "typed" ∧
    Repairability.run job checker [{offer with selection := {(.source,true)},edits := added, target := j}] = none ∧
    Repairability.run job checker [{offer with edits := bound ++ added ++ typed}] = none ∧
    Repairability.run job checker [{offer with selection := {(.typing,true)}}] = none := by decide

theorem end_to_end (sql : String) :
    (sql ∈ outputs job checker search ↔ Repairable job sql) ∧
    (Repairable job sql ↔ ∃ ps, Repairability.run job checker ps = some sql) ∧
    (Repairable job sql ↔ Entry job ∧ ∃ ps es, Certificate.Checked job ps es sql) :=
  Certificate.full_loop job checker search faithful adequate sql

theorem explained_run {xs : List (Offer (Edit Key Bool) Query Op)} {sql}
    (win : Repairability.run job checker xs = some sql) :
    GoodOutput job sql ∧ ∃ ys, ys.Sublist xs ∧ Path job [] q ys sql ∧
      ∀ p ∈ ys, ∀ e ∈ p.selection, ∃ u, e ∈ u ∧
        Solution (model.read p.source) (model.can p.source) valid u := by
  obtain ⟨ok,_,ys,sub,path,_⟩ := Repairability.sound job checker faithful win
  refine ⟨ok,ys,sub,path,?_⟩
  intro p hp e he
  obtain ⟨_,_,_,rest⟩ := path_explained model job aligned path p hp e he
  exact rest

#check aligned
#print axioms aligned
#check faithful
#print axioms faithful
#check adequate
#print axioms adequate
#check generated
#print axioms generated
#check scheduled
#print axioms scheduled
#check publishes
#print axioms publishes
#check end_to_end
#print axioms end_to_end
#check explained_run
#print axioms explained_run

end PostSQLFix.Derivation.MixedCase
