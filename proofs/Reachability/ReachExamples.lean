import Reachability
import RepairabilityCases
set_option autoImplicit false
namespace PostSQLFix.Repairability.Reach.Examples
open AbstractAC AbstractAC.Mixed AbstractAC.Mixed.Op Cases
open PlanRealization.Cases (rules covers justified chain)
open AbstractWork.MixedProof (legal_iff')
open PlanRealization (Matches)

/-- The original diagnostic licenses a complete plan. Adding a source alone
    removes the grant. The second system retains the grant in the new state.
    Both have budget for three ordinary single-step actions. -/
def job (retain : Bool) : D :=
  { task false 3 .rows with authorized := fun x => if retain || x == q then chain else ∅ }

def det (r : Bool) : Adapter (job r) :=
  ⟨(detector false 3 .rows).report, checks⟩
def menu (r : Bool) : Search (job r) :=
  ⟨(gen false 3 .rows).needs,rulesNext⟩
where rulesNext (_ : Query) := rules.next

theorem laws (r : Bool) : Faithful (job r) (det r) :=
  ⟨(faithful false 3 .rows).domain, (faithful false 3 .rows).detects,
    (faithful false 3 .rows).rules⟩

theorem adequate_menu (r : Bool) : Adequate (job r) (menu r) where
  coverage x _ := covers x _
  ordering := by
    intro x _
    by_cases h : x = q
    · subst x
      simpa only [generator,menu,gen,if_pos rfl,job,task,rules,menu.rulesNext] using
        justified ((job r).authorized q)
    · intro _ _ _ hh
      simp [generator,menu,gen,h] at hh

theorem initial (r : Bool) : Edge (job r) [] q first := by
  refine ⟨⟨rfl,rfl⟩,rfl,(legal_iff' q j added).mpr (by decide),⟨?_,?_,rfl⟩,?_,?_⟩
  · cases r <;> decide
  · unfold Matches; cases r <;> decide
  · cases r <;> decide
  · simp [Continuous]

theorem together (r : Bool) : Via (job r) [] q 3 joint := by
  refine ⟨[],_,by decide,Path.last ?_ ?_⟩
  · refine ⟨⟨rfl,rfl⟩,rfl,(legal_iff' q t good).mpr (by decide),⟨?_,?_,rfl⟩,?_,?_⟩
    · cases r <;> decide
    · unfold Matches; cases r <;> decide
    · cases r <;> decide
    · simp [Continuous]
  · unfold Final; cases r <;> decide

theorem loses_grant : Edge (job false) [] q first ∧ ¬Via (job false) [] q 3 first ∧
    Via (job false) [] q 3 joint := by
  have e := initial false
  have win := together false
  have claim := lost_sound (job false) _ _ (laws false) (adequate_menu false)
    (tracks_initial _) e (by decide) (n := 2) (by decide) win
  exact ⟨e,claim.1,win⟩

theorem still_live : Via (job true) [] q 3 first := by
  apply (after_choice ..).mpr
  have tr := tracks_step (job true) (tracks_initial _) ((disjoint_iff (job true)
    (tracks_initial _)).mpr (initial true).2.2.2.2.2)
  exact ⟨initial true,Or.inr ⟨by decide,(suffix_exact (job true) _ _
    (laws true) (adequate_menu true) (initial true).2.1 tr 2).mp ⟨"typed",by decide⟩⟩⟩

#check laws
#print axioms laws
#check adequate_menu
#print axioms adequate_menu
#check initial
#print axioms initial
#check together
#print axioms together
#check loses_grant
#print axioms loses_grant
#check still_live
#print axioms still_live

end PostSQLFix.Repairability.Reach.Examples
