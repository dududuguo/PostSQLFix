import DerivedAcceptance

/- Connect real ordered contracts to the goal. Matching operator labels
   alone says nothing about how these operators change observations. -/
set_option autoImplicit false
namespace PostSQLFix.Derivation
open PlanRealization AbstractAC AbstractAC.PlanSpec
open AbstractWork.Comp (Step local_snoc last_snoc snoc_ind)
variable {K A Q R L V : Type} [DecidableEq K] [DecidableEq A]

/-- Only a one-rule obligation on the projected slots. Unobserved CQS
    components are still protected by the underlying frame. -/
def Implements (s : Contract Q R L V) (q : Q) (read : Q → Store K A)
    (can : Permit K A) (op : Edit K A → R) :=
  ∀ e, can e.1 e.2 = true → ∀ x y, AbstractWork.Comp.Step s q x ⟨op e,y⟩ →
    ∀ k, read y k = if k = e.1 then e.2 else read x k

variable {s : Contract Q R L V} {q t : Q} {read : Q → Store K A}
    {can : Permit K A} {op : Edit K A → R}
private theorem replay_effects (imp : Implements s q read can op)
    (target : Store K A) (w : PlanRealization.Trace (Edit K A) Q)
    (ok : Local s q (PlanRealization.script op w))
    (grants : ∀ e ∈ ids w, can e.1 e.2 = true ∧ target e.1 = e.2) (k : K) :
    read (last q (PlanRealization.script op w)) k =
      if (k,target k) ∈ ids w then target k else read q k := by
  induction w using snoc_ind with
  | h0 => simp [PlanRealization.script,ids,last]
  | hs w a ih =>
    obtain ⟨⟨i,v⟩,y⟩ := a
    have placed : PlanRealization.script op (w ++ [((i,v),y)]) = PlanRealization.script op w ++ [⟨op (i,v),y⟩] := by
      simp [PlanRealization.script]
    have index : ids (w ++ [((i,v),y)]) = insert (i,v) (ids w) := by
      ext; simp [ids]
    rw [placed,local_snoc] at ok
    rw [index] at grants
    have g := grants (i,v) (Finset.mem_insert_self ..)
    rw [placed,last_snoc,index]
    rw [show read y k = _ from imp (i,v) g.1 _ y ok.2 k]
    have prev := ih ok.1 fun e he => grants e (Finset.mem_insert_of_mem he)
    by_cases eq : k = i
    · subst k; simp [show target i = v from g.2]
    · simp [eq,prev]

theorem actual_effects (imp : Implements s q read can op)
    {p : Row K A} {g : Goal K A} {edits : Plan Q R}
    (candidate : p ∈ derive (read q) can g) (matched : Matches op p edits)
    (legal : Legal s q t edits) :
    Diff (read q) (read t) p ∧ Holds (read t) g := by
  obtain ⟨_,rights,post,d,holds⟩ := Derivation.sound candidate
  obtain ⟨w,uses,rfl⟩ := (label_iff _ _).mp matched
  have same : read t = post := by
    funext k
    rw [← legal.2.1,replay_effects imp post w legal.2.2.1]
    · rw [uses.2]
      split
      · rfl
      next h => by_contra ne; exact h ((d (k,post k)).mpr ⟨rfl,ne⟩)
    · rw [uses.2]
      exact fun e h => ⟨rights e h,((d e).mp h).1⟩
  rw [same]
  exact ⟨d,holds⟩

namespace MixedCase
open AbstractAC.Mixed
open Repairability.Cases (Key)
open PlanRealization.Cases (unique_step change)

theorem implements (x : Query) : Implements spec x model.read (model.can x) MixedCase.op := by
  rintro ⟨slot,b⟩ yes u v step k
  change b = true at yes
  subst b
  rw [unique_step x u v _ step]
  have eff := step.2.1
  cases slot <;> cases k <;> simp [model,MixedCase.op,change,spec] at eff ⊢ <;> grind

theorem corrected {x y : Query} {p : Row Key Bool} {edits : Plan Query Op}
    (plan : p ∈ candidates model x ()) (picked : Matches MixedCase.op p edits)
    (legal : Legal spec x y edits) : job.holds y () = true := by
  apply (aligned y () (by simp [job])).mpr
  exact (actual_effects (implements x) plan picked legal).2

end MixedCase

#check actual_effects
#print axioms actual_effects
#check MixedCase.implements
#print axioms MixedCase.implements
#check MixedCase.corrected
#print axioms MixedCase.corrected

end PostSQLFix.Derivation
