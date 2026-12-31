import Binding
import Proofs.Safety
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace PostSQLFix.Binding.Proofs
open PostSQLFix PostSQLFix.Binding

private def origRef : Ref := ⟨some .floor, "name"⟩
private def origViolations : Finset Key := {Key.unbound origRef}
private def repairEdit : Edit := ⟨origRef, .building⟩
private def repairPlan : Finset Edit := {repairEdit}

private lemma violations_original : violations original = origViolations := by
  decide

private lemma violations_repaired : violations repaired = ∅ := by
  decide

private lemma violations_overreach : violations overreach = ∅ := by
  decide

private lemma choices_original : choices original = [repairEdit] := by
  decide

private lemma plans_original : plans original = [repairPlan] := by
  decide

private lemma planCheck_repaired :
    environment.planCheck original repaired repairPlan = true := by
  decide

private lemma planCheck_overreach :
    environment.planCheck original overreach repairPlan = false := by
  decide

private lemma not_bound_origRef : ¬ Bound origRef := by
  rintro ⟨r, ⟨hrq, hre⟩, _⟩
  cases r with
  | floor =>
    rcases hre with h | h | h <;> exact absurd h (by decide)
  | building =>
    rcases hrq with h | h <;> exact absurd h (by decide)

private lemma not_written_threshold (q : Query) (M : Finset Edit) :
    ¬ Written slots q M .threshold := by
  rintro ⟨_, _, _, i, h, _, _⟩
  cases h

private lemma gate_overreach :
    gate environment ⟨original, origViolations, ∅⟩ (.candidate overreach false) =
      .reject .noPlan := by
  have hcard : origViolations.card = 1 := by decide
  have han : environment.analyze overreach = some ∅ := congrArg some violations_overreach
  have henum : environment.enumerate original overreach false = [repairPlan] := by
    simp [environment, plans_original]
  simp [gate, han, hcard, henum, planCheck_overreach]

private lemma run_overreach :
    run environment 1 original (fun _ _ => .candidate overreach false) =
      some ⟨⟨(init original origViolations).state, 1⟩, .exhausted,
        [⟨.candidate overreach false, .reject .noPlan⟩]⟩ := by
  have hcard : origViolations.card = 1 := by decide
  have han : environment.analyze original = some origViolations :=
    congrArg some violations_original
  simp [run, han, hcard, drive, init, advance, gate_overreach, recordedNext]

theorem examplePair : ExamplePair := by
  refine ⟨origViolations, repairPlan, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact congrArg some violations_original
  · exact Finset.singleton_nonempty _
  · exact ⟨.first, trivial, not_bound_origRef⟩
  · exact congrArg some violations_repaired
  · exact congrArg some violations_overreach
  · simp [environment, plans_original]
  · refine ⟨Finset.singleton_nonempty _, ?_, planCheck_repaired⟩
    simp [environment, choices_original, repairPlan]
  · exact not_written_threshold original repairPlan
  · decide
  · intro i hi
    cases i with
    | ref s => cases s <;> rfl
    | threshold => exact absurd rfl hi
  · simp [environment, plans_original]
  · exact planCheck_overreach
  · intro M _ _
    exact not_written_threshold original M
  · have h_orig : environment.analyze original = some origViolations :=
      congrArg some violations_original
    have h_rep : environment.analyze repaired = some ∅ :=
      congrArg some violations_repaired
    have h_enum : repairPlan ∈ environment.enumerate original repaired false := by
      simp [environment, plans_original]
    have h_pass : Pass environment original repaired repairPlan :=
      ⟨Finset.singleton_nonempty _, by simp [environment, choices_original, repairPlan],
        planCheck_repaired⟩
    obtain ⟨z, hrun, hlen, htag, hlast⟩ :=
      PostSQLFix.Proofs.k1c environment 1 original origViolations
        (fun _ _ => .candidate repaired false) repaired false repairPlan
        Nat.zero_lt_one h_orig (Finset.singleton_nonempty _) rfl h_rep h_enum h_pass
    exact ⟨z, hrun, htag, by rw [hlast], hlen⟩
  · exact ⟨⟨⟨(init original origViolations).state, 1⟩, .exhausted,
        [⟨.candidate overreach false, .reject .noPlan⟩]⟩,
      run_overreach, rfl, rfl, rfl⟩

end PostSQLFix.Binding.Proofs
