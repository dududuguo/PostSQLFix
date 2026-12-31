import Binding
import Proofs.Gate
import Proofs.Run
import Proofs.Safety
import Proofs.ReplayProof
import Proofs.K2aProof
import Proofs.Binding.Detect
import Proofs.Binding.Repair
import Proofs.Binding.Example
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace PostSQLFix.Binding.Proofs
open PostSQLFix PostSQLFix.Binding

theorem p2 : P2 environment specification := by
  intro q t L hpass
  have hcheck := hpass.2.2
  simp only [environment, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hcheck
  rcases hcheck with ⟨e, he, rfl, rfl⟩
  exact (r2 q e ((candidates q e).mp he)).1

theorem searchComplete : SearchComplete environment specification := by
  intro q t h ⟨L, _, _, hrel⟩
  have ⟨e, hL, happ, _⟩ := hrel
  subst hL
  have ht : t = applyEdit q e := applyEdit_of_planRel hrel
  have he : e ∈ choices q := (candidates q e).mpr happ
  have hmem : ({e} : Finset Edit) ∈ plans q := List.mem_map.mpr ⟨e, he, rfl⟩
  refine ⟨{e}, ?_, Finset.singleton_nonempty e, ?_, ?_⟩
  · cases h
    · exact hmem
    · exact List.mem_reverse.mpr hmem
  · exact Finset.singleton_subset_iff.mpr (List.mem_toFinset.mpr he)
  · simp only [environment, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
    exact ⟨e, he, rfl, ht.symm⟩

theorem fragment : Fragment :=
  ⟨a1, p2,
    PostSQLFix.Proofs.acceptedDecrease environment,
    PostSQLFix.Proofs.runtime1 environment specification,
    PostSQLFix.Proofs.runtime1Frame environment specification slots,
    PostSQLFix.Proofs.runtime2 environment,
    frame,
    readExt,
    ⟨original, repaired, overreach, false, .threshold, examplePair⟩,
    PostSQLFix.Proofs.k1a environment specification,
    PostSQLFix.Proofs.k1b environment specification,
    PostSQLFix.Proofs.k1c environment,
    PostSQLFix.Proofs.k2a environment,
    PostSQLFix.Proofs.k2b environment,
    PostSQLFix.Proofs.exactReplay environment,
    PostSQLFix.Proofs.t1 environment specification,
    PostSQLFix.Proofs.t2 environment specification,
    PostSQLFix.Proofs.t3 environment specification,
    PostSQLFix.Proofs.t4 environment specification slots⟩

theorem paper : Paper :=
  ⟨fragment, searchComplete,
    PostSQLFix.Proofs.gateExact environment specification,
    identityAdequate,
    PostSQLFix.Proofs.entityInterval environment specification faults⟩

theorem cleanBindings : CleanBindings := by
  intro K q P z hz htag i
  exact PostSQLFix.Proofs.k1b environment specification K q (violations q) P z
    p2 a1 rfl hz htag i trivial

theorem acceptance : Acceptance :=
  ⟨⟨r1, detection, candidates, r2, frame, readExt, examplePair,
      a1, p2, searchComplete, identityAdequate⟩,
    paper, cleanBindings⟩

end PostSQLFix.Binding.Proofs
