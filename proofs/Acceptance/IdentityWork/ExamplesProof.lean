import IdentityWork.PublicationProof
import Examples
set_option autoImplicit false
namespace P0.Work
open Spec Eval P0.Examples

theorem same_of {db : Catalog} {q t : Query} {x y : Site} (f : Fault)
    (h : (x ∈ sites q ∧ broken db q x = some f) ∧ y ∈ sites t ∧ broken db t y = some f) :
    SameFault db q x t y := ⟨f,(at_iff _ _ _ _).2 h.1,(at_iff _ _ _ _).2 h.2⟩

theorem examples : Examples.Targets where
  physicalCollision := by decide +kernel
  distinct := by
    rintro ⟨f,h1,h2⟩
    have e := ((at_iff _ _ _ _).1 h1).2.trans ((at_iff _ _ _ _).1 h2).2.symm
    exact absurd e (by decide +kernel)
  retained := same_of acct (by decide +kernel)
  correlated := by decide +kernel
  wrongPair := by decide +kernel
  mergeControl := by decide +kernel
  noExtraTable := ⟨same_of acct (by decide +kernel),by decide +kernel⟩
  noRoleSwap := by decide +kernel
  noClauseChange := by decide +kernel
  omitted := by decide +kernel
  meaningful := by decide +kernel
  moves := ⟨same_of acct (by decide +kernel),same_of acct (by decide +kernel)⟩
  thirdScope := by decide +kernel
  charge := by decide +kernel
  terminal := by decide +kernel
  budget := by decide +kernel
  textAccepted := by decide +kernel
  textRejected := by decide +kernel
end P0.Work
