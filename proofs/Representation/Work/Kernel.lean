import Work.Joins
import Work.RunLocal
import Proofs
set_option autoImplicit false
namespace Bridge.Work.Kern
open PostSQLFix Bridge Bridge.Work

theorem analyzer : ∀ db g, A1 (env db g) (spec db g) := by
  intro db _g q v r han hmem hnb
  dsimp only [env, analyze] at han
  split at han
  · have hv : active db q = v := Option.some.inj han
    rw [← hv]
    exact (RunLoc.detection db q (key q r)).mpr ⟨r, hmem, hnb, rfl⟩
  · cases han

theorem checker : ∀ db g, P2 (env db g) (spec db g) := by
  intro db g q t L hpass
  have hchk := hpass.2.2
  dsimp only [env] at hchk
  rw [Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨hEq, hstrict⟩ := hchk
  refine ⟨(Jn.characterization db (g q) q t).mp hstrict, ?_⟩
  rw [hEq]
  exact Delta.editExact q t

theorem recognizes : ∀ db g, SearchComplete (env db g) (spec db g) := by
  intro db g q t _h hex
  obtain ⟨L, hne, hsub, hadm, hL⟩ := hex
  have hEq : L = edits q t := by
    ext r
    rw [hL r, Delta.editExact q t r]
  subst hEq
  refine ⟨edits q t, List.mem_cons_self, hne, hsub, ?_⟩
  dsimp only [env]
  rw [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨rfl, (Jn.characterization db (g q) q t).mpr hadm⟩

theorem exactGate : ∀ db g, GateExact (env db g) (spec db g) :=
  fun db g => PostSQLFix.Proofs.Final.gateExact_holds (env db g) (spec db g)

theorem safety : ∀ db g, Runtime1 (env db g) (spec db g) :=
  fun db g => PostSQLFix.Proofs.Final.runtime1_holds (env db g) (spec db g)

theorem halting : ∀ db g, Runtime2 (env db g) :=
  fun db g => PostSQLFix.Proofs.Final.runtime2_holds (env db g)

theorem unconditional : ∀ db g K c es d, WF (env db g) c.state →
    Execution (env db g) K c es d → Trace (env db g) (spec db g) K c es d := by
  intro db g K c es d hwf hex
  exact ((safety db g (checker db g)).2.1 K c es d hwf hex).1

theorem kernelProof : KernelTargets :=
  ⟨RunLoc.detection, Delta.editExact, Delta.eligible, Delta.nonempty, analyzer, checker,
   recognizes, exactGate, safety, halting, unconditional, RunLoc.originFree⟩

end Bridge.Work.Kern
