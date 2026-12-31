import Work.Representation
import Work.Local
set_option autoImplicit false
namespace Bridge.Work.Leg
open PostSQLFix Bridge Bridge.Work

theorem consistent : ∀ q t, uniform (pairs q t) = true ↔ Uniform q t := by
  intro q t
  rw [Loc.uniformIff, Uniform]
  constructor
  · intro h a b c hab hac
    exact h (a, b) ((Rep.positions q t a b).mpr hab) (a, c) ((Rep.positions q t a c).mpr hac) rfl
  · rintro h ⟨a, b⟩ hab ⟨a', c⟩ hac h1
    dsimp only at h1
    subst h1
    exact h a b c ((Rep.positions q t a b).mp hab) ((Rep.positions q t a c).mp hac)

theorem correspondence : ∀ gs q t, current gs q t = true ↔ Legacy gs q t := by
  intro gs q t
  unfold current Legacy
  simp only [Bool.and_eq_true, beq_iff_eq, Rep.shapeExact, Loc.counterExact, consistent,
    List.all_eq_true, Prod.forall, Rep.positions, Loc.grantExact]
  tauto

theorem current_shape : ∀ gs q t, current gs q t = true → Shape q t := by
  intro gs q t h
  exact ((correspondence gs q t).mp h).1

theorem current_uniform : ∀ gs q t, current gs q t = true → Uniform q t := by
  intro gs q t h
  exact ((correspondence gs q t).mp h).2.1

theorem current_authorized : ∀ gs q t, current gs q t = true →
    ∀ r s, Occurs q t r s → Authorized gs r s := by
  intro gs q t h
  exact ((correspondence gs q t).mp h).2.2.1

theorem protectedSite : ∀ gs q t r s, current gs q t = true →
    Occurs q t r s → grant gs r = none → r = s := by
  intro gs q t r s hcur hocc hnone
  have hauth := current_authorized gs q t hcur r s hocc
  exact Loc.noPermission gs r s hnone ((Loc.grantExact gs r s).mpr hauth)

theorem noErasure : ∀ gs q t, current gs q t = true → gs = [] → q = t := by
  intro gs q t hcur hgs
  subst hgs
  have hsh := current_shape [] q t hcur
  have hlen := Rep.lengths q t hsh
  apply Rep.reconstruct q t hsh
  apply List.ext_getElem?
  intro i
  by_cases hi : i < (refs q).length
  · obtain ⟨r, s, hr, hs⟩ := Rep.occurs_lt q t hsh i hi
    have hocc : Occurs q t r s := ⟨i, hr, hs⟩
    have hnone : grant [] r = none := rfl
    have hrs : r = s := protectedSite [] q t r s hcur hocc hnone
    rw [hr, hs, hrs]
  · have hq : (refs q)[i]? = none := List.getElem?_eq_none_iff.mpr (Nat.le_of_not_lt hi)
    have ht : (refs t)[i]? = none := List.getElem?_eq_none_iff.mpr (hlen ▸ Nat.le_of_not_lt hi)
    rw [hq, ht]

theorem sameTarget : ∀ db gs q t r u a b, wellFormed db q → current gs q t = true →
    key q r = key q u → Occurs q t r a → Occurs q t u b → a = b := by
  intro db gs q t r u a b hwf hcur hkey hra hub
  have hru : r = u := Rep.keyInjective db q hwf r u hkey
  subst hru
  exact current_uniform gs q t hcur r a b hra hub

theorem legacyProof : LegacyTargets :=
  ⟨Loc.grantExact, Loc.noPermission, Loc.lastWriter, consistent, Loc.counterExact,
   correspondence, protectedSite, noErasure, sameTarget⟩

end Bridge.Work.Leg
