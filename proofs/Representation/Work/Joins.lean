import Work.Legacy
import Work.Delta
set_option autoImplicit false
namespace Bridge.Work.Jn
open PostSQLFix Bridge Bridge.Work

theorem characterization : ∀ db gs q t, strict db gs q t = true ↔ Admissible db gs q t := by
  intro db gs q t
  constructor
  · intro h
    have hleg : Legacy gs q t := (Leg.correspondence gs q t).mp (Delta.strict_current db gs q t h)
    have hwf : wellFormed db q = true := (Delta.strict_wellFormed db gs q t h).1
    have ⟨hscq, hsct⟩ := Delta.strict_inScope db gs q t h
    have hjrel : JoinRel q t :=
      (Delta.graphExact q t hleg.1).mp (Delta.strict_joinsOK db gs q t h)
    refine ⟨hleg, hwf, (Rep.prefixExact q).mp hscq, (Rep.prefixExact t).mp hsct, hjrel, ?_⟩
    intro r s hocc hne
    rcases Delta.strict_pairs db gs q t h r s hocc with rfl | hbd
    · exact absurd rfl hne
    · exact hbd
  · rintro ⟨hleg, hwf, hvq, hvt, hjrel, hpairs⟩
    simp only [strict, Bool.and_eq_true]
    refine ⟨⟨⟨⟨⟨(Leg.correspondence gs q t).mpr hleg, hwf⟩,
      (Rep.prefixExact q).mpr hvq⟩, (Rep.prefixExact t).mpr hvt⟩, ?_⟩,
      (Delta.graphExact q t hleg.1).mpr hjrel⟩
    rw [List.all_eq_true]
    rintro ⟨r, s⟩ hmem
    have hocc : Occurs q t r s := (Rep.positions q t r s).mp hmem
    simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, Bool.not_eq_true']
    by_cases hrs : r = s
    · exact Or.inl hrs
    · obtain ⟨hnb, hbs⟩ := hpairs r s hocc hrs
      refine Or.inr ⟨?_, (Rep.bound db (sources q) s).mpr hbs⟩
      cases hbr : binds db (sources q) r with
      | false => rfl
      | true => exact absurd ((Rep.bound db (sources q) r).mp hbr) hnb

theorem refines : ∀ db gs q t, strict db gs q t = true → current gs q t = true :=
  Delta.strict_current

theorem connects : ∀ db gs q t (i k : Nat) j l e f a b,
    strict db gs q t = true → q.joins[i]? = some j → t.joins[i]? = some l →
    j.terms[k]? = some e → l.terms[k]? = some f →
    Visible (scopeAt q i) a → Visible (scopeAt q i) b → Connects e a b → Connects f a b := by
  intro db gs q t i k j l e f a b hstrict hqi hti hjk hlk hva hvb ⟨hlhs, hrhs, hne⟩
  have hsh : Shape q t := Delta.strict_shape db gs q t hstrict
  have hjrel : JoinRel q t :=
    (Delta.graphExact q t hsh).mp (Delta.strict_joinsOK db gs q t hstrict)
  have hedge : EdgeRel (scopeAt q i) j.src.role e f :=
    (hjrel.2 i j l hqi hti).2 k e f hjk hlk
  have hlink : link (scopeAt q i) j.src.role e f = true :=
    (Loc.edgeExact (scopeAt q i) j.src.role e f).mpr hedge
  have hvl : Visible (scopeAt q i) e.lhs.role := by rw [hlhs]; exact hva
  have hvr : Visible (scopeAt q i) e.rhs.role := by rw [hrhs]; exact hvb
  have ⟨hfl, hfr⟩ := Loc.unchangedVisible (scopeAt q i) j.src.role e f hlink hvl hvr
  exact ⟨hfl.trans hlhs, hfr.trans hrhs, hne⟩

theorem joinProof : JoinTargets :=
  ⟨Loc.edgeExact, Delta.graphExact, characterization, refines, Loc.unchangedVisible,
   connects, Loc.noCollapse, Loc.noFuture, Loc.stillJoins, Delta.validSlotsFixed,
   Delta.destination, Delta.noNewFaults, Delta.noOpOrDecrease⟩

end Bridge.Work.Jn
