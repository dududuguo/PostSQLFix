import MixedRun
import AbstractWork.Mixed
import AbstractWork.Runtime
set_option autoImplicit false

namespace AbstractWork.MixedRunProof
open AC AbstractAC AbstractAC.Mixed

theorem mem_reports (x : Query) (f : Fault) : f ∈ reports x ↔ present x f := by
  obtain ⟨xj, xr, xe, xf⟩ := x
  cases xj <;> cases xe <;> cases f <;> simp [reports, present]

theorem paired_iff (x : Query) (a : Offer) :
    demo.paired x a = true ↔ demo.links x a := by
  show (a.retained.all ((reports x).filter (reports a.toQ).contains).contains &&
      ((reports x).filter (reports a.toQ).contains).all a.retained.contains) = true ↔
    ∀ f, f ∈ a.retained ↔ present x f ∧ present a.toQ f
  simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem, List.mem_filter,
    mem_reports]
  constructor
  · rintro ⟨h1, h2⟩ f
    exact ⟨h1 f, fun h => h2 f h⟩
  · intro h
    exact ⟨fun f hf => (h f).1 hf, fun f hf => (h f).2 hf⟩

theorem laws : AdapterLaws demo where
  entry := by
    show (!q.joined) = true ↔ q.joined = false
    decide
  domain := by
    intro x
    show (∃ xs, (if x.filter then some (reports x) else none) = some xs) ↔ x.filter = true
    cases x.filter <;> simp
  identity := by
    intro x xs f h
    change (if x.filter then some (reports x) else none) = some xs at h
    cases hx : x.filter
    · rw [hx] at h
      cases h
    · rw [hx] at h
      cases h
      exact mem_reports x f
  stamp := by
    intro s p a ⟨e1, _, _, e4, _⟩
    show (a.clock == p.spent && a.fromQ == p.here) = true ↔ s.here = a.fromQ ∧ s.spent = a.clock
    rw [e1, e4]
    simp only [Bool.and_eq_true, beq_iff_eq]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h2.symm, h1.symm⟩, fun ⟨h1, h2⟩ => ⟨h2.symm, h1.symm⟩⟩
  migration := fun x a _ _ => paired_iff x a
  execution := by
    intro s p _ ⟨e1, _⟩ _ _ _
    show ((text s.here == "typed") && p.here == t) = true ↔ s.here = t ∧ text s.here = "typed"
    rw [e1]
    by_cases h : s.here = t
    · simp [h, text]
    · simp [h, text]

theorem agrees (xs : List Offer) (sql : String) : agreesWithSpec xs sql ↔ batch xs = some sql :=
  (AbstractWork.exactAcceptance Query Offer Fault Op Loc Val demo
    AbstractWork.MixedProof.localLaws laws xs sql).symm

theorem targets : Mixed.RunTargets where
  instanceLaws := laws
  accepts := by
    simp only [agrees]
    exact ⟨by decide, by decide⟩
  noHiddenDamage := by
    simp only [agrees]
    exact ⟨by decide, by decide⟩
  atomicRetry := ⟨by decide, by decide⟩
  noTransfer := ⟨by decide, by decide⟩
  exactCharge := by decide
  rejectedCarry := by decide

end AbstractWork.MixedRunProof
