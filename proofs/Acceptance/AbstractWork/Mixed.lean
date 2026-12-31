import Mixed
import AbstractWork.Comp
set_option autoImplicit false

namespace AbstractWork.MixedProof
open AC AbstractAC AbstractAC.PlanSpec AbstractAC.Check AbstractAC.Mixed AbstractWork.Comp

theorem separates : ∀ x y : Query, (∀ l, spec.read x l = spec.read y l) → x = y := by
  intro x y h
  obtain ⟨xj, xr, xe, xf⟩ := x
  obtain ⟨yj, yr, ye, yf⟩ := y
  have h1 := h .source
  have h2 := h .owner
  have h3 := h .value
  have h4 := h .predicate
  simp only [spec, Mixed.read, Sum.inl.injEq, Sum.inr.injEq] at h1 h2 h3 h4
  subst h1 h2 h3 h4
  rfl

theorem diff : ∀ x y l, l ∈ checks.changes x y ↔ spec.read x l ≠ spec.read y l := by
  intro x y l
  cases l <;> simp only [checks, spec, Mixed.read, List.mem_append] <;>
    by_cases e1 : x.joined = y.joined <;> by_cases e2 : x.role = y.role <;>
    by_cases e3 : x.expr = y.expr <;> by_cases e4 : x.filter = y.filter <;>
    simp [e1, e2, e3, e4]

theorem menu : ∀ q r, checks.granted q r = true ↔ spec.grant q r := by
  intro x r
  cases r <;> cases hx : x.joined <;> simp [checks, spec, hx]

theorem mask : ∀ q r l, checks.writes q r l = true ↔ spec.writable q r l := by
  intro x r l
  cases r <;> cases l <;> simp [checks, spec]

theorem action : ∀ x r y, checks.applyOK x r y = true ↔ spec.effect x r y := by
  intro x r y
  cases r <;> simp [checks, spec, and_assoc]

theorem post : ∀ x r y, checks.holds x r y = true ↔ spec.keep x r y := by
  intro x r y
  cases r <;> simp only [checks, spec, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] <;> try simp
  exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨c, a, b⟩, fun ⟨c, a, b⟩ => ⟨⟨a, b⟩, c⟩⟩

theorem localLaws : RuleLaws spec checks :=
  ⟨separates, diff, menu, mask, action, post⟩

theorem step_iff (x : Query) (a : Atom Query Op) :
    Step spec q x a ↔ (checks.granted q a.op && checks.applyOK x a.op a.after &&
      (checks.changes x a.after).all (checks.writes q a.op) && checks.holds x a.op a.after) = true := by
  simp only [Step, Bool.and_eq_true, List.all_eq_true, menu, action, mask, post, diff]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    exact ⟨h1, h2, h3, h4⟩

theorem legal_iff' (x y : Query) (p : Script) : Legal spec x y p ↔ plan checks x y p = true :=
  (exact_plan localLaws x y p).symm

theorem local_nil' : Local spec q [] := by
  intro front a rest e
  simp at e

theorem temporaryLocal : Local spec q (added ++ bound ++ repairedClash) := by
  show Local spec q ([] ++ [⟨.add,j⟩] ++ [⟨.bind,b⟩] ++ [⟨.redirect,r⟩] ++ [⟨.redirect,b⟩])
  rw [local_snoc, local_snoc, local_snoc, local_snoc]
  refine ⟨⟨⟨⟨local_nil', ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;> rw [step_iff] <;> decide

theorem targets : Mixed.Targets where
  localLaws := localLaws
  dependent := ⟨by decide, by decide⟩
  sharedSlot := by
    simp only [legal_iff']
    exact ⟨by decide, by decide, by decide⟩
  compositeFailure := by
    simp only [legal_iff']
    exact ⟨by decide, by decide, by decide⟩
  temporaryLoss := ⟨temporaryLocal, by decide⟩
  hidden := ⟨by decide, by decide, by decide⟩
  mint := by
    simp only [legal_iff']
    exact ⟨by decide, by decide⟩
  missingDiff := by
    simp only [legal_iff']
    exact ⟨by decide, by decide⟩
  unionMutant := by
    simp only [legal_iff']
    exact ⟨by decide, by decide⟩
  postMutant := by decide
  menuMutant := by decide

end AbstractWork.MixedProof
