import AbstractWork.BindAdapter
set_option autoImplicit false

namespace AbstractWork.Bind
open AbstractAC AbstractAC.FirstBinding P0 P0.Spec

theorem observe_eq (d : AC.SQL.Driver) (r : Request) (z : Result)
    (h1 : d.parse d.original = some r.origin)
    (h2 : d.parse (Text.textFor d r.point.tip) = some r.point.tip)
    (h3 : d.observe (Text.call d r) = some ⟨Text.call d r, z⟩) :
    Text.observe d r = some ⟨r, z⟩ := by
  unfold Text.observe
  simp only [Text.call] at h3 ⊢
  simp [h1, h2, h3]

theorem root_of (d : AC.SQL.Driver) {q : Query} (h : d.parse d.original = some q) :
    Text.root d = q := by
  simp [Text.root, h]

theorem entry (d : AC.SQL.Driver) : (binding d).failed = true ↔ (binding d).originalError := by
  show ((fetch (Text.context d) (start (Text.context d)).point).map Receipt.result ==
      some Result.sql) = true ↔ AC.SQL.initial d
  rw [beq_iff_eq, Option.map_eq_some_iff]
  have hcall : Text.call d (request (Text.context d) (start (Text.context d)).point) =
      ⟨⟨d.session,d.executor,d.snapshot,Text.root d,⟨Text.root d,[],0,0,0⟩⟩,d.original,
        d.original⟩ := by
    show (⟨_, d.original, Text.textFor d (Text.root d)⟩ : Text.Call) = _
    rw [P0.Work.textFor_root]
    rfl
  constructor
  · rintro ⟨r, hf, hr⟩
    obtain ⟨ho, _⟩ := (P0.Work.fetch_iff _ _ _).1 hf
    obtain ⟨h1, _, h3⟩ := P0.Work.observe_some ho
    refine ⟨Text.root d, h1, ?_⟩
    rw [hcall, hr] at h3
    exact h3
  · rintro ⟨q, hq, ho⟩
    have hroot := root_of d hq
    refine ⟨⟨request (Text.context d) (start (Text.context d)).point, .sql⟩,
      (P0.Work.fetch_iff _ _ _).2 ⟨observe_eq d _ _ ?_ ?_ ?_, rfl⟩, rfl⟩
    · show d.parse d.original = some (Text.root d)
      rw [hroot, hq]
    · show d.parse (Text.textFor d (Text.root d)) = some (Text.root d)
      rw [P0.Work.textFor_root, hroot, hq]
    · rw [hcall, hroot]
      exact ho

theorem execution (d : AC.SQL.Driver) : ∀ s p, (binding d).originalError →
    encodes (binding d) s p → (binding d).valid s.here → s.here ≠ (binding d).job.root →
    (binding d).job.text s.here ≠ (binding d).job.original →
    ((binding d).observed p ((binding d).job.text s.here) = true ↔
      (binding d).receipt s ((binding d).job.text s.here)) := by
  intro s p hi he _ hne _
  obtain ⟨q0, hq0, _⟩ := hi
  have hroot := root_of d hq0
  have e1 : p.here = s.here := he.1
  have ht : Text.textFor d s.here = d.printSQL s.here := if_neg hne
  let R := request (Text.context d) (AC.SQL.cursor p)
  have hR : R.point.tip = s.here := e1
  have hcall : Text.call d R = ⟨R, d.original, d.printSQL s.here⟩ := by
    show (⟨R, d.original, Text.textFor d R.point.tip⟩ : Text.Call) = _
    rw [hR, ht]
  have hor : d.parse d.original = some R.origin := by
    show d.parse d.original = some (Text.root d)
    rw [hroot, hq0]
  show ((d.printSQL s.here == Text.textFor d p.here) &&
      match fetch (Text.context d) (AC.SQL.cursor p) with
      | some r => success r.result
      | none => false) = true ↔ AC.SQL.observed d s (d.printSQL s.here)
  unfold AC.SQL.observed
  simp only [stamp_iff d he, exists_eq_left]
  rw [e1, ht, beq_self_eq_true, Bool.true_and]
  cases hf : fetch (Text.context d) (AC.SQL.cursor p) with
  | none =>
    simp only [Bool.false_eq_true, false_iff]
    rintro ⟨hp, ho⟩
    have key : ∀ z, d.observe ⟨R, d.original, d.printSQL s.here⟩ =
        some ⟨⟨R, d.original, d.printSQL s.here⟩, z⟩ → False := by
      intro z hz
      have := observe_eq d R z hor (by rw [hR, ht]; exact hp) (by rw [hcall]; exact hz)
      have := (P0.Work.fetch_iff (Text.context d) (AC.SQL.cursor p) ⟨R, z⟩).2 ⟨this, rfl⟩
      rw [hf] at this
      cases this
    rcases ho with ho | ho
    · exact key _ ho
    · exact key _ ho
  | some r =>
    obtain ⟨ho, hrq⟩ := (P0.Work.fetch_iff _ _ _).1 hf
    obtain ⟨_, h2, h3⟩ := P0.Work.observe_some ho
    rw [hcall] at h3
    have hp : d.parse (d.printSQL s.here) = some s.here := by
      have := h2
      rw [hR, ht] at this
      exact this
    simp only [hp, true_and]
    rw [P0.Work.success_iff]
    constructor
    · rintro (h | h)
      · rw [h] at h3
        exact Or.inl h3
      · rw [h] at h3
        exact Or.inr h3
    · rintro (h | h)
      · rw [h3] at h
        simp only [Option.some.injEq, Text.Reply.mk.injEq] at h
        exact Or.inl h.2
      · rw [h3] at h
        simp only [Option.some.injEq, Text.Reply.mk.injEq] at h
        exact Or.inr h.2

theorem adapter (d : AC.SQL.Driver) : AdapterLaws (binding d) where
  entry := entry d
  domain := domain d
  identity := identity d
  stamp := stamp d
  migration := migration d
  execution := execution d

end AbstractWork.Bind
