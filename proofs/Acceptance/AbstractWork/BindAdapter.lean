import AbstractWork.BindRules
set_option autoImplicit false

namespace AbstractWork.Bind
open AbstractAC AbstractAC.FirstBinding P0 P0.Spec

/-- The fault list reported by the SQL services for a supported query. -/
def faults (db : Catalog) (q : Query) : List Fault := (sites q).filterMap (Eval.broken db q)

theorem mem_faults (db : Catalog) (q : Query) (f : Fault) : f ∈ faults db q ↔ Present db q f := by
  rw [← P0.Work.mem_active]
  exact (P0.Work.mem_eraseDups _ f).symm

theorem active_eq (db : Catalog) (q : Query) : Eval.active db q = (faults db q).eraseDups := rfl

section
variable (d : AC.SQL.Driver)

theorem analyze_eq (q : Query) : (binding d).analyze q =
    if Eval.supported d.db q then some (faults d.db q) else none := rfl

theorem analyze_some {q : Query} {xs : List Fault} (h : (binding d).analyze q = some xs) :
    Supported d.db q ∧ xs = faults d.db q := by
  rw [analyze_eq] at h
  cases hs : Eval.supported d.db q
  · rw [hs] at h
    cases h
  · rw [hs] at h
    cases h
    exact ⟨(P0.Work.supported_iff _ _).1 hs, rfl⟩

theorem analyze_of {q : Query} (h : Supported d.db q) :
    (binding d).analyze q = some (faults d.db q) := by
  rw [analyze_eq, (P0.Work.supported_iff _ _).2 h]
  rfl

theorem domain : ∀ q, (∃ xs, (binding d).analyze q = some xs) ↔ (binding d).valid q := by
  intro q
  constructor
  · rintro ⟨xs, h⟩
    exact (analyze_some d h).1
  · intro h
    exact ⟨_, analyze_of d h⟩

theorem identity : ∀ q xs f, (binding d).analyze q = some xs → (f ∈ xs ↔ (binding d).fault q f) := by
  intro q xs f h
  obtain ⟨_, rfl⟩ := analyze_some d h
  exact mem_faults d.db q f
end

/-! ### Retired history -/

theorem labels_eq {α β : Type} (g : α → β) : ∀ (xs : List α) (ls : List β),
    ls.length = xs.length → (∀ x z, (x,z) ∈ xs.zip ls → z = g x) → ls = xs.map g
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | x :: xs, z :: ls, hl, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
    rw [List.map_cons, h x z (by simp), labels_eq g xs ls hl (fun a b hm => h a b (by simp [hm]))]

theorem zip_map_self {α β : Type} (g : α → β) {x : α} {z : β} : ∀ xs : List α,
    (x,z) ∈ xs.zip (xs.map g) → z = g x ∧ x ∈ xs
  | [], h => by simp at h
  | a :: xs, h => by
    simp only [List.map_cons, List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | h
    · exact ⟨rfl, List.mem_cons_self⟩
    · obtain ⟨h1, h2⟩ := zip_map_self g xs h
      exact ⟨h1, List.mem_cons_of_mem _ h2⟩

theorem ordered_iff (db : Catalog) (q : Query) (xs : List Fault) :
    AC.SQL.ordered db q xs ↔ xs = (faults db q).eraseDups := by
  constructor
  · rintro ⟨ls, hl, hz, rfl⟩
    have : ls = (sites q).map (Eval.broken db q) := by
      apply labels_eq _ _ _ hl
      intro x z hm
      have hx := (List.of_mem_zip hm).1
      cases z with
      | none =>
        cases hb : Eval.broken db q x with
        | none => rfl
        | some f =>
          have := (hz x none hm f).2 ((P0.Work.at_iff db q x f).2 ⟨hx, hb⟩)
          cases this
      | some f =>
        have := (P0.Work.at_iff db q x f).1 ((hz x (some f) hm f).1 rfl)
        exact this.2.symm
    rw [this]
    simp [List.reduceOption, List.filterMap_map, faults]
  · rintro rfl
    refine ⟨(sites q).map (Eval.broken db q), by simp, ?_, ?_⟩
    · intro x z hm f
      obtain ⟨rfl, hx⟩ := zip_map_self (Eval.broken db q) (sites q) hm
      rw [P0.Work.at_iff]
      exact ⟨fun h => ⟨hx, h⟩, fun h => h.2⟩
    · simp [List.reduceOption, List.filterMap_map, faults]

theorem sublist_filter {α : Type} {p : α → Bool} {gone xs : List α} (hs : gone.Sublist xs)
    (hn : xs.Nodup) (hm : ∀ f, f ∈ gone ↔ f ∈ xs ∧ p f = true) : gone = xs.filter p := by
  induction hs with
  | slnil => rfl
  | @cons l1 l2 a h ih =>
    have ha : a ∉ l2 := (List.nodup_cons.1 hn).1
    have hpa : p a = false := by
      cases hp : p a
      · rfl
      · exact absurd (h.subset ((hm a).2 ⟨List.mem_cons_self, hp⟩)) ha
    rw [List.filter_cons_of_neg (by simp [hpa])]
    apply ih (List.nodup_cons.1 hn).2
    intro f
    rw [hm f, List.mem_cons]
    constructor
    · rintro ⟨rfl | h1, h2⟩
      · rw [hpa] at h2
        cases h2
      · exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨Or.inr h1, h2⟩
  | @cons₂ l1 l2 a h ih =>
    have ha : a ∉ l2 := (List.nodup_cons.1 hn).1
    have hpa : p a = true := ((hm a).1 List.mem_cons_self).2
    rw [List.filter_cons_of_pos hpa]
    congr 1
    apply ih (List.nodup_cons.1 hn).2
    intro f
    constructor
    · intro hf
      have hfa : f ≠ a := fun e => ha (e ▸ h.subset hf)
      obtain ⟨h1, h2⟩ := (hm f).1 (List.mem_cons_of_mem _ hf)
      exact ⟨(List.mem_cons.1 h1).resolve_left hfa, h2⟩
    · rintro ⟨h1, h2⟩
      have hfa : f ≠ a := fun e => ha (e ▸ h1)
      exact (List.mem_cons.1 ((hm f).2 ⟨List.mem_cons_of_mem _ h1, h2⟩)).resolve_left hfa

theorem stamp_cons (d : AC.SQL.Driver) (prev : Query) (rest : List Query) (here : Query)
    (H : List Fault) (h : stampHistory (binding d) (prev :: rest) here = some H) :
    ∃ H', stampHistory (binding d) rest prev = some H' ∧ Supported d.db prev ∧
      Supported d.db here ∧
      H = H' ++ (faults d.db prev).eraseDups.filter
        (fun f => !(faults d.db here).eraseDups.contains f) := by
  simp only [stampHistory, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨H', h1, a, h2, b, h3, h4⟩ := h
  obtain ⟨s1, rfl⟩ := analyze_some d h2
  obtain ⟨s2, rfl⟩ := analyze_some d h3
  exact ⟨H', h1, s1, s2, (Option.some.inj h4).symm⟩

theorem retired_iff (d : AC.SQL.Driver) : ∀ (earlier : List Query) (here : Query) (H : List Fault),
    stampHistory (binding d) earlier here = some H →
    ∀ h, AC.SQL.retired d.db earlier here h ↔ h = H
  | [], here, H, e, h => by
    simp only [stampHistory, Option.some.injEq] at e
    subst e
    exact Iff.rfl
  | prev :: rest, here, H, e, h => by
    obtain ⟨H', e', _, _, rfl⟩ := stamp_cons d prev rest here H e
    have ih := retired_iff d rest prev H' e'
    have hmem : ∀ f, f ∈ (faults d.db prev).eraseDups →
        ((!(faults d.db here).eraseDups.contains f) = true ↔ ¬Present d.db here f) := by
      intro f _
      simp [mem_faults]
    constructor
    · rintro ⟨prior, xs, hp, ho, gone, hs, hg, rfl⟩
      rw [(ih prior).1 hp, (ordered_iff _ _ _).1 ho] at *
      rw [(ordered_iff _ _ _).1 ho] at hs
      congr 1
      apply sublist_filter hs (P0.Work.nodup_eraseDups _)
      intro f
      rw [hg f]
      constructor
      · rintro ⟨h1, h2⟩
        have h1' : f ∈ (faults d.db prev).eraseDups := by
          rw [P0.Work.mem_eraseDups, mem_faults]; exact h1
        exact ⟨h1', (hmem f h1').2 h2⟩
      · rintro ⟨h1, h2⟩
        refine ⟨?_, (hmem f h1).1 h2⟩
        rw [P0.Work.mem_eraseDups, mem_faults] at h1
        exact h1
    · rintro rfl
      refine ⟨H', (faults d.db prev).eraseDups, (ih H').2 rfl, (ordered_iff _ _ _).2 rfl, _,
        List.filter_sublist, ?_, rfl⟩
      intro f
      rw [List.mem_filter]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨?_, (hmem f h1).1 h2⟩
        rw [P0.Work.mem_eraseDups, mem_faults] at h1
        exact h1
      · rintro ⟨h1, h2⟩
        have h1' : f ∈ (faults d.db prev).eraseDups := by
          rw [P0.Work.mem_eraseDups, mem_faults]; exact h1
        exact ⟨h1', (hmem f h1').2 h2⟩

theorem stamp_iff (d : AC.SQL.Driver) {s : AC.Prefix Query} {p : AC.Point Query Fault}
    (he : encodes (binding d) s p) (r : Request) :
    AC.SQL.stamp d s r ↔ r = request (Text.context d) (AC.SQL.cursor p) := by
  obtain ⟨e1, e2, e3, e4, e5⟩ := he
  unfold AC.SQL.stamp
  constructor
  · rintro ⟨h, hr, rfl⟩
    rw [(retired_iff d _ _ _ e5 h).1 hr]
    simp only [request, AC.SQL.cursor, Text.context, e1, e2, e3, e4]
    rfl
  · rintro rfl
    refine ⟨p.retired, (retired_iff d _ _ _ e5 _).2 rfl, ?_⟩
    simp only [request, AC.SQL.cursor, Text.context, e1, e2, e3, e4]
    rfl

theorem stamp (d : AC.SQL.Driver) : ∀ s p a, encodes (binding d) s p →
    ((binding d).current p a = true ↔ (binding d).source s a) := by
  intro s p a he
  show (a.source == request (Text.context d) (AC.SQL.cursor p)) = true ↔ AC.SQL.stamp d s a.source
  rw [stamp_iff d he, beq_iff_eq]

/-! ### Migration -/

theorem mention_unique {P : Source → Prop} {a c : Source} {r1 r2 : List Source} :
    ∀ (l1 l2 : List Source), l1 ++ a :: r1 = l2 ++ c :: r2 → (∀ x ∈ l1 ++ r1, ¬P x) → P c →
      l1.length = l2.length
  | [], [], _, _, _ => rfl
  | [], c' :: l2, e, h, hc => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at e
    obtain ⟨_, rfl⟩ := e
    exact absurd hc (h c (by simp))
  | a' :: l1, [], e, h, hc => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at e
    obtain ⟨rfl, _⟩ := e
    exact absurd hc (h a' (by simp))
  | a' :: l1, c' :: l2, e, h, hc => by
    simp only [List.cons_append, List.cons.injEq] at e
    have := mention_unique l1 l2 e.2 (fun x hx => h x (by
      rcases List.mem_append.1 hx with hx | hx <;> simp [hx])) hc
    simp [this]

theorem address_iff (db : Catalog) (q : Query) (k : Raw) (f : Fault) :
    AC.SQL.address db q k f ↔ ∃ x, At db q x f ∧ k = raw q x := by
  constructor
  · rintro ⟨x, b, left, s, right, hat, hb, hs, hm, ht, rfl⟩
    refine ⟨x, hat, ?_⟩
    obtain ⟨h, hf, rfl, hr⟩ := P0.Work.at_hit hat
    rw [hr]
    obtain ⟨_, b', hb', _, _, l1, r1, hl, ho, _, hn, _⟩ := (P0.Work.find_iff q x h).1 hf
    simp only [Eval.role] at hb ht
    rw [hb] at hb'
    cases hb'
    have := mention_unique (P := fun d => mentions x.ref d) l1 left (hl.symm.trans hs) hn hm
    simp only [expected, Eval.role, ho, this, ht]
  · rintro ⟨x, hat, rfl⟩
    obtain ⟨h, hf, rfl, hr⟩ := P0.Work.at_hit hat
    obtain ⟨_, b, hb, _, _, l1, r1, hl, ho, hm, _, _⟩ := (P0.Work.find_iff q x h).1 hf
    refine ⟨x, b, l1, h.source, r1, hat, hb, hl, hm, rfl, ?_⟩
    rw [hr, expected, ho]
    rfl

theorem migration (d : AC.SQL.Driver) : ∀ q a, (binding d).valid q →
    (binding d).valid ((binding d).job.target a) →
    ((binding d).paired q a = true ↔ (binding d).links q a) := by
  intro q a _ _
  show Eval.verify d.db q a.target a.proof = true ↔ AC.SQL.correspondence d.db q a
  rw [P0.Work.verify_iff]
  unfold Faithful AC.SQL.correspondence Reported
  simp only [address_iff, P0.Work.required_iff]
  refine and_congr ?_ (and_congr ?_ ?_)
  · refine forall_congr' fun k => iff_congr Iff.rfl ?_
    exact ⟨fun ⟨x, f, h1, h2⟩ => ⟨f, x, h1, h2⟩, fun ⟨f, x, h1, h2⟩ => ⟨x, f, h1, h2⟩⟩
  · refine forall_congr' fun k => iff_congr Iff.rfl ?_
    exact ⟨fun ⟨x, f, h1, h2⟩ => ⟨f, x, h1, h2⟩, fun ⟨f, x, h1, h2⟩ => ⟨x, f, h1, h2⟩⟩
  · constructor
    · intro H k u
      rw [H (k,u)]
      constructor
      · rintro ⟨x, y, f, h1, h2, e⟩
        simp only [Prod.mk.injEq] at e
        exact ⟨f, ⟨x, h1, e.1⟩, ⟨y, h2, e.2⟩⟩
      · rintro ⟨f, ⟨x, h1, e1⟩, ⟨y, h2, e2⟩⟩
        exact ⟨x, y, f, h1, h2, by rw [e1, e2]⟩
    · intro H p
      obtain ⟨k, u⟩ := p
      rw [H k u]
      constructor
      · rintro ⟨f, ⟨x, h1, e1⟩, ⟨y, h2, e2⟩⟩
        exact ⟨x, y, f, h1, h2, by rw [e1, e2]⟩
      · rintro ⟨x, y, f, h1, h2, e⟩
        simp only [Prod.mk.injEq] at e
        exact ⟨f, ⟨x, h1, e.1⟩, ⟨y, h2, e.2⟩⟩

end AbstractWork.Bind
