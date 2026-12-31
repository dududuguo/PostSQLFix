import Evidence.Authority
import Evidence.Work.Index
set_option autoImplicit false
namespace Evidence.Auth.AProof
open Suite Suite.Bag

private lemma nodup_eraseDups {α : Type} [BEq α] [LawfulBEq α] :
    ∀ (xs : List α), xs.eraseDups.Nodup
  | [] => List.nodup_nil
  | x :: xs => by
    rw [List.eraseDups_cons]
    refine List.nodup_cons.mpr ⟨?_, nodup_eraseDups _⟩
    intro hmem
    rw [List.mem_eraseDups, List.mem_filter] at hmem
    simp at hmem
termination_by xs => xs.length
decreasing_by
  exact Nat.lt_succ_of_le (List.length_filter_le _ _)

private lemma eraseDups_eq_singleton {α : Type} [BEq α] [LawfulBEq α] (xs : List α) (y : α) :
    xs.eraseDups = [y] ↔ y ∈ xs ∧ ∀ z ∈ xs, z = y := by
  have hnodup : xs.eraseDups.Nodup := nodup_eraseDups xs
  constructor
  · intro heq
    have hmem : ∀ z, z ∈ xs ↔ z ∈ ([y] : List α) := fun z => by
      rw [← List.mem_eraseDups, heq]
    exact ⟨(hmem y).2 List.mem_cons_self, fun z hz => List.mem_singleton.1 ((hmem z).1 hz)⟩
  · rintro ⟨hy, hall⟩
    have hy' : y ∈ xs.eraseDups := List.mem_eraseDups.2 hy
    have hall' : ∀ z ∈ xs.eraseDups, z = y := fun z hz => hall z (List.mem_eraseDups.1 hz)
    cases h : xs.eraseDups with
    | nil =>
      rw [h] at hy'
      cases hy'
    | cons a tl =>
      have ha : a = y := hall' a (by rw [h]; exact List.mem_cons_self)
      subst ha
      cases tl with
      | nil => rfl
      | cons b tl' =>
        have hb : b = a := hall' b (by rw [h]; exact List.mem_cons_of_mem a List.mem_cons_self)
        subst hb
        rw [h] at hnodup
        exact absurd List.mem_cons_self (List.nodup_cons.1 hnodup).1

theorem issue_some (b : Book) (i : Site) (y : Ref) (e : Test Nat Nat) :
    issue b i y = some e ↔
      ∃ d, b i = some d ∧ i.addr ≠ i.other ∧ d.allowed.eraseDups = [y] ∧
        ∃ k, d.column y = some k ∧
          Index.fast d.left (Index.supported d.right d.peer) d.expected k = true ∧
          evidenceOK (test d i y k) = true ∧ e = test d i y k := by
  unfold issue
  cases hbi : b i with
  | none =>
    simp
  | some d =>
    simp only [bind, Option.bind_some, guard, pure, failure]
    by_cases h1 : (i.addr != i.other && d.allowed.eraseDups == [y]) = true
    · simp only [h1, ↓reduceIte, Option.bind_some]
      simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at h1
      cases hcol : d.column y with
      | none =>
        simp [hcol]
      | some k =>
        simp only [Option.bind_some]
        by_cases h2 : Index.fast d.left (Index.supported d.right d.peer) d.expected k = true
        · simp only [h2, ↓reduceIte, Option.bind_some]
          by_cases h3 : evidenceOK (test d i y k) = true
          · simp only [h3, ↓reduceIte, Option.bind_some, Option.some.injEq]
            constructor
            · intro he
              exact ⟨d, rfl, h1.1, h1.2, k, hcol, h2, h3, he.symm⟩
            · rintro ⟨d', hd', _, _, k', hk', _, _, he⟩
              cases hd'
              rw [hcol] at hk'
              cases hk'
              exact he.symm
          · simp only [h3, ↓reduceIte, Option.bind_none, reduceCtorEq, false_iff]
            rintro ⟨d', hd', _, _, k', hk', _, h3', _⟩
            cases hd'
            rw [hcol] at hk'
            cases hk'
            exact h3 h3'
        · simp only [h2, ↓reduceIte, Option.bind_none, reduceCtorEq, false_iff]
          rintro ⟨d', hd', _, _, k', hk', h2', _, _⟩
          cases hd'
          rw [hcol] at hk'
          cases hk'
          exact h2 h2'
    · simp only [h1, ↓reduceIte, Option.bind_none, reduceCtorEq, false_iff]
      rintro ⟨d', hd', hne, herase, _⟩
      cases hd'
      apply h1
      simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq]
      exact ⟨hne, herase⟩

theorem exact : ∀ b i y e, issue b i y = some e ↔ Justified b i y e := by
  intro b i y e
  rw [issue_some]
  constructor
  · rintro ⟨d, hbi, hne, herase, k, hcol, hfast, hok, he⟩
    have ⟨hy, hall⟩ := (eraseDups_eq_singleton d.allowed y).1 herase
    have hcomp := Evidence.Index.Proof.build d.right d.peer
    have hiff := ((Evidence.Index.Proof.fast_iff d.left d.right d.expected k d.peer
      (Index.supported d.right d.peer) hcomp).1 hfast).1
    have hwit := (Evidence.Index.Proof.positiveGuard d.left d.right d.expected k d.peer
      (Index.supported d.right d.peer) (tag i y) d.guard hcomp hfast).1 hok
    exact ⟨d, hbi, hne, hy, hall, k, hcol, he, hiff, hwit⟩
  · rintro ⟨d, hbi, hne, hy, hall, k, hcol, he, hiff, ⟨l, hl, r, hr, hmatch, hgrd⟩⟩
    have herase := (eraseDups_eq_singleton d.allowed y).2 ⟨hy, hall⟩
    have hcomp := Evidence.Index.Proof.build d.right d.peer
    have hfast := (Evidence.Index.Proof.fast_iff d.left d.right d.expected k d.peer
      (Index.supported d.right d.peer) hcomp).2 ⟨hiff, l, hl, r, hr, hmatch⟩
    have hok := (Evidence.Index.Proof.positiveGuard d.left d.right d.expected k d.peer
      (Index.supported d.right d.peer) (tag i y) d.guard hcomp hfast).2 ⟨l, hl, r, hr, hmatch, hgrd⟩
    exact ⟨d, hbi, hne, herase, k, hcol, hfast, hok, he⟩

theorem unique : ∀ b i x y e f, issue b i x = some e → issue b i y = some f → x = y ∧ e = f := by
  intro b i x y e f hx hy
  rcases (issue_some b i x e).1 hx with ⟨d1, hbi1, _, he1, k1, hk1, _, _, rfl⟩
  rcases (issue_some b i y f).1 hy with ⟨d2, hbi2, _, he2, k2, hk2, _, _, rfl⟩
  rw [hbi1] at hbi2
  cases hbi2
  rw [he1] at he2
  have hxy : x = y := List.cons.inj he2 |>.1
  subst hxy
  rw [hk1] at hk2
  cases hk2
  exact ⟨rfl, rfl⟩

theorem label : ∀ b i y e, issue b i y = some e → e.label = tag i y := by
  intro b i y e h
  rcases (issue_some b i y e).1 h with ⟨d, _, _, _, k, _, _, _, rfl⟩
  rfl

theorem certifiedTest : ∀ b i y e, issue b i y = some e → evidenceOK e = true := by
  intro b i y e h
  rcases (issue_some b i y e).1 h with ⟨d, _, _, _, k, _, _, hok, rfl⟩
  exact hok

theorem bags : ∀ b i y e, issue b i y = some e → ∀ outer,
    run outer e.expected e.left e.right = run outer e.actual e.left e.right := by
  intro b i y e h outer
  have hok := certifiedTest b i y e h
  simp only [evidenceOK, Bool.and_eq_true] at hok
  exact Suite.Lab.Bags.bagEqual e.expected e.actual outer e.left e.right hok.1

theorem veto : ∀ (b : Book) i y d, b i = some d → ∀ z ∈ d.allowed, z ≠ y → issue b i y = none := by
  intro b i y d hbi z hz hne
  cases h : issue b i y with
  | none => rfl
  | some e =>
    rcases (exact b i y e).1 h with ⟨d', hbi', _, _, hall, _⟩
    rw [hbi] at hbi'
    cases hbi'
    exact absurd (hall z hz) hne

theorem collision : ∀ (i j : Site) y, i.addr ≠ j.addr → tag i y = tag j y →
    ∀ b, (∀ t, t ≠ i → b t = none) → issue b j y = none := by
  intro i j y haddr _htag b hb
  have hji : j ≠ i := fun h => haddr (congrArg Site.addr h.symm)
  have hbj : b j = none := hb j hji
  simp [issue, hbj]

theorem isolate : ∀ (i j : Site), i.snapshot ≠ j.snapshot ∨ i.engine ≠ j.engine ∨
    i.question ≠ j.question ∨ i.initial ≠ j.initial ∨ i.source ≠ j.source ∨
    i.level ≠ j.level ∨ i.block ≠ j.block ∨ i.ordinal ≠ j.ordinal ∨
    i.addr ≠ j.addr ∨ i.other ≠ j.other ∨ i.old ≠ j.old ∨ i.peer ≠ j.peer →
    ∀ b : Book, (∀ t, t ≠ i → b t = none) → ∀ y, issue b j y = none := by
  intro i j hdiff b hb y
  have hji : j ≠ i := by
    intro h
    subst h
    rcases hdiff with h | h | h | h | h | h | h | h | h | h | h | h <;> exact h rfl
  have hbj : b j = none := hb j hji
  simp [issue, hbj]

theorem missingColumn : ∀ (b : Book) i d y, b i = some d → d.column y = none → issue b i y = none := by
  intro b i d y hbi hcol
  cases h : issue b i y with
  | none => rfl
  | some e =>
    rcases (issue_some b i y e).1 h with ⟨d', hbi', _, _, k, hk, _⟩
    rw [hbi] at hbi'
    cases hbi'
    rw [hcol] at hk
    cases hk

theorem independent : ∀ (b c : Book) i, b i = c i → ∀ y, issue b i y = issue c i y := by
  intro b c i h y
  simp only [issue, h]

theorem nonvacuous : ∃ (b : Book), ∃ i y e, issue b i y = some e ∧ i.old.role ≠ y.role ∧
    e.left.length ≥ 2 ∧ e.right.length ≥ 2 ∧ ∃ j, tag i y = tag j y ∧ issue b j y = none := by
  let T : Tree := .tip ⟨"t", []⟩
  let i : Site := ⟨0, 0, 0, T, T, [], 0, 0, ["0"], ["1"], ⟨"x", "missing"⟩, ⟨"y", "id"⟩⟩
  let y : Ref := ⟨"z", "fk"⟩
  let d : Domain := ⟨[0, 1], [0, 1], fun l => some l, fun r => some r, fun _ _ => .yes,
    fun _ => some (fun l => some l), [y]⟩
  let b : Book := fun t => if t = i then some d else none
  let e : Test Nat Nat := test d i y (fun l => some l)
  let j : Site := { i with addr := ["2"] }
  refine ⟨b, i, y, e, ?_, ?_, ?_, ?_, j, rfl, ?_⟩
  · apply (exact b i y e).2
    refine ⟨d, if_pos rfl, ?_, List.mem_cons_self, fun z hz => List.mem_singleton.1 hz,
      fun l => some l, rfl, rfl, fun _ _ _ _ => Iff.rfl,
      0, List.mem_cons_self, 0, List.mem_cons_self, ?_, rfl⟩
    · decide
    · decide
  · decide
  · decide
  · decide
  · exact collision i j y (by decide) rfl b (fun t ht => if_neg ht)

theorem targets : Goals :=
  ⟨exact, unique, label, certifiedTest, bags, veto, collision, isolate, missingColumn, independent,
    nonvacuous⟩

end Evidence.Auth.AProof
