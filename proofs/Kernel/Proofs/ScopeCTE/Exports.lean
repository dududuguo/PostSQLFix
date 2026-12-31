import ScopeCTE.Exports
set_option autoImplicit false
namespace PostSQLFix.ScopeCTE.Exports.Proofs
open PostSQLFix.ScopeCTE.Exports PostSQLFix.Contracts.Lift

private lemma length_filter_lt_of_mem {α : Type} [BEq α] [LawfulBEq α]
    {a : α} {xs : List α} (h : a ∈ xs) :
    (xs.filter (fun b => !(b == a))).length < xs.length := by
  induction xs with
  | nil => cases h
  | cons x xs ih =>
    rw [List.filter_cons]
    by_cases hxa : x = a
    · subst hxa
      simp only [beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      exact Nat.lt_succ_of_le (List.length_filter_le _ _)
    · have hmem : a ∈ xs := by
        rcases List.mem_cons.mp h with rfl | hmem
        · exact absurd rfl hxa
        · exact hmem
      have hne : (!(x == a)) = true := by simp [beq_false_of_ne hxa]
      simp only [hne, ↓reduceIte, List.length_cons]
      exact Nat.succ_lt_succ (ih hmem)

private lemma eraseDups_length_le {α : Type} [BEq α] [LawfulBEq α] (xs : List α) :
    xs.eraseDups.length ≤ xs.length := by
  match xs with
  | [] => simp
  | a :: as =>
    rw [List.eraseDups_cons, List.length_cons, List.length_cons]
    have h1 := eraseDups_length_le (as.filter (fun b => !(b == a)))
    have h2 := List.length_filter_le (fun b => !(b == a)) as
    omega
termination_by xs.length
decreasing_by
  exact Nat.lt_succ_of_le (List.length_filter_le _ _)

private lemma eraseDups_length_eq_iff_nodup {α : Type} [BEq α] [LawfulBEq α] (xs : List α) :
    xs.eraseDups.length = xs.length ↔ xs.Nodup := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    rw [List.eraseDups_cons, List.length_cons, List.length_cons, List.nodup_cons]
    constructor
    · intro hlen
      have hlen' : (as.filter (fun b => !(b == a))).eraseDups.length = as.length :=
        Nat.succ.inj hlen
      have hle1 := eraseDups_length_le (as.filter (fun b => !(b == a)))
      have hle2 := List.length_filter_le (fun b => !(b == a)) as
      have hflt : (as.filter (fun b => !(b == a))).length = as.length := by omega
      have hnotmem : a ∉ as := by
        intro hmem
        have hlt := length_filter_lt_of_mem hmem
        omega
      have hfeq : as.filter (fun b => !(b == a)) = as := by
        rw [List.filter_eq_self]
        intro x hx
        have hne : x ≠ a := fun hxa => hnotmem (hxa ▸ hx)
        simp [beq_false_of_ne hne]
      rw [hfeq] at hlen'
      exact ⟨hnotmem, ih.mp hlen'⟩
    · rintro ⟨hnotmem, hnodup⟩
      have hfeq : as.filter (fun b => !(b == a)) = as := by
        rw [List.filter_eq_self]
        intro x hx
        have hne : x ≠ a := fun hxa => hnotmem (hxa ▸ hx)
        simp [beq_false_of_ne hne]
      rw [hfeq, ih.mpr hnodup]

private lemma mapM_option_isSome_iff {α β : Type} (f : α → Option β) (xs : List α) :
    (xs.mapM f).isSome = true ↔ ∀ x ∈ xs, (f x).isSome = true := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.mapM_cons]
    cases hx : f x with
    | none =>
      simp [hx]
    | some y =>
      cases hxs : xs.mapM f with
      | none =>
        have hnot : ¬ ∀ a ∈ xs, (f a).isSome = true := by
          intro hall
          have := ih.mpr hall
          simp [hxs] at this
        constructor
        · intro h; simp at h
        · intro hall
          exact absurd (fun a ha => hall a (List.mem_cons_of_mem x ha)) hnot
      | some ys =>
        have hall : ∀ a ∈ xs, (f a).isSome = true := ih.mp (by simp [hxs])
        constructor
        · intro _ a ha
          rcases List.mem_cons.mp ha with rfl | ha
          · simp [hx]
          · exact hall a ha
        · intro _
          rfl

private lemma filter_fst_eq_nil_of_not_mem {α : Type} {xs : List (String × α)} {a : String}
    (h : a ∉ xs.map Prod.fst) :
    xs.filter (fun p => p.1 == a) = [] := by
  rw [List.filter_eq_nil_iff]
  intro p hp hpa
  apply h
  exact List.mem_map.mpr ⟨p, hp, beq_iff_eq.mp hpa⟩

theorem exactDomain : ExactDomain := by
  intro s l
  unfold project Valid
  by_cases hguard : (l.isEmpty || (l.map Prod.fst).eraseDups.length != l.length) = true
  · simp only [hguard, ↓reduceIte, Option.isSome_none, Bool.false_eq_true, false_iff]
    rintro ⟨hne, hnd, _⟩
    have h1 : l.isEmpty = false := by
      cases l with
      | nil => exact absurd rfl hne
      | cons _ _ => rfl
    have h2 : (l.map Prod.fst).eraseDups.length = l.length := by
      rw [← List.length_map (f := Prod.fst)]
      exact (eraseDups_length_eq_iff_nodup (l.map Prod.fst)).mpr hnd
    simp [h1, h2] at hguard
  · have hfalse : (l.isEmpty || (l.map Prod.fst).eraseDups.length != l.length) = false :=
      Bool.eq_false_iff.mpr hguard
    have h1 : l.isEmpty = false := by
      cases h : l.isEmpty <;> simp [h] at hfalse ⊢
    have h2 : (l.map Prod.fst).eraseDups.length = l.length := by
      simp [h1] at hfalse
      exact hfalse
    have hne : l ≠ [] := by
      intro hnil
      simp [hnil] at h1
    have hnd : (l.map Prod.fst).Nodup := by
      have heq : (l.map Prod.fst).eraseDups.length = (l.map Prod.fst).length := by
        rw [List.length_map]
        exact h2
      exact (eraseDups_length_eq_iff_nodup (l.map Prod.fst)).mp heq
    simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
    rw [mapM_option_isSome_iff]
    constructor
    · intro hall
      refine ⟨hne, hnd, ?_⟩
      intro p hp
      have hsome := hall p hp
      cases hu : unique s p.2 with
      | none => simp [hu] at hsome
      | some f => exact ⟨f, rfl⟩
    · rintro ⟨_, _, hall⟩ p hp
      rcases hall p hp with ⟨f, hf⟩
      simp [hf]

private lemma mapM_project_props (s : Schema) (l : Layer) (t : Schema)
    (hnd : (l.map Prod.fst).Nodup)
    (hmap : l.mapM (fun p => do pure (p.1, ← unique s p.2)) = some t) :
    t.map Prod.fst = l.map Prod.fst ∧ t.length = l.length ∧
    ∀ name, unique t name = (unique l name).bind (unique s) := by
  induction l generalizing t with
  | nil =>
    simp only [List.mapM_nil, pure, Option.some.injEq] at hmap
    subst hmap
    simp [unique]
  | cons p ls ih =>
    rcases p with ⟨a, b⟩
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases hnd with ⟨hnotmem, hnd_ls⟩
    rw [List.mapM_cons] at hmap
    cases hu : unique s b with
    | none => simp [hu] at hmap
    | some v =>
      cases hts : ls.mapM (fun p => do pure (p.1, ← unique s p.2)) with
      | none =>
        rw [hts] at hmap
        simp [hu] at hmap
      | some ts =>
        rw [hts] at hmap
        simp only [hu, bind, Option.bind_some, pure, Option.some.injEq] at hmap
        subst hmap
        rcases ih ts hnd_ls hts with ⟨hfst, hlen, huniq⟩
        refine ⟨?_, ?_, ?_⟩
        · simp [hfst]
        · simp [hlen]
        · intro name
          by_cases hEq : a = name
          · subst hEq
            have hfl : ls.filter (fun p => p.1 == a) = [] :=
              filter_fst_eq_nil_of_not_mem hnotmem
            have hft : ts.filter (fun p => p.1 == a) = [] :=
              filter_fst_eq_nil_of_not_mem (by rwa [hfst])
            have h1 : unique ((a, v) :: ts) a = some v := by simp [unique, hft]
            have h2 : unique ((a, b) :: ls) a = some b := by simp [unique, hfl]
            rw [h1, h2, Option.bind_some, hu]
          · have hneq : (a == name) = false := beq_false_of_ne hEq
            simp only [unique, List.filter_cons, hneq, Bool.false_eq_true, ↓reduceIte]
            exact huniq name

theorem interface : Interface := by
  intro s l t hproj
  unfold project at hproj
  cases hguard : (l.isEmpty || (l.map Prod.fst).eraseDups.length != l.length) with
  | true => simp [hguard] at hproj
  | false =>
    simp only [hguard, Bool.false_eq_true, ↓reduceIte] at hproj
    have h1 : l.isEmpty = false := by
      cases h : l.isEmpty <;> simp [h] at hguard ⊢
    have h2 : (l.map Prod.fst).eraseDups.length = l.length := by
      simp [h1] at hguard
      exact hguard
    have hnd : (l.map Prod.fst).Nodup := by
      have heq : (l.map Prod.fst).eraseDups.length = (l.map Prod.fst).length := by
        rw [List.length_map]
        exact h2
      exact (eraseDups_length_eq_iff_nodup (l.map Prod.fst)).mp heq
    exact mapM_project_props s l t hnd hproj

theorem composition : Composition := by
  intro s xs ys
  induction xs generalizing s with
  | nil => simp [run]
  | cons x xs ih =>
    simp only [List.cons_append, run, Option.bind_assoc]
    cases project s x <;> simp [ih]

theorem lineage : Lineage := by
  intro s ls
  induction ls generalizing s with
  | nil =>
    intro t h name
    simp only [run, Option.some.injEq] at h
    subst h
    rfl
  | cons l ls ih =>
    intro t h name
    simp only [run] at h
    cases hp : project s l with
    | none => simp [hp] at h
    | some t1 =>
      simp only [hp, Option.bind_some] at h
      rw [ih t1 t h name]
      simp only [trace, Option.bind_assoc]
      have hint := (interface s l t1 hp).2.2
      cases ht : trace name ls with
      | none => rfl
      | some x => simp [hint x]

theorem separation : Separation := by
  intro s ls t a b x y hrun ha hb hne
  rw [lineage s ls t hrun a, lineage s ls t hrun b, ha, hb]
  exact hne

theorem examples : Examples := by
  unfold Examples readOut layers base
  decide

theorem targets : Targets := ⟨exactDomain, interface, composition, lineage, separation, examples⟩

end PostSQLFix.ScopeCTE.Exports.Proofs
