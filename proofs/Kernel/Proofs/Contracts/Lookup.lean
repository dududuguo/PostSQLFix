import Contracts

/-! Proofs of `PostSQLFix.Contracts.Lookup.Targets` (bag semantics of one LEFT JOIN). -/
set_option autoImplicit false
namespace PostSQLFix.Contracts.Lookup.Proofs
open PostSQLFix.Contracts.Lookup

section General
variable {L R K : Type} [DecidableEq K]

theorem nullNeverMatches : NullNeverMatches (R := R) (K := K) := by
  intro rk rs
  simp [matching, hit]

theorem extend_length (l : L) (xs : List R) : (extend l xs).length = max 1 xs.length := by
  cases xs <;> simp [extend]

theorem extend_fst (l : L) (xs : List R) :
    (extend l xs).map Prod.fst = List.replicate (max 1 xs.length) l := by
  cases xs with
  | nil => simp [extend]
  | cons r rest =>
    simp only [extend, List.map_map, List.length_cons]
    rw [show max 1 (rest.length + 1) = rest.length + 1 by omega]
    have : (Prod.fst ∘ fun y : R => (l, some y)) = fun _ => l := rfl
    rw [this, List.map_const', List.length_cons]

theorem leftJoin_nil (lk : L → Option K) (rk : R → Option K) (rs : List R) :
    leftJoin lk rk [] rs = [] := rfl

theorem leftJoin_cons (lk : L → Option K) (rk : R → Option K) (l : L) (ls : List L)
    (rs : List R) :
    leftJoin lk rk (l :: ls) rs = extend l (matching rk rs (lk l)) ++ leftJoin lk rk ls rs := by
  simp [leftJoin]

theorem safe_cons (lk : L → Option K) (rk : R → Option K) (l : L) (ls : List L) (rs : List R) :
    safe lk rk (l :: ls) rs = true ↔
      (matching rk rs (lk l)).length ≤ 1 ∧ safe lk rk ls rs = true := by
  simp [safe]

theorem leftJoin_length_ge (lk : L → Option K) (rk : R → Option K) (ls : List L) (rs : List R) :
    ls.length ≤ (leftJoin lk rk ls rs).length := by
  induction ls with
  | nil => simp [leftJoin_nil]
  | cons l ls ih =>
    rw [leftJoin_cons, List.length_append, extend_length]
    simp only [List.length_cons]
    omega

theorem exactCardinality : ExactCardinality (L := L) (R := R) (K := K) := by
  intro lk rk ls rs
  induction ls with
  | nil => simp [safe, leftJoin_nil]
  | cons l ls ih =>
    rw [safe_cons, ih, leftJoin_cons, List.length_append, extend_length]
    have hge := leftJoin_length_ge lk rk ls rs
    simp only [List.length_cons]
    omega

theorem preserveLeftBag : PreserveLeftBag (L := L) (R := R) (K := K) := by
  intro lk rk ls rs hsafe
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    obtain ⟨hm, hs⟩ := (safe_cons lk rk l ls rs).1 hsafe
    rw [leftJoin_cons, List.map_append, extend_fst, ih hs,
      show max 1 (matching rk rs (lk l)).length = 1 by omega]
    rfl

theorem preserveFilteredBag : PreserveFilteredBag (L := L) (R := R) (K := K) := by
  intro lk rk ls rs p hsafe
  have h : ((leftJoin lk rk ls rs).filter (fun x => p x.1)).map Prod.fst =
      ((leftJoin lk rk ls rs).map Prod.fst).filter p := by
    rw [List.filter_map]
    rfl
  rw [h, preserveLeftBag lk rk ls rs hsafe]

/-- Matching occurrences of a non-NULL key are counted by the key multiset. -/
theorem matching_some_length (rk : R → Option K) (rs : List R) (a : K) :
    (matching rk rs (some a)).length = (rs.filterMap rk).count a := by
  induction rs with
  | nil => simp [matching]
  | cons r rs ih =>
    simp only [matching] at ih ⊢
    cases hr : rk r with
    | none =>
      simp only [List.filter_cons, List.filterMap_cons, hr]
      exact ih
    | some b =>
      by_cases hab : a = b
      · subst hab
        have hh : hit (some a) (some a) = true := by simp [hit]
        simp only [List.filter_cons, hr, hh, if_true, List.length_cons, List.filterMap_cons,
          List.count_cons_self]
        rw [ih]
      · have hba : ¬ b = a := fun h => hab h.symm
        have hh : hit (some a) (some b) = false := by simp [hit, hab]
        simp only [List.filter_cons, hr, hh, List.filterMap_cons, List.count_cons,
          beq_iff_eq, hba, if_false, Nat.add_zero]
        exact ih

theorem uniqueSufficient : UniqueSufficient (L := L) (R := R) (K := K) := by
  intro lk rk ls rs huniq
  simp only [safe, List.all_eq_true, decide_eq_true_eq]
  intro l _
  cases hl : lk l with
  | none => simp [nullNeverMatches rk rs]
  | some a =>
    rw [matching_some_length]
    exact List.nodup_iff_count_le_one.1 huniq a

theorem uniformCriterion : UniformCriterion (R := R) (K := K) := by
  intro rk rs
  constructor
  · intro huniq ls
    exact preserveLeftBag id rk ls rs (uniqueSufficient id rk ls rs huniq)
  · intro hall
    by_contra hnd
    have : ∃ a, 1 < (rs.filterMap rk).count a := by
      by_contra hc
      push Not at hc
      exact hnd (List.nodup_iff_count_le_one.2 hc)
    obtain ⟨a, ha⟩ := this
    have h := congrArg List.length (hall [some a])
    rw [List.length_map, leftJoin_cons, leftJoin_nil, List.append_nil, extend_length] at h
    simp only [id, matching_some_length, List.length_cons, List.length_nil] at h
    omega

end General

theorem counterexamples : Counterexamples := by
  unfold Counterexamples Unique
  decide

theorem targets : Targets :=
  ⟨fun {_ _ _} _ => ⟨nullNeverMatches, uniqueSufficient, exactCardinality, preserveLeftBag,
    preserveFilteredBag, uniformCriterion⟩, counterexamples⟩

end PostSQLFix.Contracts.Lookup.Proofs
