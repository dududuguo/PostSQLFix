import Evidence.Index
set_option autoImplicit false
namespace Evidence.Index.Proof
open Suite.Bag

theorem sqlEq_yes {K} [DecidableEq K] (x y : Option K) : sqlEq x y = .yes ↔ x ≠ none ∧ x = y := by
  cases x with
  | none => simp [sqlEq]
  | some a =>
    cases y with
    | none => simp [sqlEq]
    | some b =>
      by_cases h : a = b <;> simp [sqlEq, h]

theorem keep_sqlAnd (p q : Tri) : keep (sqlAnd p q) = (keep p && keep q) :=
  Suite.Lab.Bags.conjunct p q

theorem build : ∀ {R K} [DecidableEq K] rs (k : R → Option K), Complete rs k (supported rs k) := by
  intro R K _ rs k x
  cases x with
  | none => simp [supported]
  | some v =>
    simp only [supported, Option.isSome_some, Bool.true_and, List.contains_iff_mem, List.mem_map,
      ne_eq, reduceCtorEq, not_false_eq_true, true_and]

theorem exact : ∀ {R K} [DecidableEq K] rs (k : R → Option K) h, Complete rs k h →
    ∀ x y, summary h x y = true ↔ ∀ r ∈ rs, sqlEq x (k r) = .yes ↔ sqlEq y (k r) = .yes := by
  intro R K _ rs k h hc x y
  simp only [summary, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, Bool.not_eq_true']
  constructor
  · rintro (rfl | ⟨hx, hy⟩)
    · intro r _
      rfl
    · intro r hr
      constructor
      · intro hxr
        have ⟨hne, heq⟩ := (sqlEq_yes x (k r)).1 hxr
        have ht : h x = true := (hc x).2 ⟨hne, r, hr, heq.symm⟩
        rw [ht] at hx
        exact False.elim (Bool.false_ne_true hx.symm)
      · intro hyr
        have ⟨hne, heq⟩ := (sqlEq_yes y (k r)).1 hyr
        have ht : h y = true := (hc y).2 ⟨hne, r, hr, heq.symm⟩
        rw [ht] at hy
        exact False.elim (Bool.false_ne_true hy.symm)
  · intro hall
    cases hx : h x with
    | true =>
      left
      rcases (hc x).1 hx with ⟨hne, r, hr, hkr⟩
      have hxr : sqlEq x (k r) = .yes := (sqlEq_yes x (k r)).2 ⟨hne, hkr.symm⟩
      have hyr : sqlEq y (k r) = .yes := (hall r hr).1 hxr
      have ⟨_, hyk⟩ := (sqlEq_yes y (k r)).1 hyr
      exact hkr.symm.trans hyk.symm
    | false =>
      cases hy : h y with
      | true =>
        left
        rcases (hc y).1 hy with ⟨hne, r, hr, hkr⟩
        have hyr : sqlEq y (k r) = .yes := (sqlEq_yes y (k r)).2 ⟨hne, hkr.symm⟩
        have hxr : sqlEq x (k r) = .yes := (hall r hr).2 hyr
        have ⟨_, hxk⟩ := (sqlEq_yes x (k r)).1 hxr
        exact hxk.trans hkr
      | false =>
        right
        exact ⟨rfl, rfl⟩

theorem fast_iff {L R K : Type} [DecidableEq K]
    (ls : List L) (rs : List R) (a b : L → Option K) (k : R → Option K)
    (h : Option K → Bool) (hc : Complete rs k h) :
    fast ls h a b = true ↔
      (∀ l ∈ ls, ∀ r ∈ rs, sqlEq (a l) (k r) = .yes ↔ sqlEq (b l) (k r) = .yes) ∧
      ∃ l ∈ ls, ∃ r ∈ rs, sqlEq (a l) (k r) = .yes := by
  simp only [fast, Bool.and_eq_true, List.all_eq_true, List.any_eq_true]
  constructor
  · rintro ⟨hall, ⟨l, hl, hha⟩⟩
    refine ⟨fun l' hl' => (exact rs k h hc (a l') (b l')).1 (hall l' hl'), ?_⟩
    rcases (hc (a l)).1 hha with ⟨hne, r, hr, hkr⟩
    exact ⟨l, hl, r, hr, (sqlEq_yes (a l) (k r)).2 ⟨hne, hkr.symm⟩⟩
  · rintro ⟨hall, ⟨l, hl, r, hr, hmatch⟩⟩
    refine ⟨fun l' hl' => (exact rs k h hc (a l') (b l')).2 (hall l' hl'), ?_⟩
    rcases (sqlEq_yes (a l) (k r)).1 hmatch with ⟨hne, heq⟩
    exact ⟨l, hl, (hc (a l)).2 ⟨hne, r, hr, heq.symm⟩⟩

theorem distinguishing : ∀ {R K} [DecidableEq K] rs (k : R → Option K) h, Complete rs k h →
    ∀ x y, summary h x y = false → ∃ r ∈ rs,
      keep (sqlEq x (k r)) ≠ keep (sqlEq y (k r)) := by
  intro R K _ rs k h hc x y hfalse
  have hnot : ¬ ∀ r ∈ rs, keep (sqlEq x (k r)) = keep (sqlEq y (k r)) := by
    intro hall
    have hiff : ∀ r ∈ rs, sqlEq x (k r) = .yes ↔ sqlEq y (k r) = .yes := by
      intro r hr
      have hb : (keep (sqlEq x (k r)) = true) ↔ (keep (sqlEq y (k r)) = true) := by rw [hall r hr]
      simpa only [keep, beq_iff_eq] using hb
    have ht := (exact rs k h hc x y).2 hiff
    rw [ht] at hfalse
    exact Bool.false_ne_true hfalse.symm
  push Not at hnot
  exact hnot

theorem equivalent : ∀ {L R K} [DecidableEq K] ls rs (a b : L → Option K) (k : R → Option K)
    h tag, Complete rs k h →
    fast ls h a b = evidenceOK ⟨tag,eqOn a k,eqOn b k,ls,rs⟩ := by
  intro L R K _ ls rs a b k h tag hc
  apply Bool.eq_iff_iff.2
  rw [fast_iff ls rs a b k h hc]
  simp only [evidenceOK, Bool.and_eq_true, Suite.Lab.Bags.comparison, List.any_eq_true, eqOn,
    keep, beq_iff_eq]

theorem permutation : ∀ {L R K} [DecidableEq K] ls ls' rs rs' (a b : L → Option K) (k : R → Option K),
    List.Perm ls ls' → List.Perm rs rs' →
    fast ls (supported rs k) a b = fast ls' (supported rs' k) a b := by
  intro L R K _ ls ls' rs rs' a b k hls hrs
  apply Bool.eq_iff_iff.2
  rw [fast_iff ls rs a b k (supported rs k) (build rs k),
      fast_iff ls' rs' a b k (supported rs' k) (build rs' k)]
  constructor
  · rintro ⟨hall, l, hl, r, hr, hmatch⟩
    exact ⟨fun l' hl' r' hr' => hall l' (hls.mem_iff.2 hl') r' (hrs.mem_iff.2 hr'),
      l, hls.mem_iff.1 hl, r, hrs.mem_iff.1 hr, hmatch⟩
  · rintro ⟨hall, l, hl, r, hr, hmatch⟩
    exact ⟨fun l' hl' r' hr' => hall l' (hls.mem_iff.1 hl') r' (hrs.mem_iff.1 hr'),
      l, hls.mem_iff.2 hl, r, hrs.mem_iff.2 hr, hmatch⟩

theorem suffix : ∀ {L R K T : Type} [DecidableEq K] ls rs (a b : L → Option K) (k : R → Option K)
    h, Complete rs k h → fast ls h a b → ∀ outer f (post : List (L × Option R) → T),
    post (run outer (guarded (eqOn a k) f) ls rs) =
    post (run outer (guarded (eqOn b k) f) ls rs) := by
  intro L R K T _ ls rs a b k h hc hfast outer f post
  have hall := ((fast_iff ls rs a b k h hc).1 hfast).1
  have hsame : same (eqOn a k) (eqOn b k) ls rs = true :=
    (Suite.Lab.Bags.comparison (eqOn a k) (eqOn b k) ls rs).2 hall
  have hguard : same (guarded (eqOn a k) f) (guarded (eqOn b k) f) ls rs = true :=
    Suite.Lab.Bags.frame (eqOn a k) (eqOn b k) f ls rs hsame
  exact congrArg post (Suite.Lab.Bags.bagEqual _ _ outer ls rs hguard)

theorem positiveGuard : ∀ {L R K} [DecidableEq K] ls rs (a b : L → Option K) (k : R → Option K)
    h tag f, Complete rs k h → fast ls h a b →
    (evidenceOK ⟨tag,guarded (eqOn a k) f,guarded (eqOn b k) f,ls,rs⟩ = true ↔
    ∃ l ∈ ls, ∃ r ∈ rs, sqlEq (a l) (k r) = .yes ∧ f l r = .yes) := by
  intro L R K _ ls rs a b k h tag f hc hfast
  have hall := ((fast_iff ls rs a b k h hc).1 hfast).1
  have hsame : same (eqOn a k) (eqOn b k) ls rs = true :=
    (Suite.Lab.Bags.comparison (eqOn a k) (eqOn b k) ls rs).2 hall
  have hguard : same (guarded (eqOn a k) f) (guarded (eqOn b k) f) ls rs = true :=
    Suite.Lab.Bags.frame (eqOn a k) (eqOn b k) f ls rs hsame
  simp only [evidenceOK, hguard, Bool.true_and, List.any_eq_true, guarded, eqOn, keep_sqlAnd,
    Bool.and_eq_true]
  simp only [keep, beq_iff_eq]

theorem restrict : ∀ {L R K} [DecidableEq K] ls rs (a b : L → Option K) (k : R → Option K),
    fast ls (supported rs k) a b → ∀ xs ys, xs ⊆ ls → ys ⊆ rs →
    same (eqOn a k) (eqOn b k) xs ys := by
  intro L R K _ ls rs a b k hfast xs ys hxs hys
  have hall := ((fast_iff ls rs a b k (supported rs k) (build rs k)).1 hfast).1
  exact (Suite.Lab.Bags.comparison (eqOn a k) (eqOn b k) xs ys).2
    (fun l hl r hr => hall l (hxs hl) r (hys hr))

theorem universal : ∀ {L K} [DecidableEq K] ls (a b : L → Option K),
    (∀ rs : List (Option K), same (eqOn a id) (eqOn b id) ls rs = true) ↔
    ∀ l ∈ ls, a l = b l := by
  intro L K _ ls a b
  constructor
  · intro hall l hl
    cases ha : a l with
    | none =>
      cases hb : b l with
      | none => rfl
      | some v =>
        have h := ((Suite.Lab.Bags.comparison (eqOn a id) (eqOn b id) ls [some v]).1 (hall [some v]))
          l hl (some v) List.mem_cons_self
        simp only [eqOn, id, ha, hb, sqlEq, ite_true] at h
        exact absurd (h.2 trivial) (by decide)
    | some v =>
      have h := ((Suite.Lab.Bags.comparison (eqOn a id) (eqOn b id) ls [some v]).1 (hall [some v]))
        l hl (some v) List.mem_cons_self
      simp only [eqOn, id, ha] at h
      have hyes : sqlEq (some v) (some v) = .yes := by simp [sqlEq]
      have hbyes : sqlEq (b l) (some v) = .yes := h.1 hyes
      exact ((sqlEq_yes (b l) (some v)).1 hbyes).2.symm
  · intro heq rs
    apply (Suite.Lab.Bags.comparison (eqOn a id) (eqOn b id) ls rs).2
    intro l hl r _
    simp only [eqOn, heq l hl]

theorem staleSample : ∃ (a b : Nat → Option Nat), ∃ ls rs more,
    fast ls (supported rs id) a b = true ∧
    same (eqOn a id) (eqOn b id) ls (rs ++ more) = false := by
  refine ⟨fun l => some l, fun l => if l = 0 then some 0 else some 7, [0, 1], [some 0], [some 1],
    ?_, ?_⟩
  · decide
  · decide

theorem falseWitness : ∃ (a : Nat → Option Nat), ∃ ls rs f tag,
    fast ls (supported rs id) a a = true ∧
    evidenceOK ⟨tag,guarded (eqOn a id) f,guarded (eqOn a id) f,ls,rs⟩ = false := by
  refine ⟨fun l => some l, [0], [some 0], fun _ _ => .no,
    ⟨0, 0, 0, ⟨"", ""⟩, ⟨"", ""⟩, ⟨"", ""⟩⟩, ?_, ?_⟩
  · decide
  · decide

theorem targets : Goals :=
  ⟨build, exact, distinguishing, equivalent, permutation, suffix, positiveGuard, restrict, universal,
    staleSample, falseWitness⟩

end Evidence.Index.Proof
