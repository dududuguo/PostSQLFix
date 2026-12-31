import FrontierLab.Meter
set_option autoImplicit false
namespace FrontierLab.Meter.Proof
open Suite PostSQLFix.Transport Recovery

theorem bills_ext {b₁ b₂ : Bills}
    (hs : b₁.spent = b₂.spent)
    (hu : ∀ i, b₁.used i = b₂.used i)
    (ht : b₁.trials = b₂.trials) : b₁ = b₂ := by
  cases b₁
  cases b₂
  simp only at hs hu ht
  subst hs
  subst ht
  congr
  funext i
  exact hu i

private theorem clamp_le_iff (n : Nat) (cap : Option Nat) (x : Nat) :
    x ≤ clamp n cap ↔ x ≤ n ∧ ∀ c, cap = some c → x ≤ c := by
  cases cap with
  | none =>
    simp [clamp]
  | some c =>
    simp [clamp]

theorem caps : ∀ p n x, x ≤ (limits p n).hard ↔
    x ≤ n*p.perState ∧ x ≤ p.depth*p.perState ∧
    (∀ c, p.jobCap = some c → x ≤ c) ∧ (∀ c, p.requestCap = some c → x ≤ c) := by
  intro p n x
  simp only [limits, clamp_le_iff]
  have hmin : x ≤ min n p.depth * p.perState ↔ x ≤ n * p.perState ∧ x ≤ p.depth * p.perState := by
    by_cases h : n ≤ p.depth
    · rw [Nat.min_eq_left h]
      exact ⟨fun hx => ⟨hx, le_trans hx (Nat.mul_le_mul_right _ h)⟩, fun hx => hx.1⟩
    · have h' : p.depth ≤ n := Nat.le_of_not_ge h
      rw [Nat.min_eq_right h']
      exact ⟨fun hx => ⟨le_trans hx (Nat.mul_le_mul_right _ h'), hx⟩, fun hx => hx.2⟩
  rw [hmin]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    exact ⟨h1, h2, h3, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩

theorem exhausted : ∀ l xs ys k, debit l (bills xs ys) k = none ↔
    l.hard ≤ xs.length + ys.length ∨ l.extra ≤ ys.length ∨ l.perState ≤ xs.count k + ys.count k := by
  intro l xs ys k
  unfold debit bills
  dsimp only
  split
  · rename_i h
    constructor
    · intro heq; cases heq
    · intro hor; omega
  · rename_i h
    constructor
    · intro _; omega
    · intro _; rfl

private theorem bills_step (xs ys : List Nat) (k : Nat) :
    Bills.mk (xs.length + ys.length + 1)
      (fun j => if j = k then xs.count j + ys.count j + 1 else xs.count j + ys.count j)
      (ys.length + 1) = bills xs (ys ++ [k]) := by
  apply bills_ext
  · simp [bills, List.length_append]
    omega
  · intro j
    simp only [bills, List.count_append, List.count_cons, List.count_nil]
    by_cases hj : j = k
    · subst hj
      simp
      omega
    · have hne : (k == j) = false := beq_eq_false_iff_ne.mpr (Ne.symm hj)
      simp [hj, hne]
  · simp [bills, List.length_append]

theorem one : ∀ l xs ys k c, debit l (bills xs ys) k = some c ↔
    xs.length + ys.length < l.hard ∧ ys.length < l.extra ∧ xs.count k + ys.count k < l.perState ∧
    c = bills xs (ys ++ [k]) := by
  intro l xs ys k c
  unfold debit bills
  dsimp only
  split
  · rename_i h
    have hstep := bills_step xs ys k
    constructor
    · intro heq
      cases heq
      exact ⟨h.1, h.2.1, h.2.2, hstep⟩
    · rintro ⟨_, _, _, rfl⟩
      exact congrArg some hstep
  · rename_i h
    constructor
    · intro heq; cases heq
    · rintro ⟨h1, h2, h3, _⟩
      exact False.elim (h ⟨h1, h2, h3⟩)

theorem split : ∀ l b xs ys, pay l b (xs ++ ys) = (pay l b xs).bind (fun c => pay l c ys) := by
  intro l b xs ys
  induction xs generalizing b with
  | nil => rfl
  | cons x xs ih =>
    simp only [pay, List.cons_append, List.foldlM_cons]
    cases debit l b x with
    | none => rfl
    | some c => exact ih c

private theorem fits_append_singleton {l : Limits} {xs ys : List Nat} {k : Nat}
    (hfit : Fits l xs ys)
    (hh : xs.length + ys.length < l.hard)
    (he : ys.length < l.extra)
    (hp : xs.count k + ys.count k < l.perState) :
    Fits l xs (ys ++ [k]) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [List.length_append]; omega
  · simp [List.length_append]; omega
  · intro i
    simp only [List.count_append, List.count_cons, List.count_nil]
    by_cases hi : i = k
    · subst hi
      simp only [beq_self_eq_true, ↓reduceIte]
      omega
    · have hne : (k == i) = false := beq_eq_false_iff_ne.mpr (Ne.symm hi)
      have h3 := hfit.2.2 i
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      omega

theorem suffix_intended : ∀ l xs ys zs, Fits l xs ys →
    ((pay l (bills xs ys) zs).isSome = true ↔ Fits l xs (ys ++ zs)) := by
  intro l xs ys zs
  induction zs generalizing ys with
  | nil =>
    intro hfit
    simp [pay, hfit]
  | cons k zs ih =>
    intro hfit
    simp only [pay, List.foldlM_cons]
    constructor
    · intro his
      cases hd : debit l (bills xs ys) k with
      | none =>
        rw [hd] at his
        simp at his
      | some c =>
        rw [hd] at his
        obtain ⟨hh, he, hp, hc⟩ := (one l xs ys k c).mp hd
        subst hc
        have hfit' := fits_append_singleton hfit hh he hp
        have hres := (ih (ys ++ [k]) hfit').mp his
        simpa [List.append_assoc] using hres
    · intro hfull
      have hh : xs.length + ys.length < l.hard := by
        have h1 := hfull.1
        simp only [List.length_append, List.length_cons] at h1
        omega
      have he : ys.length < l.extra := by
        have h2 := hfull.2.1
        simp only [List.length_append, List.length_cons] at h2
        omega
      have hp : xs.count k + ys.count k < l.perState := by
        have h3 := hfull.2.2 k
        simp only [List.count_append, List.count_cons, beq_self_eq_true, ↓reduceIte] at h3
        omega
      have hd : debit l (bills xs ys) k = some (bills xs (ys ++ [k])) :=
        (one l xs ys k (bills xs (ys ++ [k]))).mpr ⟨hh, he, hp, rfl⟩
      rw [hd]
      have hfit' := fits_append_singleton hfit hh he hp
      have hfull' : Fits l xs ((ys ++ [k]) ++ zs) := by
        simpa [List.append_assoc] using hfull
      exact (ih (ys ++ [k]) hfit').mpr hfull'

private theorem pay_reconstruction (l : Limits) (xs ys zs : List Nat) (c : Bills)
    (h : pay l (bills xs ys) zs = some c) : c = bills xs (ys ++ zs) := by
  induction zs generalizing ys with
  | nil =>
    simp only [pay, List.foldlM_nil] at h
    cases h
    rw [List.append_nil]
  | cons k zs ih =>
    simp only [pay, List.foldlM_cons] at h
    cases hd : debit l (bills xs ys) k with
    | none =>
      rw [hd] at h
      simp at h
    | some b =>
      rw [hd] at h
      have hb : b = bills xs (ys ++ [k]) := ((one l xs ys k b).mp hd).2.2.2
      subst hb
      have h' := ih (ys ++ [k]) h
      simpa [List.append_assoc] using h'

theorem reconstruction : ∀ l xs ys c, run l xs ys = some c → c = bills xs ys := by
  intro l xs ys c h
  simpa using pay_reconstruction l xs [] ys c h

theorem feasible_intended : ∀ l xs ys, Fits l xs [] →
    ((run l xs ys).isSome = true ↔ Fits l xs ys) := by
  intro l xs ys hfit
  simpa [run] using suffix_intended l xs [] ys hfit

theorem run_some_iff {l : Limits} {xs ys : List Nat} {c : Bills} (h : Fits l xs []) :
    run l xs ys = some c ↔ Fits l xs ys ∧ c = bills xs ys := by
  constructor
  · intro hr
    have his : (run l xs ys).isSome = true := by rw [hr]; rfl
    exact ⟨(feasible_intended l xs ys h).mp his, reconstruction l xs ys c hr⟩
  · rintro ⟨hf, rfl⟩
    have his : (run l xs ys).isSome = true := (feasible_intended l xs ys h).mpr hf
    cases hr : run l xs ys with
    | none =>
      rw [hr] at his
      cases his
    | some b =>
      have hb := reconstruction l xs ys b hr
      subst hb
      rfl

theorem prefixClosed : ∀ l xs ys zs, ys.Sublist zs → Fits l xs zs → Fits l xs ys := by
  intro l xs ys zs hsub ⟨h1, h2, h3⟩
  have hlen := hsub.length_le
  refine ⟨by omega, by omega, fun i => ?_⟩
  have hcnt := hsub.count_le i
  have h3i := h3 i
  omega

private theorem fits_perm {l : Limits} {xs ys zs : List Nat} (hp : ys.Perm zs) :
    Fits l xs ys ↔ Fits l xs zs := by
  simp only [Fits, hp.length_eq]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun i => by rw [← hp.count_eq]; exact h3 i⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun i => by rw [hp.count_eq]; exact h3 i⟩

private theorem bills_perm {xs ys zs : List Nat} (hp : ys.Perm zs) :
    bills xs ys = bills xs zs := by
  apply bills_ext
  · simp [bills, hp.length_eq]
  · intro i
    simp [bills, hp.count_eq]
  · simp [bills, hp.length_eq]

theorem order : ∀ l xs ys zs, Fits l xs [] → ys.Perm zs → run l xs ys = run l xs zs := by
  intro l xs ys zs h0 hp
  cases hy : run l xs ys with
  | none =>
    cases hz : run l xs zs with
    | none => rfl
    | some c =>
      have hfz : Fits l xs zs := ((run_some_iff h0).mp hz).1
      have hfy : Fits l xs ys := (fits_perm hp).mpr hfz
      have his : (run l xs ys).isSome = true := (feasible_intended l xs ys h0).mpr hfy
      rw [hy] at his
      cases his
  | some c₁ =>
    cases hz : run l xs zs with
    | none =>
      have hfy : Fits l xs ys := ((run_some_iff h0).mp hy).1
      have hfz : Fits l xs zs := (fits_perm hp).mp hfy
      have his : (run l xs zs).isSome = true := (feasible_intended l xs zs h0).mpr hfz
      rw [hz] at his
      cases his
    | some c₂ =>
      have hc₁ := reconstruction l xs ys c₁ hy
      have hc₂ := reconstruction l xs zs c₂ hz
      rw [hc₁, hc₂, bills_perm hp]

theorem noRefund : ∀ l xs ys zs k, Fits l xs ys → xs.count k + ys.count k = l.perState →
    k ∈ zs → run l xs (ys ++ zs) = none := by
  intro l xs ys zs k hfit heq hk
  have h0 : Fits l xs [] := prefixClosed l xs [] ys (List.nil_sublist ys) hfit
  cases hr : run l xs (ys ++ zs) with
  | none => rfl
  | some c =>
    have hf : Fits l xs (ys ++ zs) := ((run_some_iff h0).mp hr).1
    have hcnt := hf.2.2 k
    rw [List.count_append] at hcnt
    have hpos : 0 < zs.count k := List.count_pos_iff.mpr hk
    omega

theorem capTight : ∀ l xs ys k, Fits l xs ys → ¬ Fits l xs (ys ++ [k]) →
    xs.length + ys.length = l.hard ∨ ys.length = l.extra ∨ xs.count k + ys.count k = l.perState := by
  intro l xs ys k hfit hnf
  by_cases h1 : xs.length + ys.length = l.hard
  · exact Or.inl h1
  · by_cases h2 : ys.length = l.extra
    · exact Or.inr (Or.inl h2)
    · by_cases h3 : xs.count k + ys.count k = l.perState
      · exact Or.inr (Or.inr h3)
      · exfalso
        apply hnf
        have hh : xs.length + ys.length < l.hard := by have := hfit.1; omega
        have he : ys.length < l.extra := by have := hfit.2.1; omega
        have hp : xs.count k + ys.count k < l.perState := by have := hfit.2.2 k; omega
        exact fits_append_singleton hfit hh he hp

theorem smaller : ∀ l l' xs ys, l'.perState ≤ l.perState → l'.hard ≤ l.hard → l'.extra ≤ l.extra →
    Fits l' xs ys → Fits l xs ys := by
  intro l l' xs ys hp hh he ⟨h1, h2, h3⟩
  exact ⟨le_trans h1 hh, le_trans h2 he, fun i => le_trans (h3 i) hp⟩

private theorem count_le_count_map (f : Nat → Nat) (xs : List Nat) (i : Nat) :
    xs.count i ≤ (xs.map f).count (f i) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.count_cons]
    by_cases hx : x = i
    · subst hx
      simp only [beq_self_eq_true, ↓reduceIte]
      omega
    · have hne : (x == i) = false := beq_eq_false_iff_ne.mpr hx
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      split <;> omega

theorem coarseSafe : ∀ l f xs ys, Fits l (rename f xs) (rename f ys) → Fits l xs ys := by
  intro l f xs ys ⟨h1, h2, h3⟩
  refine ⟨by simpa [rename] using h1, by simpa [rename] using h2, fun i => ?_⟩
  have hx := count_le_count_map f xs i
  have hy := count_le_count_map f ys i
  have hf := h3 (f i)
  unfold rename at hf
  omega

private theorem count_map_of_inj {f : Nat → Nat} (hf : Function.Injective f)
    (xs : List Nat) (i : Nat) : (xs.map f).count (f i) = xs.count i := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.count_cons, ih]
    by_cases h : x = i
    · subst h
      simp
    · have hne : f x ≠ f i := fun hfx => h (hf hfx)
      have h1 : (x == i) = false := beq_eq_false_iff_ne.mpr h
      have h2 : (f x == f i) = false := beq_eq_false_iff_ne.mpr hne
      simp [h1, h2]

private theorem count_map_eq_zero {f : Nat → Nat} (xs : List Nat) {j : Nat}
    (hj : ∀ i, f i ≠ j) : (xs.map f).count j = 0 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.count_cons, ih]
    have hne : (f x == j) = false := beq_eq_false_iff_ne.mpr (hj x)
    simp [hne]

theorem injective : ∀ l f xs ys, Function.Injective f →
    (Fits l (rename f xs) (rename f ys) ↔ Fits l xs ys) := by
  intro l f xs ys hf
  constructor
  · exact coarseSafe l f xs ys
  · intro ⟨h1, h2, h3⟩
    refine ⟨by simpa [rename] using h1, by simpa [rename] using h2, fun j => ?_⟩
    unfold rename
    by_cases h : ∃ i, f i = j
    · obtain ⟨i, rfl⟩ := h
      rw [count_map_of_inj hf xs i, count_map_of_inj hf ys i]
      exact h3 i
    · have hj : ∀ i, f i ≠ j := fun i hi => h ⟨i, hi⟩
      rw [count_map_eq_zero xs hj, count_map_eq_zero ys hj]
      omega

theorem falseBlock : ∃ l xs ys f, Fits l xs ys ∧ Fits l (rename f xs) [] ∧
    run l (rename f xs) (rename f ys) = none := by
  refine ⟨⟨1, 5, 5⟩, [], [0, 1], fun _ => 0, ?_, ?_, ?_⟩
  · refine ⟨by decide, by decide, fun i => ?_⟩
    rcases i with _ | _ | i
    · decide
    · decide
    · simp
  · refine ⟨by decide, by decide, fun _ => ?_⟩
    simp [rename]
  · decide

theorem resetBug : ∃ l xs ys zs, Fits l xs (ys ++ zs) ∧
    (run l xs ys).isSome ∧ (run l xs zs).isSome ∧
    (run l xs (ys ++ zs ++ zs)).isSome = false ∧ zs ≠ [] := by
  refine ⟨⟨1, 5, 5⟩, [], [], [0], ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨by decide, by decide, fun i => ?_⟩
    rcases i with _ | i
    · decide
    · simp
  · decide
  · decide
  · decide
  · decide

theorem not_suffix : ¬ (∀ l xs ys zs, Fits l xs ys →
    (pay l (bills xs ys) zs).isSome = true ↔ Fits l xs (ys ++ zs)) := by
  intro h
  have h0 := (h ⟨0, 0, 0⟩ [0] [] []).mp (fun _ => rfl)
  have h1 := h0.1
  simp at h1

theorem not_feasible : ¬ (∀ l xs ys, Fits l xs [] →
    (run l xs ys).isSome = true ↔ Fits l xs ys) := by
  intro h
  have h0 := (h ⟨0, 0, 0⟩ [0] []).mp (fun _ => rfl)
  have h1 := h0.1
  simp at h1

theorem targets : Goals where
  caps := caps
  exhausted := exhausted
  one := one
  split := split
  suffix := suffix_intended
  reconstruction := reconstruction
  feasible := feasible_intended
  prefixClosed := prefixClosed
  order := order
  noRefund := noRefund
  capTight := capTight
  smaller := smaller
  coarseSafe := coarseSafe
  injective := injective
  falseBlock := falseBlock
  resetBug := resetBug

end FrontierLab.Meter.Proof
