import Suite.Scope
set_option autoImplicit false
namespace Suite.Lab.Scope

private lemma filter_eq_singleton_iff {α : Type} {l : List α} {p : α → Bool} {s : α}
    (hnd : l.Nodup) :
    l.filter p = [s] ↔ s ∈ l ∧ p s = true ∧ ∀ t ∈ l, p t = true → t = s := by
  constructor
  · intro hf
    have hs : s ∈ l.filter p := by simp [hf]
    rcases List.mem_filter.mp hs with ⟨hsl, hps⟩
    refine ⟨hsl, hps, fun t htl hpt => ?_⟩
    have ht : t ∈ l.filter p := List.mem_filter.mpr ⟨htl, hpt⟩
    rw [hf] at ht
    exact List.mem_singleton.mp ht
  · rintro ⟨hsl, hps, huniq⟩
    have hndf : (l.filter p).Nodup := hnd.filter p
    have hs : s ∈ l.filter p := List.mem_filter.mpr ⟨hsl, hps⟩
    cases hf : l.filter p with
    | nil =>
      rw [hf] at hs
      cases hs
    | cons a rest =>
      cases rest with
      | nil =>
        have ha : a ∈ l.filter p := by simp [hf]
        rcases List.mem_filter.mp ha with ⟨hal, hpa⟩
        rw [huniq a hal hpa]
      | cons b tail =>
        rw [hf] at hndf
        have hne : a ≠ b := by
          intro hab
          subst hab
          exact (List.nodup_cons.mp hndf).1 (List.mem_cons_self)
        have ha : a ∈ l.filter p := by simp [hf]
        have hb : b ∈ l.filter p := by simp [hf]
        rcases List.mem_filter.mp ha with ⟨hal, hpa⟩
        rcases List.mem_filter.mp hb with ⟨hbl, hpb⟩
        exact absurd ((huniq a hal hpa).trans (huniq b hbl hpb).symm) hne

private lemma atLevel_eq_found_iff {ss : Level} {r : Ref} {d d' : Nat} {s : Source} :
    atLevel ss r d = .found d' s ↔ d' = d ∧ ss.filter (fun x => provides x r) = [s] := by
  unfold atLevel
  cases h : ss.filter (fun x => provides x r) with
  | nil => simp
  | cons a rest =>
    cases rest with
    | nil => simp [eq_comm]
    | cons b tail => simp

private lemma atLevel_ne_absent (ss : Level) (r : Ref) (d : Nat) :
    atLevel ss r d ≠ .absent := by
  unfold atLevel
  cases ss.filter (fun x => provides x r) with
  | nil => simp
  | cons a rest =>
    cases rest with
    | nil => simp
    | cons b tail => simp

theorem exposure : ∀ s r, provides s r = true ↔ Exposes s r := by
  intro s r
  simp [provides, Exposes]

theorem claims : ∀ ss r, names ss r = true ↔ Claims ss r := by
  intro ss r
  simp only [names, Claims, List.any_eq_true]
  constructor
  · rintro ⟨s, hs, h⟩
    refine ⟨s, hs, ?_⟩
    by_cases hr : r.role = ""
    · left
      simp only [hr, beq_self_eq_true, ↓reduceIte, List.contains_eq_mem, decide_eq_true_eq] at h
      exact ⟨hr, h⟩
    · right
      have hne : (r.role == "") = false := beq_false_of_ne hr
      simp only [hne, Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at h
      exact ⟨hr, h⟩
  · rintro ⟨s, hs, ⟨hr, hcol⟩ | ⟨hr, hrole⟩⟩
    · refine ⟨s, hs, ?_⟩
      simp [hr, hcol]
    · refine ⟨s, hs, ?_⟩
      have hne : (r.role == "") = false := beq_false_of_ne hr
      simp [hne, hrole]

private lemma search_eq_found_iff (cs : Chain) (r : Ref) (k e : Nat) (s : Source)
    (hnd : ∀ l ∈ cs, l.Nodup) :
    search r k cs = .found e s ↔ ∃ d l, e = k + d ∧ Nearest cs r d l ∧ UniqueAt l r s := by
  induction cs generalizing k with
  | nil =>
    simp [search, Nearest]
  | cons hd tl ih =>
    have hhd : hd.Nodup := hnd hd List.mem_cons_self
    have htl : ∀ l ∈ tl, l.Nodup := fun l hl => hnd l (List.mem_cons_of_mem hd hl)
    simp only [search]
    cases hn : names hd r with
    | true =>
      have hcl : Claims hd r := (claims hd r).mp hn
      simp only [↓reduceIte, atLevel_eq_found_iff, filter_eq_singleton_iff hhd, exposure]
      constructor
      · rintro ⟨rfl, hs, hexp, huniq⟩
        refine ⟨0, hd, by omega, ⟨rfl, hcl, by simp⟩, hs, hexp, huniq⟩
      · rintro ⟨d, l, he, ⟨hget, _, htake⟩, huniq⟩
        cases d with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
          subst hget
          exact ⟨by omega, huniq⟩
        | succ d' =>
          exfalso
          exact htake hd List.mem_cons_self hcl
    | false =>
      have hncl : ¬ Claims hd r := fun h => by
        have := (claims hd r).mpr h
        rw [hn] at this
        cases this
      simp only [Bool.false_eq_true, ↓reduceIte, ih (k + 1) htl]
      constructor
      · rintro ⟨d, l, he, ⟨hget, hcl, htake⟩, huniq⟩
        refine ⟨d + 1, l, by omega, ⟨hget, hcl, ?_⟩, huniq⟩
        intro inner hinner
        rcases List.mem_cons.mp hinner with rfl | hmem
        · exact hncl
        · exact htake inner hmem
      · rintro ⟨d, l, he, ⟨hget, hcl, htake⟩, huniq⟩
        cases d with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
          subst hget
          exact absurd hcl hncl
        | succ d' =>
          refine ⟨d', l, by omega, ⟨hget, hcl, ?_⟩, huniq⟩
          intro inner hinner
          exact htake inner (List.mem_cons_of_mem hd hinner)

theorem exact : ∀ cs r d s, (∀ l ∈ cs, l.Nodup) →
    (resolve cs r = .found d s ↔ ∃ l, Nearest cs r d l ∧ UniqueAt l r s) := by
  intro cs r d s hnd
  unfold resolve
  rw [search_eq_found_iff cs r 0 d s hnd]
  constructor
  · rintro ⟨d', l, he, hnear, huniq⟩
    have : d' = d := by omega
    subst this
    exact ⟨l, hnear, huniq⟩
  · rintro ⟨l, hnear, huniq⟩
    exact ⟨d, l, by omega, hnear, huniq⟩

private lemma search_eq_absent_iff (cs : Chain) (r : Ref) (k : Nat) :
    search r k cs = .absent ↔ ∀ l ∈ cs, ¬ Claims l r := by
  induction cs generalizing k with
  | nil => simp [search]
  | cons hd tl ih =>
    simp only [search]
    cases hn : names hd r with
    | true =>
      have hcl : Claims hd r := (claims hd r).mp hn
      simp only [↓reduceIte, atLevel_ne_absent, false_iff]
      intro hall
      exact hall hd List.mem_cons_self hcl
    | false =>
      have hncl : ¬ Claims hd r := fun h => by
        have := (claims hd r).mpr h
        rw [hn] at this
        cases this
      simp only [Bool.false_eq_true, ↓reduceIte, ih (k + 1)]
      constructor
      · intro hall l hl
        rcases List.mem_cons.mp hl with rfl | hmem
        · exact hncl
        · exact hall l hmem
      · intro hall l hl
        exact hall l (List.mem_cons_of_mem hd hl)

theorem absent : ∀ cs r, resolve cs r = .absent ↔ ∀ l ∈ cs, ¬ Claims l r := by
  intro cs r
  exact search_eq_absent_iff cs r 0

theorem shadow : ∀ l cs r, Claims l r → resolve (l::cs) r = atLevel l r 0 := by
  intro l cs r hcl
  have hn : names l r = true := (claims l r).mpr hcl
  simp [resolve, search, hn]

theorem missingField : ∀ l cs r, Claims l r → (∀ s ∈ l, ¬ Exposes s r) →
    resolve (l::cs) r = .hidden 0 := by
  intro l cs r hcl hno
  rw [shadow l cs r hcl]
  unfold atLevel
  have hnil : l.filter (fun s => provides s r) = [] := by
    rw [List.filter_eq_nil_iff]
    intro s hs hprov
    exact hno s hs ((exposure s r).mp hprov)
  rw [hnil]

theorem noOuterFallback : ∀ l cs r d s, Claims l r → resolve (l::cs) r = .found d s → d = 0 := by
  intro l cs r d s hcl hres
  rw [shadow l cs r hcl] at hres
  exact (atLevel_eq_found_iff.mp hres).1

private lemma search_append_found (cs tail : Chain) (r : Ref) (k d : Nat) (s : Source) :
    search r k cs = .found d s → search r k (cs ++ tail) = .found d s := by
  induction cs generalizing k with
  | nil => simp [search]
  | cons hd tl ih =>
    simp only [List.cons_append, search]
    split
    · exact id
    · exact ih (k + 1)

theorem irrelevantTail : ∀ cs r d s tail, resolve cs r = .found d s →
    resolve (cs ++ tail) r = .found d s := by
  intro cs r d s tail
  exact search_append_found cs tail r 0 d s

private lemma search_found_succ (cs : Chain) (r : Ref) (k d : Nat) (s : Source) :
    search r (k + 1) cs = .found (d + 1) s ↔ search r k cs = .found d s := by
  induction cs generalizing k d with
  | nil => simp [search]
  | cons hd tl ih =>
    simp only [search]
    split
    · simp only [atLevel_eq_found_iff]
      constructor
      · rintro ⟨hd_eq, hf⟩
        exact ⟨by omega, hf⟩
      · rintro ⟨hd_eq, hf⟩
        exact ⟨by omega, hf⟩
    · exact ih (k + 1) d

theorem prefilter : ∀ l cs r d s, ¬ Claims l r →
    (resolve (l::cs) r = .found (d+1) s ↔ resolve cs r = .found d s) := by
  intro l cs r d s hncl
  have hn : names l r = false := by
    cases h : names l r with
    | false => rfl
    | true => exact absurd ((claims l r).mp h) hncl
  simp only [resolve, search, hn, Bool.false_eq_true, ↓reduceIte]
  exact search_found_succ cs r 0 d s

theorem capture : ∀ cs s rs, captureFree cs s rs = true ↔
    ∀ r ∈ rs, ∀ d a, resolve cs r = .found d a → resolve (extend s cs) r = .found d a := by
  intro cs s rs
  unfold captureFree
  rw [List.all_eq_true]
  constructor
  · intro hall r hr d a hres
    have h := hall r hr
    rw [hres] at h
    exact beq_iff_eq.mp h
  · intro hall r hr
    cases hres : resolve cs r with
    | absent => rfl
    | hidden _ => rfl
    | ambiguous _ => rfl
    | found d a =>
      exact beq_iff_eq.mpr (hall r hr d a hres)

private lemma claims_cons_of_exposes (s : Source) (l : Level) (r : Ref) (hexp : Exposes s r) :
    Claims (s :: l) r := by
  rcases hexp with ⟨hrole, hcol⟩
  refine ⟨s, List.mem_cons_self, ?_⟩
  by_cases hr : r.role = ""
  · exact Or.inl ⟨hr, hcol⟩
  · rcases hrole with h1 | h2
    · exact absurd h1 hr
    · exact Or.inr ⟨hr, h2⟩

theorem captureWitness : ∀ l cs r d a s, ¬ Claims l r → Exposes s r →
    resolve (l::cs) r = .found (d+1) a → captureFree (l::cs) s [r] = false := by
  intro l cs r d a s _hncl hexp hres
  have hcl : Claims (s :: l) r := claims_cons_of_exposes s l r hexp
  have hne : resolve (extend s (l :: cs)) r ≠ .found (d + 1) a := by
    intro heq
    have hd0 : d + 1 = 0 := noOuterFallback (s :: l) cs r (d + 1) a hcl heq
    omega
  simp only [captureFree, List.all_cons, List.all_nil, Bool.and_true, hres]
  exact beq_false_of_ne hne

private lemma all_contains_iff_covers (s : Source) (cols : List String) :
    cols.all s.cols.contains = true ↔ Covers s cols := by
  simp [Covers, List.all_eq_true]

theorem candidates : ∀ l cols s, s ∈ common l cols ↔ s ∈ l ∧ Covers s cols := by
  intro l cols s
  simp only [common, List.mem_filter, all_contains_iff_covers]

theorem uniqueOwner : ∀ l cols s, l.Nodup → (choose l cols = some s ↔
    cols ≠ [] ∧ s ∈ l ∧ Covers s cols ∧ ∀ t ∈ l, Covers t cols → t = s) := by
  intro l cols s hnd
  unfold choose
  cases cols with
  | nil => simp
  | cons c cs =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, ne_eq, reduceCtorEq,
      not_false_eq_true, true_and]
    refine Iff.trans (b := common l (c :: cs) = [s]) ?_ ?_
    · cases common l (c :: cs) with
      | nil => simp
      | cons a rest =>
        cases rest with
        | nil => simp
        | cons b tail => simp
    · unfold common
      rw [filter_eq_singleton_iff hnd]
      simp only [all_contains_iff_covers]

theorem narrowing : ∀ l cols extra s, s ∈ common l (cols ++ extra) → s ∈ common l cols := by
  intro l cols extra s hs
  rw [candidates] at hs ⊢
  exact ⟨hs.1, fun c hc => hs.2 c (List.mem_append_left extra hc)⟩

theorem stability : ∀ l cols extra s, choose l cols = some s → Covers s extra →
    choose l (cols ++ extra) = some s := by
  intro l cols extra s hch hcov
  unfold choose at hch ⊢
  cases cols with
  | nil => simp at hch
  | cons c cs =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.cons_append] at hch ⊢
    have hcomm : common l (c :: cs) = [s] := by
      cases h : common l (c :: cs) with
      | nil => simp [h] at hch
      | cons a rest =>
        cases rest with
        | nil =>
          simp only [h, Option.some.injEq] at hch
          subst hch
          rfl
        | cons b tail => simp [h] at hch
    have hfilt : common l (c :: (cs ++ extra)) =
        (common l (c :: cs)).filter (fun x => extra.all x.cols.contains) := by
      unfold common
      rw [List.filter_filter]
      refine List.filter_congr fun x _ => ?_
      change ((c :: cs) ++ extra).all x.cols.contains =
        (extra.all x.cols.contains && (c :: cs).all x.cols.contains)
      rw [List.all_append, Bool.and_comm]
    rw [hfilt, hcomm]
    have hex : extra.all s.cols.contains = true := (all_contains_iff_covers s extra).mpr hcov
    simp [hex]

theorem order : ∀ l a b, a.Perm b → choose l a = choose l b := by
  intro l a b hperm
  unfold choose
  have hempty : a.isEmpty = b.isEmpty := by
    rw [Bool.eq_iff_iff, List.isEmpty_iff_length_eq_zero, List.isEmpty_iff_length_eq_zero,
      hperm.length_eq]
  have hcomm : common l a = common l b := by
    unfold common
    refine List.filter_congr fun s _ => ?_
    rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
    constructor
    · intro h c hc
      exact h c (hperm.mem_iff.mpr hc)
    · intro h c hc
      exact h c (hperm.mem_iff.mp hc)
  rw [hempty, hcomm]

theorem noGuess : ∀ l cols x y, x ∈ common l cols → y ∈ common l cols → x ≠ y →
    choose l cols = none := by
  intro l cols x y hx hy hne
  unfold choose
  split
  · rfl
  · cases h : common l cols with
    | nil => rfl
    | cons a rest =>
      cases rest with
      | nil =>
        rw [h] at hx hy
        have hxa : x = a := List.mem_singleton.mp hx
        have hya : y = a := List.mem_singleton.mp hy
        exact absurd (hxa.trans hya.symm) hne
      | cons b tail => rfl

theorem targets : ScopeTargets :=
  ⟨exposure, claims, exact, absent, shadow, missingField, noOuterFallback, irrelevantTail,
    prefilter, capture, captureWitness, candidates, uniqueOwner, narrowing, stability, order,
    noGuess⟩

end Suite.Lab.Scope
