import Evidence.Binding
set_option autoImplicit false
namespace Evidence.Binding.Proof
open Suite

private lemma atLevel_eq_found_iff {ss : Level} {r : Ref} {d d' : Nat} {s : Source} :
    atLevel ss r d = .found d' s ↔ d' = d ∧ ss.filter (fun x => provides x r) = [s] := by
  unfold atLevel
  cases ss.filter (fun x => provides x r) with
  | nil => simp
  | cons a rest =>
    cases rest with
    | nil => simp [eq_comm]
    | cons _ _ => simp

private lemma search_found_ge (cs : Chain) (r : Ref) (d e : Nat) (s : Source) :
    search r d cs = .found e s → d ≤ e := by
  induction cs generalizing d with
  | nil => simp [search]
  | cons ss rest ih =>
    simp only [search]
    split
    · intro h
      have heq := (atLevel_eq_found_iff.mp h).1
      omega
    · intro h
      have hge := ih (d + 1) h
      omega

private lemma resolve_found_zero {cs : Chain} {r : Ref} {s : Source}
    (h : resolve cs r = .found 0 s) :
    s ∈ cs.headD [] ∧ Exposes s r := by
  cases cs with
  | nil => simp [resolve, search] at h
  | cons ss rest =>
    simp only [resolve, search] at h
    split at h
    · have hfilt := (atLevel_eq_found_iff.mp h).2
      have hmem : s ∈ ss.filter (fun x => provides x r) := by simp [hfilt]
      rcases List.mem_filter.mp hmem with ⟨hs, hprov⟩
      exact ⟨hs, (Suite.Lab.Scope.exposure s r).mp hprov⟩
    · have hge := search_found_ge rest r 1 0 s h
      omega

private lemma fits_iff (u : Use) (o : Owner) :
    fits u o = true ↔
      o.role ≠ "" ∧ ∃ s, resolve u.chain ⟨o.role, u.ref.col⟩ = .found 0 s ∧ owner s = o := by
  unfold fits
  rw [Bool.and_eq_true, bne_iff_ne]
  constructor
  · rintro ⟨hrole, hmatch⟩
    refine ⟨hrole, ?_⟩
    cases hres : resolve u.chain ⟨o.role, u.ref.col⟩ with
    | found d s =>
      rw [hres] at hmatch
      cases d with
      | zero => exact ⟨s, rfl, beq_iff_eq.mp hmatch⟩
      | succ _ => simp at hmatch
    | absent => simp [hres] at hmatch
    | hidden _ => simp [hres] at hmatch
    | ambiguous _ => simp [hres] at hmatch
  · rintro ⟨hrole, s, hres, hown⟩
    exact ⟨hrole, by simp [hres, hown]⟩

theorem localExact : ∀ u o, o ∈ choicesAt u ↔ Eligible [u] o := by
  intro u o
  unfold choicesAt
  rw [List.mem_eraseDups, List.mem_filter, List.mem_map, fits_iff]
  simp only [Eligible, ne_eq, reduceCtorEq, not_false_eq_true, List.mem_singleton, forall_eq,
    true_and]
  constructor
  · rintro ⟨_, hrole, hs⟩
    exact ⟨hrole, hs⟩
  · rintro ⟨hrole, s, hres, hown⟩
    refine ⟨⟨s, (resolve_found_zero hres).1, hown⟩, hrole, s, hres, hown⟩

theorem intersection : ∀ us o, o ∈ shared us ↔ Eligible us o := by
  intro us o
  cases us with
  | nil =>
    simp [shared, Eligible]
  | cons u us =>
    unfold shared
    rw [List.mem_filter, localExact, List.all_eq_true]
    constructor
    · rintro ⟨⟨_, hrole, hu⟩, hall⟩
      refine ⟨List.cons_ne_nil u us, hrole, ?_⟩
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hmem
      · exact hu _ List.mem_cons_self
      · exact ((fits_iff v o).mp (hall v hmem)).2
    · rintro ⟨_, hrole, hall⟩
      refine ⟨⟨List.cons_ne_nil u [], hrole, ?_⟩, ?_⟩
      · intro v hv
        rw [List.mem_singleton.mp hv]
        exact hall u List.mem_cons_self
      · intro v hv
        exact (fits_iff v o).mpr ⟨hrole, hall v (List.mem_cons_of_mem u hv)⟩

private lemma nodup_eraseDups {α : Type} [BEq α] [LawfulBEq α] (l : List α) : l.eraseDups.Nodup := by
  unfold List.eraseDups List.eraseDupsBy
  suffices ∀ (as bs : List α), bs.Nodup → (List.eraseDupsBy.loop (· == ·) as bs).Nodup from
    this l [] List.nodup_nil
  intro as
  induction as with
  | nil =>
    intro bs hbs
    simpa [List.eraseDupsBy.loop] using hbs
  | cons a as ih =>
    intro bs hbs
    simp only [List.eraseDupsBy.loop]
    cases h : bs.any (a == ·) with
    | true => exact ih bs hbs
    | false =>
      apply ih
      refine List.nodup_cons.mpr ⟨?_, hbs⟩
      intro ha
      have htrue : bs.any (a == ·) = true :=
        List.any_eq_true.mpr ⟨a, ha, beq_self_eq_true a⟩
      rw [h] at htrue
      cases htrue

theorem distinct : ∀ us, (shared us).Nodup := by
  intro us
  cases us with
  | nil => exact List.nodup_nil
  | cons _ _ =>
    exact (nodup_eraseDups _).filter _

theorem distributed : ∀ us vs, us ≠ [] → vs ≠ [] → ∀ o,
    o ∈ shared (us ++ vs) ↔ o ∈ shared us ∧ o ∈ shared vs := by
  intro us vs hus hvs o
  rw [intersection, intersection, intersection]
  simp only [Eligible, List.mem_append]
  constructor
  · rintro ⟨_, hrole, hall⟩
    exact ⟨⟨hus, hrole, fun u hu => hall u (Or.inl hu)⟩,
      ⟨hvs, hrole, fun v hv => hall v (Or.inr hv)⟩⟩
  · rintro ⟨⟨_, hrole, hallu⟩, ⟨_, _, hallv⟩⟩
    refine ⟨List.append_ne_nil_of_left_ne_nil hus vs, hrole, ?_⟩
    intro u hu
    rcases hu with hu | hv
    · exact hallu u hu
    · exact hallv u hv

private lemma list_eq_singleton_iff {α : Type} {l : List α} {o : α} (hnd : l.Nodup) :
    l = [o] ↔ o ∈ l ∧ ∀ p, p ∈ l → p = o := by
  constructor
  · rintro rfl
    exact ⟨List.mem_cons_self, fun _ hp => List.mem_singleton.mp hp⟩
  · rintro ⟨ho, huniq⟩
    cases l with
    | nil => cases ho
    | cons a rest =>
      have ha : a = o := huniq a List.mem_cons_self
      subst ha
      cases rest with
      | nil => rfl
      | cons b _ =>
        have hb : b = a := huniq b (List.mem_cons_of_mem a List.mem_cons_self)
        subst hb
        exact absurd List.mem_cons_self (List.nodup_cons.mp hnd).1

private lemma propose_eq_some_iff (us : List Use) (o : Owner) :
    propose us = some o ↔ coherent us = true ∧ shared us = [o] := by
  unfold propose
  cases hcoh : coherent us with
  | false => simp
  | true =>
    simp only [↓reduceIte, true_and]
    cases shared us with
    | nil => simp
    | cons a rest =>
      cases rest with
      | nil => simp
      | cons _ _ => simp

theorem unique : ∀ us o, propose us = some o ↔ coherent us = true ∧ Eligible us o ∧
    ∀ p, Eligible us p → p = o := by
  intro us o
  rw [propose_eq_some_iff, list_eq_singleton_iff (distinct us)]
  simp only [intersection]

private lemma option_eq_of_some_iff {α : Type} {x y : Option α}
    (h : ∀ o, x = some o ↔ y = some o) : x = y := by
  cases x with
  | none =>
    cases y with
    | none => rfl
    | some b => exact absurd ((h b).mpr rfl) (by simp)
  | some a =>
    exact ((h a).mp rfl).symm

private lemma propose_eq_of_mem_iff {us vs : List Use} (hmem : ∀ u, u ∈ us ↔ u ∈ vs) :
    propose us = propose vs := by
  have hcoh : coherent us = true ↔ coherent vs = true := by
    simp only [coherent, List.all_eq_true, Bool.and_eq_true, beq_iff_eq]
    constructor
    · intro h u hu
      rcases h u ((hmem u).mpr hu) with ⟨hb, hall⟩
      exact ⟨hb, fun v hv => hall v ((hmem v).mpr hv)⟩
    · intro h u hu
      rcases h u ((hmem u).mp hu) with ⟨hb, hall⟩
      exact ⟨hb, fun v hv => hall v ((hmem v).mp hv)⟩
  have hne : us ≠ [] ↔ vs ≠ [] := by
    constructor
    · intro hus hvs
      apply hus
      cases us with
      | nil => rfl
      | cons u _ =>
        have : u ∈ vs := (hmem u).mp List.mem_cons_self
        rw [hvs] at this
        cases this
    · intro hvs hus
      apply hvs
      cases vs with
      | nil => rfl
      | cons v _ =>
        have : v ∈ us := (hmem v).mpr List.mem_cons_self
        rw [hus] at this
        cases this
  have helig : ∀ o, Eligible us o ↔ Eligible vs o := by
    intro o
    simp only [Eligible, hne]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, h2, fun u hu => h3 u ((hmem u).mpr hu)⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, h2, fun u hu => h3 u ((hmem u).mp hu)⟩
  apply option_eq_of_some_iff
  intro o
  rw [unique, unique, hcoh, helig]
  simp only [helig]

theorem orderFree : ∀ us vs, List.Perm us vs → propose us = propose vs := by
  intro us vs hperm
  exact propose_eq_of_mem_iff (fun _ => hperm.mem_iff)

theorem duplicate : ∀ us u, u ∈ us → propose (u::us) = propose us := by
  intro us u hu
  apply propose_eq_of_mem_iff
  intro v
  simp only [List.mem_cons]
  exact ⟨fun h => h.elim (fun heq => heq ▸ hu) id, Or.inr⟩

theorem monotone : ∀ us vs o p, propose us = some o → us ⊆ vs → propose vs = some p → o = p := by
  intro us vs o p hu hsub hv
  rcases (unique us o).mp hu with ⟨_, ⟨hus, _, _⟩, huniq⟩
  rcases (unique vs p).mp hv with ⟨_, ⟨_, hrole, hall⟩, _⟩
  have helig : Eligible us p := ⟨hus, hrole, fun u hmem => hall u (hsub hmem)⟩
  exact (huniq p helig).symm

theorem stop : ∀ us (u : Use), u ∈ us → (u.ref.role = "" ∨
    (∃ d s, resolve u.chain u.ref = .found d s) ∨
    (∃ d, resolve u.chain u.ref = .ambiguous d)) → propose us = none := by
  intro us u hu hbad
  have hcoh : coherent us = false := by
    cases h : coherent us with
    | false => rfl
    | true =>
      exfalso
      have hbr : broken u = true := by
        simp only [coherent, List.all_eq_true, Bool.and_eq_true] at h
        exact (h u hu).1
      unfold broken at hbr
      rw [Bool.and_eq_true, bne_iff_ne] at hbr
      rcases hbad with hrole | ⟨d, s, hres⟩ | ⟨d, hres⟩
      · exact hbr.1 hrole
      · simp [hres] at hbr
      · simp [hres] at hbr
  simp [propose, hcoh]

theorem preserve : ∀ us o, propose us = some o → ∀ u ∈ us,
    ∃ s, resolve u.chain ⟨o.role,u.ref.col⟩ = .found 0 s ∧ s.origin = o.origin ∧
      u.ref.col ∈ s.cols ∧ u.ref.role ≠ o.role := by
  intro us o hprop u hu
  rcases (unique us o).mp hprop with ⟨_, ⟨_, _, hall⟩, _⟩
  rcases hall u hu with ⟨s, hres, hown⟩
  refine ⟨s, hres, congrArg Owner.origin hown, (resolve_found_zero hres).2.2, ?_⟩
  intro hrole
  have href : (⟨o.role, u.ref.col⟩ : Ref) = u.ref := by
    cases hr : u.ref with
    | mk r c =>
      simp only [hr] at hrole
      simp [hrole]
  rw [href] at hres
  have hnone := stop us u hu (Or.inr (Or.inl ⟨0, s, hres⟩))
  rw [hnone] at hprop
  cases hprop

theorem earlyAmbiguity : ∃ u v o, (choicesAt u).length ≥ 2 ∧ (choicesAt v).length ≥ 2 ∧
    propose [u,v] = some o := by
  let sA : Source := ⟨"a", ["c"], "oa"⟩
  let sB : Source := ⟨"b", ["c"], "ob"⟩
  let sC : Source := ⟨"d", ["c"], "od"⟩
  refine ⟨⟨[[sA, sB]], ⟨"x", "c"⟩⟩, ⟨[[sA, sC]], ⟨"x", "c"⟩⟩, ⟨"a", "oa"⟩, ?_⟩
  decide

theorem aliasCollision : ∃ u v o p, propose [u] = some o ∧ propose [v] = some p ∧
    o.role = p.role ∧ o.origin ≠ p.origin ∧ coherent [u,v] ∧ propose [u,v] = none := by
  refine ⟨⟨[[⟨"a", ["c"], "o1"⟩]], ⟨"x", "c"⟩⟩, ⟨[[⟨"a", ["c"], "o2"⟩]], ⟨"x", "c"⟩⟩,
    ⟨"a", "o1"⟩, ⟨"a", "o2"⟩, ?_⟩
  decide

theorem targets : Goals :=
  ⟨localExact, intersection, distinct, distributed, unique, orderFree, duplicate, monotone,
    stop, preserve, earlyAmbiguity, aliasCollision⟩

end Evidence.Binding.Proof
