import Suite.Boundary
set_option autoImplicit false
namespace Suite.Lab.Boundary

private theorem option_or_eq_none {α : Type} (a b : Option α) :
    a.or b = none ↔ a = none ∧ b = none := by
  cases a <;> simp

private theorem pinned_iff (l : Link) (x y : Ref) :
    pinned l x y = true ↔ (x.role ∈ l.visible → x.role = y.role) := by
  simp only [pinned, Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
    List.contains_iff_mem, beq_iff_eq]
  tauto

private theorem fixed_iff (l : Link) :
    (pinned l l.old.lhs l.next.lhs && pinned l l.old.rhs l.next.rhs) = true ↔ Fixed l := by
  simp only [Bool.and_eq_true, pinned_iff, Fixed]

private theorem topology_ne_redirect (l : Link) : topology l ≠ some .redirect := by
  unfold topology
  split
  · decide
  · split
    · decide
    · split
      · decide
      · split
        · decide
        · split
          · decide
          · decide

private theorem edgeVeto_eq_redirect (l : Link) :
    edgeVeto l = some .redirect ↔ topology l = none ∧ ¬ Fixed l := by
  unfold edgeVeto
  cases ht : topology l with
  | none =>
    simp only [Option.or, true_and]
    rw [← fixed_iff]
    cases hp : pinned l l.old.lhs l.next.lhs && pinned l l.old.rhs l.next.rhs <;> simp
  | some v =>
    have hne : v ≠ .redirect := fun h => topology_ne_redirect l (h ▸ ht)
    simp [Option.or, hne]

private theorem nodup_eraseDups {α : Type} [BEq α] [LawfulBEq α] :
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

private theorem nodup_eq_singleton {α : Type} {xs : List α} {y : α} (hnd : xs.Nodup) :
    xs = [y] ↔ y ∈ xs ∧ ∀ z ∈ xs, z = y := by
  constructor
  · rintro rfl
    simp
  · rintro ⟨hy, hall⟩
    cases xs with
    | nil => simp at hy
    | cons a tl =>
      have ha : a = y := hall a (by simp)
      cases tl with
      | nil => rw [ha]
      | cons b rest =>
        have hb : b = y := hall b (by simp)
        subst ha
        subst hb
        exact absurd List.mem_cons_self (List.nodup_cons.mp hnd).1

theorem first : ∀ {α : Type} (f : α → Option Veto) xs,
    firstVeto f xs = none ↔ ∀ x ∈ xs, f x = none := by
  intro α f xs
  induction xs with
  | nil => simp [firstVeto]
  | cons x xs ih =>
    simp only [firstVeto, option_or_eq_none, ih, List.mem_cons, forall_eq_or_imp]

theorem reason : ∀ {α : Type} (f : α → Option Veto) xs v, firstVeto f xs = some v ↔
    ∃ pre : List α, ∃ x post, xs = pre ++ x::post ∧ (∀ y ∈ pre, f y = none) ∧ f x = some v := by
  intro α f xs v
  induction xs with
  | nil =>
    simp only [firstVeto, reduceCtorEq, false_iff]
    rintro ⟨pre, x, post, h, _, _⟩
    cases pre <;> simp at h
  | cons a xs ih =>
    simp only [firstVeto]
    cases ha : f a with
    | none =>
      simp only [Option.or, ih]
      constructor
      · rintro ⟨pre, x, post, hxs, hpre, hx⟩
        refine ⟨a :: pre, x, post, ?_, ?_, hx⟩
        · simp [hxs]
        · intro y hy
          rcases List.mem_cons.mp hy with rfl | hy'
          · exact ha
          · exact hpre y hy'
      · rintro ⟨pre, x, post, hcons, hpre, hx⟩
        cases pre with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at hcons
          rcases hcons with ⟨rfl, _⟩
          rw [ha] at hx
          cases hx
        | cons p pre' =>
          simp only [List.cons_append, List.cons.injEq] at hcons
          rcases hcons with ⟨rfl, hxs⟩
          exact ⟨pre', x, post, hxs, fun y hy => hpre y (List.mem_cons_of_mem _ hy), hx⟩
    | some w =>
      simp only [Option.or, Option.some.injEq]
      constructor
      · rintro rfl
        exact ⟨[], a, xs, rfl, (fun _ h => nomatch h), ha⟩
      · rintro ⟨pre, x, post, hcons, hpre, hx⟩
        cases pre with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at hcons
          rcases hcons with ⟨rfl, _⟩
          rw [ha] at hx
          exact Option.some.inj hx
        | cons p pre' =>
          simp only [List.cons_append, List.cons.injEq] at hcons
          rcases hcons with ⟨rfl, _⟩
          have hnone := hpre a List.mem_cons_self
          rw [ha] at hnone
          cases hnone

theorem append : ∀ {α : Type} (f : α → Option Veto) xs ys,
    firstVeto f (xs ++ ys) = (firstVeto f xs).or (firstVeto f ys) := by
  intro α f xs ys
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, firstVeto, ih]
    cases f x <;> rfl

theorem valid : ∀ s r, localBound s r = true ↔ ValidRole s r := by
  intro s r
  simp only [localBound, ValidRole, Bool.and_eq_true, bne_iff_ne, List.any_eq_true,
    beq_iff_eq, List.contains_iff_mem]

theorem edit : ∀ s e, editVeto s e = none ↔ EditOK s e := by
  intro s e
  unfold editVeto EditOK
  by_cases h1 : e.old = e.next
  · simp [h1]
  · have h1b : (e.old == e.next) = false := beq_false_of_ne h1
    simp only [h1b, Bool.false_eq_true, ↓reduceIte, h1, false_or]
    cases h2 : localBound s e.old with
    | true =>
      have hv : ValidRole s e.old := (valid s e.old).mp h2
      simp [hv]
    | false =>
      have hnv : ¬ ValidRole s e.old := fun hv => by
        rw [(valid s e.old).mpr hv] at h2
        cases h2
      simp only [Bool.false_eq_true, ↓reduceIte, hnv, not_false_eq_true, true_and]
      cases h3 : localBound s e.next with
      | true =>
        have hv : ValidRole s e.next := (valid s e.next).mp h3
        simp [hv]
      | false =>
        have hnv' : ¬ ValidRole s e.next := fun hv => by
          rw [(valid s e.next).mpr hv] at h3
          cases h3
        simp [hnv']

theorem shape : ∀ l, topology l = none ↔ l.old = l.next ∨ Connect l := by
  intro l
  unfold topology Connect
  by_cases h1 : l.old = l.next
  · simp [h1]
  · have h1b : (l.old == l.next) = false := beq_false_of_ne h1
    simp only [h1b, Bool.false_eq_true, ↓reduceIte, h1, false_or]
    by_cases h2 : l.next.lhs.role = "" ∨ l.next.rhs.role = ""
    · have h2b : (l.next.lhs.role == "" || l.next.rhs.role == "") = true := by
        simp [h2]
      simp only [h2b, ↓reduceIte, reduceCtorEq, false_iff]
      intro hc
      rcases h2 with hl | hr
      · exact hc.1 hl
      · exact hc.2.1 hr
    · push Not at h2
      have h2b : (l.next.lhs.role == "" || l.next.rhs.role == "") = false := by
        simp [h2.1, h2.2]
      simp only [h2b, Bool.false_eq_true, ↓reduceIte, h2.1, h2.2, ne_eq, not_false_eq_true,
        true_and]
      by_cases h3 : l.next.lhs.role = l.next.rhs.role
      · simp [h3]
      · have h3b : (l.next.lhs.role == l.next.rhs.role) = false := beq_false_of_ne h3
        simp only [h3b, Bool.false_eq_true, ↓reduceIte, h3, not_false_eq_true, true_and]
        by_cases h4 : l.next.lhs.role ∈ l.visible ∧ l.next.rhs.role ∈ l.visible
        · have h4b : (!l.visible.contains l.next.lhs.role || !l.visible.contains l.next.rhs.role) = false := by
            simp [h4.1, h4.2]
          simp only [h4b, Bool.false_eq_true, ↓reduceIte, h4.1, h4.2, true_and]
          by_cases h5 : l.introduced = l.next.lhs.role ∨ l.introduced = l.next.rhs.role
          · have h5b : (l.introduced != l.next.lhs.role && l.introduced != l.next.rhs.role) = false := by
              rcases h5 with hl | hr
              · simp [hl]
              · simp [hr]
            simp [h5b, h5]
          · push Not at h5
            have h5b : (l.introduced != l.next.lhs.role && l.introduced != l.next.rhs.role) = true := by
              simp [h5.1, h5.2]
            simp [h5b, h5.1, h5.2]
        · have h4b : (!l.visible.contains l.next.lhs.role || !l.visible.contains l.next.rhs.role) = true := by
            rw [Bool.or_eq_true]
            simp only [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, List.contains_iff_mem]
            tauto
          simp only [h4b, ↓reduceIte, reduceCtorEq, false_iff]
          intro hc
          exact h4 ⟨hc.1, hc.2.1⟩

theorem edge : ∀ l, edgeVeto l = none ↔ LinkOK l := by
  intro l
  unfold edgeVeto LinkOK
  rw [option_or_eq_none, shape]
  have hif : (if pinned l l.old.lhs l.next.lhs && pinned l l.old.rhs l.next.rhs then none else some Veto.redirect) = none ↔ Fixed l := by
    rw [← fixed_iff]
    cases pinned l l.old.lhs l.next.lhs && pinned l l.old.rhs l.next.rhs <;> simp
  rw [hif]
  constructor
  · rintro ⟨heq | hc, hf⟩
    · exact Or.inl heq
    · exact Or.inr ⟨hc, hf⟩
  · rintro (heq | ⟨hc, hf⟩)
    · refine ⟨Or.inl heq, ?_⟩
      simp [Fixed, heq]
    · exact ⟨Or.inr hc, hf⟩

theorem exact : ∀ q, boundary q = none ↔ Ordinary q := by
  intro q
  unfold boundary Ordinary
  rw [option_or_eq_none, first, first]
  simp only [edge, edit]

theorem priority : ∀ q v, firstVeto edgeVeto q.links = some v → boundary q = some v := by
  intro q v h
  unfold boundary
  rw [h]
  rfl

theorem noInvalidHop : ∀ q e, boundary q = none → e ∈ q.edits → e.old ≠ e.next →
    ¬ ValidRole q.sources e.old ∧ ValidRole q.sources e.next := by
  intro q e hb he hne
  have hok : EditOK q.sources e := ((exact q).mp hb).2 e he
  rcases hok with heq | hvalid
  · exact absurd heq hne
  · exact hvalid

theorem links : ∀ q l, boundary q = none → l ∈ q.links → l.old ≠ l.next → Connect l ∧ Fixed l := by
  intro q l hb hl hne
  have hok : LinkOK l := ((exact q).mp hb).1 l hl
  rcases hok with heq | hcf
  · exact absurd heq hne
  · exact hcf

theorem permitExact : ∀ db ps l x b y, y ∈ menu db ps l x b ↔ Supported db ps l x b y := by
  intro db ps l x b y
  unfold menu Supported
  rw [List.mem_eraseDups, List.mem_map]
  constructor
  · rintro ⟨p, hp, rfl⟩
    rw [List.mem_filter] at hp
    rcases hp with ⟨hmem, hcond⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at hcond
    rcases hcond with ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
    cases p
    simp only at h1 h2 h3 h4 h5
    subst h1; subst h2; subst h3; subst h4; subst h5
    exact hmem
  · intro hmem
    refine ⟨Permit.mk db l.block l.ordinal x y b, ?_, rfl⟩
    rw [List.mem_filter]
    exact ⟨hmem, by simp⟩

theorem unique : ∀ db ps l x b y, menu db ps l x b = [y] ↔
    Supported db ps l x b y ∧ ∀ z, Supported db ps l x b z → z = y := by
  intro db ps l x b y
  have hnd : (menu db ps l x b).Nodup := nodup_eraseDups _
  rw [nodup_eq_singleton hnd]
  simp only [permitExact]

theorem independent : ∀ db (ps qs : List Permit) l x b, ps.Perm qs →
    ∀ y, menu db ps l x b = [y] ↔ menu db qs l x b = [y] := by
  intro db ps qs l x b hperm y
  simp only [unique, Supported, hperm.mem_iff]

private theorem sideOK_iff (db : Nat) (ps : List Permit) (ss : Level) (l : Link) (a b c d : Ref) :
    sideOK db ps ss l a b c d = true ↔ OneSide db ps ss l a b c d := by
  unfold sideOK OneSide
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, List.contains_iff_mem,
    Bool.not_eq_true', Bool.eq_false_iff, ne_eq, valid, unique]
  tauto

theorem route : ∀ db ps ss l, redirect db ps ss l = true ↔ Route db ps ss l := by
  intro db ps ss l
  unfold redirect Route
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, edgeVeto_eq_redirect, sideOK_iff]
  constructor
  · rintro ⟨⟨htop, hnf⟩, hside⟩
    refine ⟨?_, hside⟩
    rcases (shape l).mp htop with heq | hc
    · exfalso
      apply hnf
      simp [Fixed, heq]
    · exact hc
  · rintro ⟨hc, hside⟩
    refine ⟨⟨(shape l).mpr (Or.inr hc), ?_⟩, hside⟩
    intro hf
    rcases hside with hs | hs
    · exact hs.2.1 (hf.1 hs.2.2.1)
    · exact hs.2.1 (hf.2 hs.2.2.1)

theorem full : ∀ db ps q, extended db ps q = true ↔
    (∀ e ∈ q.edits, EditOK q.sources e) ∧
    (∀ l ∈ q.links, LinkOK l ∨ Route db ps q.sources l) := by
  intro db ps q
  unfold extended
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Option.isNone_iff_eq_none,
    edge, route, first, edit]
  exact and_comm

theorem conservative : ∀ db ps q, boundary q = none → extended db ps q = true := by
  intro db ps q hb
  rcases (exact q).mp hb with ⟨hlinks, hedits⟩
  exact (full db ps q).mpr ⟨hedits, fun l hl => Or.inl (hlinks l hl)⟩

theorem empty : ∀ db q, extended db [] q = true ↔ boundary q = none := by
  intro db q
  constructor
  · intro hext
    rcases (full db [] q).mp hext with ⟨hedits, hlinks⟩
    refine (exact q).mpr ⟨?_, hedits⟩
    intro l hl
    rcases hlinks l hl with hok | ⟨_, hs | hs⟩
    · exact hok
    · exact absurd hs.2.2.2.2.2.2.1 (by simp [Supported])
    · exact absurd hs.2.2.2.2.2.2.1 (by simp [Supported])
  · exact conservative db [] q

theorem noDisconnected : ∀ db ps q l, extended db ps q = true → l ∈ q.links →
    l.old ≠ l.next → Connect l := by
  intro db ps q l hext hl hne
  rcases ((full db ps q).mp hext).2 l hl with (heq | ⟨hc, _⟩) | ⟨hc, _⟩
  · exact absurd heq hne
  · exact hc
  · exact hc

theorem separation : ∀ db ps ss l, redirect db ps ss l = true → edgeVeto l = some .redirect := by
  intro db ps ss l h
  unfold redirect at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.1

theorem noDouble : ∀ db ps ss l, redirect db ps ss l = true →
    (l.old.lhs = l.next.lhs ∧ l.old.rhs ≠ l.next.rhs) ∨
    (l.old.rhs = l.next.rhs ∧ l.old.lhs ≠ l.next.lhs) := by
  intro db ps ss l h
  rcases ((route db ps ss l).mp h).2 with hs | hs
  · exact Or.inr ⟨hs.1, fun heq => hs.2.1 (congrArg Ref.role heq)⟩
  · exact Or.inl ⟨hs.1, fun heq => hs.2.1 (congrArg Ref.role heq)⟩

theorem snapshot : ∀ db ps ss l, redirect db ps ss l = true →
    ∃ p ∈ ps, p.snapshot = db ∧ p.block = l.block ∧ p.ordinal = l.ordinal := by
  intro db ps ss l h
  rcases ((route db ps ss l).mp h).2 with hs | hs
  · exact ⟨Permit.mk db l.block l.ordinal l.old.lhs l.next.lhs l.old.rhs,
      hs.2.2.2.2.2.2.1, rfl, rfl, rfl⟩
  · exact ⟨Permit.mk db l.block l.ordinal l.old.rhs l.next.rhs l.old.lhs,
      hs.2.2.2.2.2.2.1, rfl, rfl, rfl⟩

theorem targets : BoundaryTargets :=
  ⟨first, reason, append, valid, edit, shape, edge, exact, priority, noInvalidHop, links,
   permitExact, unique, independent, route, full, conservative, empty, noDisconnected,
   separation, noDouble, snapshot⟩

end Suite.Lab.Boundary
