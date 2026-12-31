import Evidence.Ceiling
set_option autoImplicit false
namespace Evidence.Ceiling.Proof
open Suite

private theorem orient_eq_false (l : Link) :
    Auth.orient l = some false ↔ l.old.lhs ≠ l.next.lhs ∧ l.old.rhs = l.next.rhs := by
  unfold Auth.orient
  by_cases h1 : l.old.lhs ≠ l.next.lhs ∧ l.old.rhs = l.next.rhs
  · simp [h1.1, h1.2]
  · have hb : (l.old.lhs != l.next.lhs && l.old.rhs == l.next.rhs) = false := by
      rw [Bool.and_eq_false_iff]
      by_cases hl : l.old.lhs = l.next.lhs
      · left; simp [hl]
      · right
        have hr : l.old.rhs ≠ l.next.rhs := fun hr => h1 ⟨hl, hr⟩
        simp [hr]
    simp only [hb, Bool.false_eq_true, ↓reduceIte, h1, iff_false]
    split <;> simp

private theorem orient_eq_true (l : Link) :
    Auth.orient l = some true ↔ l.old.rhs ≠ l.next.rhs ∧ l.old.lhs = l.next.lhs := by
  unfold Auth.orient
  by_cases h1 : l.old.lhs ≠ l.next.lhs ∧ l.old.rhs = l.next.rhs
  · have hb : (l.old.lhs != l.next.lhs && l.old.rhs == l.next.rhs) = true := by
      simp [h1.1, h1.2]
    simp only [hb, ↓reduceIte, Option.some.injEq, Bool.false_eq_true, false_iff]
    intro h2
    exact h1.1 h2.2
  · have hb1 : (l.old.lhs != l.next.lhs && l.old.rhs == l.next.rhs) = false := by
      rw [Bool.and_eq_false_iff]
      by_cases hl : l.old.lhs = l.next.lhs
      · left; simp [hl]
      · right
        have hr : l.old.rhs ≠ l.next.rhs := fun hr => h1 ⟨hl, hr⟩
        simp [hr]
    simp only [hb1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : l.old.rhs ≠ l.next.rhs ∧ l.old.lhs = l.next.lhs
    · simp [h2.1, h2.2]
    · have hb2 : (l.old.rhs != l.next.rhs && l.old.lhs == l.next.lhs) = false := by
        rw [Bool.and_eq_false_iff]
        by_cases hr : l.old.rhs = l.next.rhs
        · left; simp [hr]
        · right
          have hl : l.old.lhs ≠ l.next.lhs := fun hl => h2 ⟨hr, hl⟩
          simp [hl]
      simp [hb2, h2]

theorem required : ∀ db ps q l p, extended db ps q → l ∈ q.links → demand db l = some p → p ∈ ps := by
  intro db ps q l p hext hl hdem
  unfold demand at hdem
  cases hveto : (edgeVeto l).isNone with
  | true =>
    rw [hveto, if_pos rfl] at hdem
    cases hdem
  | false =>
    rw [hveto, if_neg Bool.false_ne_true] at hdem
    have hnok : ¬ LinkOK l := by
      intro hok
      have hnone : edgeVeto l = none := (Suite.Lab.Boundary.edge l).mpr hok
      rw [hnone] at hveto
      cases hveto
    have hroute : Route db ps q.sources l := by
      rcases ((Suite.Lab.Boundary.full db ps q).mp hext).2 l hl with hok | hr
      · exact absurd hok hnok
      · exact hr
    cases hor : Auth.orient l with
    | none =>
      rw [hor] at hdem
      cases hdem
    | some side =>
      cases side with
      | false =>
        rw [hor] at hdem
        have hp : p = ⟨db, l.block, l.ordinal, l.old.lhs, l.next.lhs, l.old.rhs⟩ :=
          (Option.some.inj hdem).symm
        rcases (orient_eq_false l).mp hor with ⟨hlne, _⟩
        rcases hroute.2 with hs | hs
        · rw [hp]
          exact hs.2.2.2.2.2.2.1
        · exact absurd hs.1 hlne
      | true =>
        rw [hor] at hdem
        have hp : p = ⟨db, l.block, l.ordinal, l.old.rhs, l.next.rhs, l.old.lhs⟩ :=
          (Option.some.inj hdem).symm
        rcases (orient_eq_true l).mp hor with ⟨hrne, _⟩
        rcases hroute.2 with hs | hs
        · exact absurd hs.1 hrne
        · rw [hp]
          exact hs.2.2.2.2.2.2.1

theorem minimal : ∀ db ps qs, (∀ q ∈ qs, extended db ps q = true) → needs db qs ⊆ ps := by
  intro db ps qs hqs p hp
  unfold needs at hp
  rw [List.mem_eraseDups, List.mem_filterMap] at hp
  rcases hp with ⟨l, hl, hdem⟩
  rw [List.mem_flatMap] at hl
  rcases hl with ⟨q, hq, hlq⟩
  exact required db ps q l p (hqs q hq) hlq hdem

theorem reduce : ∀ db ps qs, (∀ q ∈ qs, extended db ps q = true) →
    ∀ rs, needs db qs ⊆ rs → rs ⊆ ps → ∀ q ∈ qs, extended db rs q = true := by
  intro db ps qs hqs rs hneed hsub q hq
  rcases (Suite.Lab.Boundary.full db ps q).mp (hqs q hq) with ⟨hedits, hlinks⟩
  refine (Suite.Lab.Boundary.full db rs q).mpr ⟨hedits, fun l hl => ?_⟩
  by_cases hok : LinkOK l
  · exact Or.inl hok
  · have hveto : (edgeVeto l).isNone = false := by
      cases hv : edgeVeto l with
      | none => exact absurd ((Suite.Lab.Boundary.edge l).mp hv) hok
      | some _ => rfl
    rcases hlinks l hl with hok' | ⟨hconn, hside⟩
    · exact absurd hok' hok
    · refine Or.inr ⟨hconn, ?_⟩
      rcases hside with hs | hs
      · left
        rcases hs with ⟨hr, hrole, hvis, hnv, hvc, hvb, _, huniq⟩
        have hlne : l.old.lhs ≠ l.next.lhs := fun heq => hrole (congrArg Ref.role heq)
        have hor : Auth.orient l = some false := (orient_eq_false l).mpr ⟨hlne, hr⟩
        have hdem : demand db l = some ⟨db, l.block, l.ordinal, l.old.lhs, l.next.lhs, l.old.rhs⟩ := by
          unfold demand
          rw [hveto, if_neg Bool.false_ne_true, hor]
        have hmem : (⟨db, l.block, l.ordinal, l.old.lhs, l.next.lhs, l.old.rhs⟩ : Permit) ∈ needs db qs := by
          unfold needs
          rw [List.mem_eraseDups, List.mem_filterMap]
          exact ⟨l, List.mem_flatMap.mpr ⟨q, hq, hl⟩, hdem⟩
        exact ⟨hr, hrole, hvis, hnv, hvc, hvb, hneed hmem,
          fun y hy => huniq y (hsub hy)⟩
      · right
        rcases hs with ⟨hl', hrole, hvis, hnv, hvc, hvb, _, huniq⟩
        have hrne : l.old.rhs ≠ l.next.rhs := fun heq => hrole (congrArg Ref.role heq)
        have hor : Auth.orient l = some true := (orient_eq_true l).mpr ⟨hrne, hl'⟩
        have hdem : demand db l = some ⟨db, l.block, l.ordinal, l.old.rhs, l.next.rhs, l.old.lhs⟩ := by
          unfold demand
          rw [hveto, if_neg Bool.false_ne_true, hor]
        have hmem : (⟨db, l.block, l.ordinal, l.old.rhs, l.next.rhs, l.old.lhs⟩ : Permit) ∈ needs db qs := by
          unfold needs
          rw [List.mem_eraseDups, List.mem_filterMap]
          exact ⟨l, List.mem_flatMap.mpr ⟨q, hq, hl⟩, hdem⟩
        exact ⟨hl', hrole, hvis, hnv, hvc, hvb, hneed hmem,
          fun y hy => huniq y (hsub hy)⟩

theorem exact : ∀ db qs, possible db qs = true ↔ ∃ ps, ∀ q ∈ qs, extended db ps q = true := by
  intro db qs
  constructor
  · intro hpos
    unfold possible at hpos
    rw [List.all_eq_true] at hpos
    exact ⟨needs db qs, hpos⟩
  · rintro ⟨ps, hps⟩
    unfold possible
    rw [List.all_eq_true]
    exact reduce db ps qs hps (needs db qs) (List.Subset.refl _) (minimal db ps qs hps)

theorem uniqueMinimum : ∀ db qs ps, (∀ q ∈ qs, extended db ps q = true) →
    (∀ rs, (∀ q ∈ qs, extended db rs q = true) → ps ⊆ rs) →
    ∀ p, p ∈ ps ↔ p ∈ needs db qs := by
  intro db qs ps hps hmin p
  have hsub1 : needs db qs ⊆ ps := minimal db ps qs hps
  have hpos : possible db qs = true := (exact db qs).mpr ⟨ps, hps⟩
  unfold possible at hpos
  rw [List.all_eq_true] at hpos
  have hsub2 : ps ⊆ needs db qs := hmin (needs db qs) hpos
  exact ⟨fun hp => hsub2 hp, fun hp => hsub1 hp⟩

theorem downward : ∀ db qs rs, possible db qs → rs ⊆ qs → possible db rs = true := by
  intro db qs rs hpos hsub
  unfold possible at hpos
  rw [List.all_eq_true] at hpos
  exact (exact db rs).mpr ⟨needs db qs, fun q hq => hpos q (hsub hq)⟩

theorem noRepair : ∀ b (E : Environment) id (s : Session) t (ev : Suite.Evidence), E.compile s.current t = some ev → possible E.snapshot ev.blocks = false →
    ∀ c ch r, Auth.gate b E id s t c ch r = none := by
  intro b E id s t ev hev hpos c ch r
  cases hgate : Auth.gate b E id s t c ch r with
  | none => rfl
  | some u =>
    exfalso
    unfold Auth.gate at hgate
    simp only [bind, Option.bind_eq_some_iff] at hgate
    rcases hgate with ⟨qs, _, hroute⟩
    unfold admitRoute at hroute
    split at hroute
    · rcases Suite.Lab.Search.noHiddenChoice (constrain E qs) s t ch r u hroute with ⟨bs, _, hacc⟩
      rcases (Suite.Lab.Integration.accept_some (constrain E qs) s (proposed s t ch bs) r u).mp hacc with
        ⟨v, hsp, _⟩
      rcases Suite.Lab.Integration.stagePlan_commit (constrain E qs) s (proposed s t ch bs) v hsp with
        ⟨a, bAn, ev', _, _, _, hev', hst, _, _⟩
      have heveq : ev' = ev := Option.some.inj (hev'.symm.trans hev)
      subst heveq
      unfold structural at hst
      simp only [Bool.and_eq_true, List.all_eq_true] at hst
      have hall : ∀ q ∈ ev'.blocks, extended E.snapshot (constrain E qs).redirects q = true := by
        intro q hq
        have hcb := hst.1.2 q hq
        unfold checkBlock at hcb
        exact (Bool.and_eq_true _ _).mp hcb |>.1
      have htrue : possible E.snapshot ev'.blocks = true :=
        (exact E.snapshot ev'.blocks).mpr ⟨(constrain E qs).redirects, hall⟩
      rw [hpos] at htrue
      cases htrue
    · cases hroute

theorem ordinary : ∀ db qs, (possible db qs = true ∧ needs db qs = []) ↔ ∀ q ∈ qs, Ordinary q := by
  intro db qs
  constructor
  · rintro ⟨hpos, hnil⟩ q hq
    unfold possible at hpos
    rw [hnil, List.all_eq_true] at hpos
    exact (Suite.Lab.Boundary.exact q).mp ((Suite.Lab.Boundary.empty db q).mp (hpos q hq))
  · intro hord
    have hnil : needs db qs = [] := by
      rw [List.eq_nil_iff_forall_not_mem]
      intro p hp
      unfold needs at hp
      rw [List.mem_eraseDups, List.mem_filterMap] at hp
      rcases hp with ⟨l, hl, hdem⟩
      rw [List.mem_flatMap] at hl
      rcases hl with ⟨q, hq, hlq⟩
      have hnone : edgeVeto l = none := (Suite.Lab.Boundary.edge l).mpr ((hord q hq).1 l hlq)
      unfold demand at hdem
      rw [hnone] at hdem
      cases hdem
    refine ⟨?_, hnil⟩
    unfold possible
    rw [hnil, List.all_eq_true]
    intro q hq
    exact (Suite.Lab.Boundary.empty db q).mpr ((Suite.Lab.Boundary.exact q).mpr (hord q hq))

private def refX : Ref := ⟨"x", "missing"⟩
private def refZ : Ref := ⟨"z", "fk"⟩
private def refW : Ref := ⟨"w", "fk"⟩
private def refY : Ref := ⟨"y", "id"⟩
private def sampleSources : Level :=
  [⟨"x", ["fk"], "A"⟩, ⟨"z", ["fk"], "B"⟩, ⟨"w", ["fk"], "D"⟩, ⟨"y", ["id"], "C"⟩]
private def sampleLink (r : Ref) : Link :=
  ⟨0, 1, ["0"], ["1"], ["x", "z", "w", "y"], "y", ⟨refX, refY⟩, ⟨r, refY⟩⟩
private def sampleReq (r : Ref) : Request :=
  ⟨sampleSources, [sampleLink r], []⟩

theorem incompatible : ∃ a b, possible 0 [a] = true ∧ possible 0 [b] = true ∧
    possible 0 [a,b] = false := by
  refine ⟨sampleReq refZ, sampleReq refW, ?_, ?_, ?_⟩ <;> decide

theorem insufficient : ∃ q, possible 0 [q] = true ∧ extended 0 [] q = false := by
  refine ⟨sampleReq refZ, ?_, ?_⟩ <;> decide

theorem targets : Goals :=
  ⟨required, minimal, reduce, exact, uniqueMinimum, downward, noRepair, ordinary, incompatible, insufficient⟩

end Evidence.Ceiling.Proof
