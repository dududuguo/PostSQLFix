import Evidence.Gate
import Evidence.Work.Authority
set_option autoImplicit false
namespace Evidence.Auth.GProof
open Suite Suite.Bag

private lemma mapM_option_eq_some {α β : Type} (f : α → Option β) :
    ∀ (xs : List α) (ys : List β),
      xs.mapM f = some ys ↔ List.Forall₂ (fun x y => f x = some y) xs ys
  | [], ys => by
    cases ys with
    | nil => simp
    | cons y ys => simp
  | x :: xs, ys => by
    simp only [List.mapM_cons, bind, pure, Option.bind_eq_some_iff, Option.some.injEq]
    constructor
    · rintro ⟨y, hy, ys', hxs, rfl⟩
      exact List.Forall₂.cons hy ((mapM_option_eq_some f xs ys').mp hxs)
    · intro h
      cases h with
      | cons hy htl =>
        exact ⟨_, hy, _, (mapM_option_eq_some f xs _).mpr htl, rfl⟩

private lemma mapM_option_isSome {α β : Type} (f : α → Option β) :
    ∀ (xs : List α), (xs.mapM f).isSome = true ↔ ∀ x ∈ xs, (f x).isSome = true
  | [] => by
    simp
  | x :: xs => by
    simp only [List.mapM_cons, bind, pure, List.mem_cons, forall_eq_or_imp]
    cases hx : f x with
    | none =>
      simp
    | some y =>
      simp only [Option.bind_some, Option.isSome_some, true_and]
      cases hxs : xs.mapM f with
      | none =>
        simp only [Option.bind_none, Option.isSome_none, Bool.false_eq_true, false_iff]
        intro hall
        have := (mapM_option_isSome f xs).mpr hall
        rw [hxs] at this
        cases this
      | some ys =>
        simp only [Option.bind_some, Option.isSome_some, true_iff]
        exact (mapM_option_isSome f xs).mp (by rw [hxs]; rfl)

private lemma forall₂_mem_right {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : List.Forall₂ R xs ys) : ∀ y ∈ ys, ∃ x ∈ xs, R x y := by
  induction h with
  | nil =>
    intro y hy
    cases hy
  | cons hxy _ ih =>
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact ⟨_, List.mem_cons_self, hxy⟩
    · rcases ih y hy' with ⟨x, hx, hr⟩
      exact ⟨x, List.mem_cons_of_mem _ hx, hr⟩

private lemma forall₂_mem_left {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : List.Forall₂ R xs ys) : ∀ x ∈ xs, ∃ y ∈ ys, R x y := by
  induction h with
  | nil =>
    intro x hx
    cases hx
  | cons hxy _ ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact ⟨_, List.mem_cons_self, hxy⟩
    · rcases ih x hx' with ⟨y, hy, hr⟩
      exact ⟨y, List.mem_cons_of_mem _ hy, hr⟩

private lemma checkJob_some (b : Book) (E : Environment) (id : Nat) (s : Session) (j : Job)
    (e : Test Nat Nat) :
    checkJob b E id s j = some e ↔
      edgeVeto j.2 = some Veto.redirect ∧
      ∃ side, orient j.2 = some side ∧
        issue b (site E id s j.1 j.2 side) (dst j.2 side) = some e := by
  unfold checkJob
  simp only [guard, bind, pure, failure]
  by_cases h1 : (edgeVeto j.2 == some Veto.redirect) = true
  · simp only [h1, ↓reduceIte, Option.bind_some]
    have h1' : edgeVeto j.2 = some Veto.redirect := beq_iff_eq.mp h1
    simp only [h1', true_and, Option.bind_eq_some_iff]
  · simp only [h1, ↓reduceIte, Option.bind_none, reduceCtorEq, false_iff]
    rintro ⟨he, _⟩
    exact h1 (beq_iff_eq.mpr he)

private lemma topology_ne_redirect (l : Link) : topology l ≠ some Veto.redirect := by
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

private lemma edgeVeto_redirect_topology_none (l : Link) (h : edgeVeto l = some Veto.redirect) :
    topology l = none := by
  unfold edgeVeto at h
  cases ht : topology l with
  | none => rfl
  | some v =>
    rw [ht] at h
    simp only [Option.or, Option.some.injEq] at h
    exact absurd (h ▸ ht) (topology_ne_redirect l)

theorem work : ∀ ev q l, (q,l) ∈ jobs ev ↔ q ∈ ev.blocks ∧ l ∈ q.links ∧ ¬ LinkOK l := by
  intro ev q l
  unfold jobs
  simp only [List.mem_flatMap, List.mem_map, List.mem_filter, Prod.mk.injEq]
  constructor
  · rintro ⟨q', hq', l', ⟨hl', hvis⟩, rfl, rfl⟩
    refine ⟨hq', hl', ?_⟩
    intro hok
    have hnone : edgeVeto l' = none := (Suite.Lab.Boundary.edge l').mpr hok
    rw [hnone] at hvis
    cases hvis
  · rintro ⟨hq, hl, hnok⟩
    refine ⟨q, hq, l, ⟨hl, ?_⟩, rfl, rfl⟩
    cases hv : edgeVeto l with
    | none => exact absurd ((Suite.Lab.Boundary.edge l).mp hv) hnok
    | some _ => rfl

theorem exact : ∀ b E id s t, (collect b E id s t).isSome ↔
    ∃ ev, E.compile s.current t = some ev ∧ ∀ j ∈ jobs ev, (checkJob b E id s j).isSome := by
  intro b E id s t
  unfold collect
  cases hc : E.compile s.current t with
  | none =>
    simp
  | some ev =>
    simp only [bind, Option.bind_some, Option.some.injEq, exists_eq_left']
    exact mapM_option_isSome (checkJob b E id s) (jobs ev)

theorem provenance : ∀ b E id s t qs, collect b E id s t = some qs → ∀ e,
    e ∈ qs ↔ ∃ ev, E.compile s.current t = some ev ∧
      ∃ j ∈ jobs ev, checkJob b E id s j = some e := by
  intro b E id s t qs hcol e
  unfold collect at hcol
  simp only [bind, Option.bind_eq_some_iff] at hcol
  rcases hcol with ⟨ev, hev, hmap⟩
  have hf2 := (mapM_option_eq_some (checkJob b E id s) (jobs ev) qs).mp hmap
  constructor
  · intro he
    rcases forall₂_mem_right hf2 e he with ⟨j, hj, hchk⟩
    exact ⟨ev, hev, j, hj, hchk⟩
  · rintro ⟨ev', hev', j, hj, hchk⟩
    have heq : ev' = ev := Option.some.inj (hev'.symm.trans hev)
    subst heq
    rcases forall₂_mem_left hf2 j hj with ⟨e', he', hchk'⟩
    have hee : e' = e := Option.some.inj (hchk'.symm.trans hchk)
    subst hee
    exact he'

theorem noDroppedSites : ∀ b E id s t qs ev, collect b E id s t = some qs →
    E.compile s.current t = some ev → qs.length = (jobs ev).length := by
  intro b E id s t qs ev hcol hev
  unfold collect at hcol
  rw [hev] at hcol
  simp only [bind, Option.bind_some] at hcol
  exact ((mapM_option_eq_some (checkJob b E id s) (jobs ev) qs).mp hcol).length_eq.symm

theorem allCertified : ∀ b E id s t qs, collect b E id s t = some qs →
    certified qs = qs.map Test.label := by
  intro b E id s t qs hcol
  unfold certified
  rw [List.filter_eq_self]
  intro lab _
  rw [List.all_eq_true]
  intro e he
  rcases (provenance b E id s t qs hcol e).mp he with ⟨_, _, j, _, hchk⟩
  rcases (checkJob_some b E id s j e).mp hchk with ⟨_, side, _, hiss⟩
  have hok : evidenceOK e = true := Evidence.Auth.AProof.certifiedTest _ _ _ _ hiss
  simp [hok]

theorem ordinary : ∀ b E id s t ev, E.compile s.current t = some ev →
    (∀ q ∈ ev.blocks, ∀ l ∈ q.links, LinkOK l) → ∀ c ch r,
    gate b E id s t c ch r = admitRoute E ([] : List (Test Nat Nat)) s t c ch r := by
  intro b E id s t ev hev hall c ch r
  have hnil : jobs ev = [] := by
    rw [List.eq_nil_iff_forall_not_mem]
    rintro ⟨q, l⟩ hmem
    rcases (work ev q l).mp hmem with ⟨hq, hl, hnok⟩
    exact hnok (hall q hq l hl)
  have hcol : collect b E id s t = some [] := by
    unfold collect
    rw [hev]
    simp only [bind, Option.bind_some]
    rw [hnil]
    rfl
  unfold gate
  rw [hcol]
  rfl

theorem allBlocks : ∀ b E id s t c ch r u ev, gate b E id s t c ch r = some u →
    E.compile s.current t = some ev → ∀ q ∈ ev.blocks, ∀ l ∈ q.links, ¬ LinkOK l →
    Connect l ∧ ∃ side, orient l = some side ∧
      ∃ e, Justified b (site E id s q l side) (dst l side) e ∧
        ∀ outer, run outer e.expected e.left e.right = run outer e.actual e.left e.right := by
  intro b E id s t c ch r u ev hgate hev q hq l hl hnok
  unfold gate at hgate
  simp only [bind, Option.bind_eq_some_iff] at hgate
  rcases hgate with ⟨qs, hcol, _⟩
  have hmem : (q, l) ∈ jobs ev := (work ev q l).mpr ⟨hq, hl, hnok⟩
  unfold collect at hcol
  rw [hev] at hcol
  simp only [bind, Option.bind_some] at hcol
  have hf2 := (mapM_option_eq_some (checkJob b E id s) (jobs ev) qs).mp hcol
  rcases forall₂_mem_left hf2 (q, l) hmem with ⟨e, _, hchk⟩
  rcases (checkJob_some b E id s (q, l) e).mp hchk with ⟨hedge, side, horient, hiss⟩
  have htop : topology l = none := edgeVeto_redirect_topology_none l hedge
  have hconn : Connect l := by
    rcases (Suite.Lab.Boundary.shape l).mp htop with heq | hc
    · exact absurd (Or.inl heq) hnok
    · exact hc
  exact ⟨hconn, side, horient, e, (Evidence.Auth.AProof.exact _ _ _ _).mp hiss,
    Evidence.Auth.AProof.bags _ _ _ _ hiss⟩

theorem localVeto : ∀ b E id s t ev, E.compile s.current t = some ev →
    ∀ j ∈ jobs ev, checkJob b E id s j = none → ∀ c ch r, gate b E id s t c ch r = none := by
  intro b E id s t ev hev j hj hnone c ch r
  have hcol : collect b E id s t = none := by
    cases hc : collect b E id s t with
    | none => rfl
    | some qs =>
      exfalso
      have hisSome : (collect b E id s t).isSome = true := by rw [hc]; rfl
      rcases (exact b E id s t).mp hisSome with ⟨ev', hev', hall⟩
      have heq : ev' = ev := Option.some.inj (hev'.symm.trans hev)
      subst heq
      have hjSome := hall j hj
      rw [hnone] at hjSome
      cases hjSome
  unfold gate
  rw [hcol]
  rfl

theorem atomicVeto : ∀ b E id s t ev, E.compile s.current t = some ev →
    ∀ q ∈ ev.blocks, ∀ l ∈ q.links, ¬ LinkOK l →
    l.old.lhs ≠ l.next.lhs → l.old.rhs ≠ l.next.rhs →
    ∀ c ch r, gate b E id s t c ch r = none := by
  intro b E id s t ev hev q hq l hl hnok hlhs hrhs c ch r
  have hmem : (q, l) ∈ jobs ev := (work ev q l).mpr ⟨hq, hl, hnok⟩
  have horient : orient l = none := by
    unfold orient
    have hl' : (l.old.lhs == l.next.lhs) = false := beq_false_of_ne hlhs
    have hr' : (l.old.rhs == l.next.rhs) = false := beq_false_of_ne hrhs
    simp [hl', hr']
  have hchk : checkJob b E id s (q, l) = none := by
    unfold checkJob
    simp only [guard, bind, failure]
    split
    · simp [horient]
    · rfl
  exact localVeto b E id s t ev hev (q, l) hmem hchk c ch r

theorem lowering : ∀ b E id s t c ch r u, gate b E id s t c ch r = some u →
    ∃ qs, collect b E id s t = some qs ∧ ∃ bs, bs.Sublist (menuOf E s) ∧
      accept (constrain E qs) s (proposed s t ch bs) r = some u := by
  intro b E id s t c ch r u hgate
  unfold gate at hgate
  simp only [bind, Option.bind_eq_some_iff] at hgate
  rcases hgate with ⟨qs, hcol, hadm⟩
  unfold admitRoute at hadm
  cases hcond : attest s.current t c.layout c.edits c.links && aligned E s t c with
  | false =>
    rw [hcond] at hadm
    cases hadm
  | true =>
    rw [hcond, if_pos rfl] at hadm
    rcases Suite.Lab.Search.noHiddenChoice (constrain E qs) s t ch r u hadm with ⟨bs, hsub, hacc⟩
    exact ⟨qs, hcol, bs, hsub, hacc⟩

theorem noSideDoor : ∀ b E id s t c ch r other ch',
    gate b {E with redirects := other} id s t c ch r = gate b E id s t c ch' r := by
  intro b E id s t c ch r other ch'
  have hcol : collect b {E with redirects := other} id s t = collect b E id s t := rfl
  unfold gate
  rw [hcol]
  cases collect b E id s t with
  | none => rfl
  | some qs =>
    simp only [bind, Option.bind_some]
    rw [Suite.Lab.Certified.ignoreUntrusted E qs s t c ch r other,
      Suite.Lab.Certified.noPrivilege E qs s t c ch ch' r]

theorem frame : ∀ b E id s t c ch r u, gate b E id s t c ch r = some u →
    u.current = t ∧ u.initial = s.initial ∧
    ∀ p, image s.current p ≠ image u.current p ↔ ∃ x ∈ c.edits, x.addr = p := by
  intro b E id s t c ch r u hgate
  unfold gate at hgate
  simp only [bind, Option.bind_eq_some_iff] at hgate
  rcases hgate with ⟨qs, _, hadm⟩
  have hedits := Suite.Lab.Certified.noHiddenEdits E qs s t c ch r u hadm
  unfold admitRoute at hadm
  cases hcond : attest s.current t c.layout c.edits c.links && aligned E s t c with
  | false =>
    rw [hcond] at hadm
    cases hadm
  | true =>
    rw [hcond, if_pos rfl] at hadm
    rcases Suite.Lab.Search.noReplayDrift (constrain E qs) s t ch r u hadm with ⟨hcur, hinit⟩
    exact ⟨hcur, hinit, hedits⟩

theorem targets : GateGoals :=
  ⟨work, exact, provenance, noDroppedSites, allCertified, ordinary, allBlocks,
    atomicVeto, localVeto, lowering, noSideDoor, frame⟩

end Evidence.Auth.GProof
