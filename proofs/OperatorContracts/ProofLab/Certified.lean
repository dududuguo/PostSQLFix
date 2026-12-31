import Suite.Certified
import ProofLab.Search
import ProofLab.Bags
import ProofLab.Boundary
import ProofLab.Projection
import ProofLab.Integration
set_option autoImplicit false
namespace Suite.Lab.Certified

private theorem aligned_iff (E : Environment) (s : Session) (t : Tree) (c : Certificate) :
    aligned E s t c = true ↔ ∃ ev, E.compile s.current t = some ev ∧ packet c ∈ ev.blocks := by
  unfold aligned
  cases hc : E.compile s.current t with
  | none =>
    simp
  | some ev =>
    simp

private theorem admitRoute_some {L R : Type} {E : Environment} {qs : List (Bag.Test L R)}
    {s : Session} {t : Tree} {c : Certificate} {ch : Channel} {r : Option ProofOfRun}
    {u : Session} (h : admitRoute E qs s t c ch r = some u) :
    attest s.current t c.layout c.edits c.links = true ∧
    u.current = t ∧
    u.initial = s.initial ∧
    ∃ bs, bs.Sublist (menuOf E s) ∧ BlockRel (constrain E qs) bs (packet c) := by
  unfold admitRoute at h
  cases hcond : attest s.current t c.layout c.edits c.links && aligned E s t c with
  | false =>
    rw [hcond] at h
    cases h
  | true =>
    rw [hcond, if_pos rfl] at h
    simp only [Bool.and_eq_true] at hcond
    rcases hcond with ⟨hatt, hal⟩
    rcases (aligned_iff E s t c).mp hal with ⟨ev, hev, hmem⟩
    rcases Lab.Search.noReplayDrift (constrain E qs) s t ch r u h with ⟨hcur, hinit⟩
    rcases Lab.Search.noHiddenChoice (constrain E qs) s t ch r u h with ⟨bs, hsub, hacc⟩
    rcases (Lab.Integration.accept_some (constrain E qs) s (proposed s t ch bs) r u).mp hacc with
      ⟨x, hsp, _⟩
    rcases Lab.Integration.stagePlan_commit (constrain E qs) s (proposed s t ch bs) x hsp with
      ⟨a, b, ev', _, _, _, hev', hst, _, _⟩
    have heq : ev' = ev := Option.some.inj (hev'.symm.trans hev)
    subst heq
    have hSt : Structural (constrain E qs) s.current t a b ev' bs :=
      (Lab.Integration.structuralIff (constrain E qs) s.current t a b ev' bs).mp hst
    exact ⟨hatt, hcur, hinit, bs, hsub, hSt.2.1 (packet c) hmem⟩

theorem acceptance : ∀ {L R} E (qs : List (Bag.Test L R)) s t c ch r,
    (admitRoute E qs s t c ch r).isSome ↔
    Honest s.current t c.layout c.edits c.links ∧
    (∃ ev, E.compile s.current t = some ev ∧ packet c ∈ ev.blocks) ∧
    ∃ bs, FromSource (constrain E qs) s t ch r bs := by
  intro L R E qs s t c ch r
  unfold admitRoute
  cases hcond : attest s.current t c.layout c.edits c.links && aligned E s t c with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Option.isSome_none, false_iff]
    rintro ⟨hHon, hal, _⟩
    have hatt : attest s.current t c.layout c.edits c.links = true :=
      (Lab.Projection.exact s.current t c.layout c.edits c.links).mpr hHon
    have hal' : aligned E s t c = true := (aligned_iff E s t c).mpr hal
    rw [hatt, hal'] at hcond
    cases hcond
  | true =>
    simp only [↓reduceIte]
    simp only [Bool.and_eq_true] at hcond
    have hHon : Honest s.current t c.layout c.edits c.links :=
      (Lab.Projection.exact s.current t c.layout c.edits c.links).mp hcond.1
    have hal : ∃ ev, E.compile s.current t = some ev ∧ packet c ∈ ev.blocks :=
      (aligned_iff E s t c).mp hcond.2
    rw [Lab.Search.soundComplete (constrain E qs) s t ch r]
    exact ⟨fun h => ⟨hHon, hal, h⟩, fun h => h.2.2⟩

theorem ignoreUntrusted : ∀ {L R} E (qs : List (Bag.Test L R)) s t c ch r other,
    admitRoute {E with redirects := other} qs s t c ch r = admitRoute E qs s t c ch r := by
  intro L R E qs s t c ch r other
  rfl

theorem zeroEvidence : ∀ E s t c ch r u,
    admitRoute E ([] : List (Bag.Test Nat Nat)) s t c ch r = some u →
    screened s.current t c.layout c.edits c.links = true := by
  intro E s t c ch r u h
  rcases admitRoute_some h with ⟨hatt, _, _, bs, _, hedits, hlinks⟩
  have hext : extended E.snapshot [] (packet c) = true :=
    (Lab.Boundary.full E.snapshot [] (packet c)).mpr
      ⟨hedits, fun l hl => (hlinks l hl).imp id And.left⟩
  have hb : boundary (packet c) = none := (Lab.Boundary.empty E.snapshot (packet c)).mp hext
  unfold screened
  simp only [Bool.and_eq_true, Option.isNone_iff_eq_none]
  exact ⟨hatt, hb⟩

theorem grounded : ∀ {L R} E (qs : List (Bag.Test L R)) s t c ch r u,
    admitRoute E qs s t c ch r = some u → ∀ l ∈ c.links, Located s.current u.current l := by
  intro L R E qs s t c ch r u h l hl
  rcases admitRoute_some h with ⟨hatt, hcur, _, _⟩
  rw [hcur]
  exact ((Lab.Projection.exact s.current t c.layout c.edits c.links).mp hatt).2.2.2.2 l hl

theorem noCollapse : ∀ {L R} E (qs : List (Bag.Test L R)) s t c ch r u,
    admitRoute E qs s t c ch r = some u → ∀ l ∈ c.links, l.old ≠ l.next → Connect l := by
  intro L R E qs s t c ch r u h l hl hne
  rcases admitRoute_some h with ⟨_, _, _, bs, _, _, hlinks⟩
  rcases hlinks l hl with (heq | ⟨hc, _⟩) | ⟨⟨hc, _⟩, _⟩
  · exact absurd heq hne
  · exact hc
  · exact hc

theorem exactSupport : ∀ {L R} E (qs : List (Bag.Test L R)) s t c ch r u,
    admitRoute E qs s t c ch r = some u → ∀ l ∈ c.links, ¬ LinkOK l →
      ∃ p ∈ Bag.certified qs, describes p E.snapshot l := by
  intro L R E qs s t c ch r u h l hl hnok
  rcases admitRoute_some h with ⟨_, _, _, bs, _, _, hlinks⟩
  rcases hlinks l hl with hok | ⟨⟨_, hs | hs⟩, _⟩
  · exact absurd hok hnok
  · exact ⟨⟨E.snapshot, l.block, l.ordinal, l.old.lhs, l.next.lhs, l.old.rhs⟩,
      hs.2.2.2.2.2.2.1, Or.inl ⟨hs.1, rfl⟩⟩
  · exact ⟨⟨E.snapshot, l.block, l.ordinal, l.old.rhs, l.next.rhs, l.old.lhs⟩,
      hs.2.2.2.2.2.2.1, Or.inr ⟨hs.1, rfl⟩⟩

theorem concrete : ∀ {L R} E (qs : List (Bag.Test L R)) s t c ch r u,
    admitRoute E qs s t c ch r = some u → ∀ l ∈ c.links, ¬ LinkOK l →
      ∃ e ∈ qs, describes e.label E.snapshot l ∧
      (∃ x ∈ e.left, ∃ y ∈ e.right, e.actual x y = .yes) ∧
      ∀ outer, Bag.run outer e.expected e.left e.right = Bag.run outer e.actual e.left e.right := by
  intro L R E qs s t c ch r u h l hl hnok
  rcases exactSupport E qs s t c ch r u h l hl hnok with ⟨p, hp, hdesc⟩
  rcases (Lab.Bags.evidence qs p).mp hp with ⟨⟨e, he, hlab⟩, hall⟩
  rcases hall e he hlab with ⟨⟨x, hx, y, hy, hexp⟩, hiff⟩
  have hsame : Bag.same e.expected e.actual e.left e.right = true :=
    (Lab.Bags.comparison e.expected e.actual e.left e.right).mpr hiff
  refine ⟨e, he, ?_, ⟨x, hx, y, hy, (hiff x hx y hy).mp hexp⟩, ?_⟩
  · rw [hlab]
    exact hdesc
  · intro outer
    exact Lab.Bags.bagEqual e.expected e.actual outer e.left e.right hsame

theorem authorizedWrites : ∀ {L R} E (qs : List (Bag.Test L R)) s t c ch r u,
    admitRoute E qs s t c ch r = some u → ∀ l ∈ c.links, ¬ LinkOK l →
      ∃ op ∈ menuOf E s, op.family = .redirect ∧
        (carries op l.leftAddr l.rightAddr l.old.lhs l.next.lhs l.old.rhs ∨
         carries op l.rightAddr l.leftAddr l.old.rhs l.next.rhs l.old.lhs) := by
  intro L R E qs s t c ch r u h l hl hnok
  rcases admitRoute_some h with ⟨_, _, _, bs, hsub, _, hlinks⟩
  rcases hlinks l hl with hok | ⟨_, hcov⟩
  · exact absurd hok hnok
  · unfold coversRoute at hcov
    rw [List.any_eq_true] at hcov
    rcases hcov with ⟨op, hop, hcond⟩
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hcond
    exact ⟨op, hsub.subset hop, hcond.1.1, hcond.2⟩

theorem noHiddenEdits : ∀ {L R} E (qs : List (Bag.Test L R)) s t c ch r u,
    admitRoute E qs s t c ch r = some u →
    ∀ p, image s.current p ≠ image u.current p ↔ ∃ x ∈ c.edits, x.addr = p := by
  intro L R E qs s t c ch r u h p
  rcases admitRoute_some h with ⟨hatt, hcur, _, _⟩
  rw [hcur]
  exact Lab.Projection.noOmission s.current t c.layout c.edits c.links hatt p

theorem noPrivilege : ∀ {L R} E (qs : List (Bag.Test L R)) s t c a b r,
    admitRoute E qs s t c a r = admitRoute E qs s t c b r := by
  intro L R E qs s t c a b r
  unfold admitRoute
  rw [Lab.Search.originFree (constrain E qs) s t a b r]

theorem targets : CertifiedTargets :=
  ⟨acceptance, ignoreUntrusted, zeroEvidence, grounded, noCollapse, exactSupport, concrete,
   authorizedWrites, noHiddenEdits, noPrivilege⟩

end Suite.Lab.Certified
