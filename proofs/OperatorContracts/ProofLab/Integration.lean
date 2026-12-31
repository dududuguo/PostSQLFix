import Suite.Integration
import ProofLab.Bundle
import ProofLab.Codec
import ProofLab.Boundary
import Proofs.Transport.Targets
set_option autoImplicit false
namespace Suite.Lab.Integration

open PostSQLFix.Transport

theorem transfer : ∀ (E : Environment) a b p,
    existsPair E.correspondence a b p = true ↔ Corresponds E a b p := by
  intro E a b p
  unfold existsPair Corresponds
  rw [List.any_eq_true]
  constructor
  · rintro ⟨⟨x, y⟩, hmem, hcond⟩
    simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hcond
    rcases hcond with ⟨⟨⟨hx, hy⟩, hax⟩, hby⟩
    exact ⟨x, y, hmem, hx, hy, hax, hby⟩
  · rintro ⟨x, y, hmem, hx, hy, hax, hby⟩
    refine ⟨(x, y), hmem, ?_⟩
    simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem]
    exact ⟨⟨⟨hx, hy⟩, hax⟩, hby⟩

theorem block : ∀ E bs q, checkBlock E bs q = true ↔ BlockRel E bs q := by
  intro E bs q
  unfold checkBlock BlockRel
  simp only [Bool.and_eq_true, Lab.Boundary.full, List.all_eq_true, Bool.or_eq_true,
    Option.isNone_iff_eq_none, Lab.Boundary.edge]
  constructor
  · rintro ⟨⟨hedits, hlinks⟩, hcov⟩
    refine ⟨hedits, fun l hl => ?_⟩
    rcases hlinks l hl with hok | hroute
    · exact Or.inl hok
    · rcases hcov l hl with hok | hcr
      · exact Or.inl hok
      · exact Or.inr ⟨hroute, hcr⟩
  · rintro ⟨hedits, hlinks⟩
    refine ⟨⟨hedits, fun l hl => ?_⟩, fun l hl => ?_⟩
    · rcases hlinks l hl with hok | ⟨hroute, _⟩
      · exact Or.inl hok
      · exact Or.inr hroute
    · rcases hlinks l hl with hok | ⟨_, hcr⟩
      · exact Or.inl hok
      · exact Or.inr hcr

theorem structural_assemble : ∀ E q t a b ev bs,
    structural E q t a b ev bs = true → assemble (image q) a.menu bs = some (image t) := by
  intro E q t a b ev bs h
  unfold structural at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨hne, hall⟩, hcomp⟩, hmatch⟩, _⟩, _⟩
  unfold assemble
  have hcond : (!bs.isEmpty && bs.all (fun b => a.menu.contains b && supported (image q) b) &&
      compatible bs) = true := by
    simp only [Bool.and_eq_true]
    exact ⟨⟨hne, hall⟩, hcomp⟩
  rw [if_pos hcond]
  exact (Lab.Patch.exact (image q) (image t) (writesOf bs)).mpr
    ((Lab.Codec.finiteCheck q t (writesOf bs)).mp hmatch)

theorem structuralIff : ∀ E q t a b e bs,
    structural E q t a b e bs = true ↔ Structural E q t a b e bs := by
  intro E q t a b e bs
  constructor
  · intro h
    have hasm : assemble (image q) a.menu bs = some (image t) :=
      structural_assemble E q t a b e bs h
    unfold structural at h
    simp only [Bool.and_eq_true, List.all_eq_true] at h
    rcases h with ⟨⟨_, hblocks⟩, htrans⟩
    refine ⟨(Lab.Bundle.exact (image q) (image t) a.menu bs).mp hasm, ?_, ?_⟩
    · intro r hr
      exact (block E bs r).mp (hblocks r hr)
    · intro p hp
      exact (transfer E a b p).mp (htrans p hp)
  · rintro ⟨hauth, hblocks, htrans⟩
    have hasm : assemble (image q) a.menu bs = some (image t) :=
      (Lab.Bundle.exact (image q) (image t) a.menu bs).mpr hauth
    unfold assemble at hasm
    split at hasm
    · rename_i hcond
      have hmatch : matchesTree q t (writesOf bs) = true :=
        (Lab.Codec.finiteCheck q t (writesOf bs)).mpr
          ((Lab.Patch.exact (image q) (image t) (writesOf bs)).mp hasm)
      unfold structural
      simp only [Bool.and_eq_true]
      simp only [Bool.and_eq_true] at hcond
      refine ⟨⟨⟨⟨⟨hcond.1.1, hcond.1.2⟩, hcond.2⟩, hmatch⟩, ?_⟩, ?_⟩
      · rw [List.all_eq_true]
        intro r hr
        exact (block E bs r).mpr (hblocks r hr)
      · rw [List.all_eq_true]
        intro p hp
        exact (transfer E a b p).mpr (htrans p hp)
    · cases hasm

theorem stagePlan_commit : ∀ E s o u, stagePlan E s o = some u →
    ∃ a b ev, E.analyze s.current = some a ∧ raw a = s.ledger.raw ∧
      E.analyze o.sql = some b ∧ E.compile s.current o.sql = some ev ∧
      structural E s.current o.sql a b ev o.script = true ∧
      commit s.ledger (raw b) ev.transport = some u ∧ o.source = s.current := by
  intro E s o u h
  unfold stagePlan at h
  by_cases hsrc : o.source = s.current
  · have hsrcb : (o.source != s.current) = false := by simp [hsrc]
    rw [hsrcb, if_neg Bool.false_ne_true] at h
    cases ha : E.analyze s.current with
    | none =>
      rw [ha] at h
      cases h
    | some a =>
      rw [ha] at h
      simp only [bind, Option.bind_some] at h
      by_cases hraw : raw a = s.ledger.raw
      · have hrawb : (raw a != s.ledger.raw) = false := by simp [hraw]
        rw [hrawb, if_neg Bool.false_ne_true] at h
        cases hb : E.analyze o.sql with
        | none =>
          rw [hb] at h
          cases h
        | some b =>
          rw [hb, Option.bind_some] at h
          cases hev : E.compile s.current o.sql with
          | none =>
            rw [hev] at h
            cases h
          | some ev =>
            rw [hev, Option.bind_some] at h
            cases hst : structural E s.current o.sql a b ev o.script with
            | false =>
              rw [hst, if_neg Bool.false_ne_true] at h
              cases h
            | true =>
              rw [hst, if_pos rfl] at h
              exact ⟨a, b, ev, rfl, hraw, rfl, rfl, hst, h, hsrc⟩
      · have hrawb : (raw a != s.ledger.raw) = true := bne_iff_ne.mpr hraw
        rw [hrawb, if_pos rfl] at h
        cases h
  · have hsrcb : (o.source != s.current) = true := bne_iff_ne.mpr hsrc
    rw [hsrcb, if_pos rfl] at h
    cases h

theorem exact : ∀ E s o u, stagePlan E s o = some u ↔ Checked E s o u := by
  intro E s o u
  constructor
  · intro h
    rcases stagePlan_commit E s o u h with ⟨a, b, ev, ha, hraw, hb, hev, hst, hcom, hsrc⟩
    exact ⟨hsrc, a, b, ev, ha, hraw, hb, hev,
      (structuralIff E s.current o.sql a b ev o.script).mp hst, hcom⟩
  · rintro ⟨hsrc, a, b, ev, ha, hraw, hb, hev, hSt, hcom⟩
    have hst : structural E s.current o.sql a b ev o.script = true :=
      (structuralIff E s.current o.sql a b ev o.script).mpr hSt
    unfold stagePlan
    have hsrcb : (o.source != s.current) = false := by simp [hsrc]
    have hrawb : (raw a != s.ledger.raw) = false := by simp [hraw]
    rw [hsrcb, if_neg Bool.false_ne_true, ha]
    simp only [bind, Option.bind_some]
    rw [hrawb, if_neg Bool.false_ne_true, hb, Option.bind_some, hev, Option.bind_some, hst, if_pos rfl]
    exact hcom

theorem accept_some : ∀ E s o r t, accept E s o r = some t ↔
    ∃ u, stagePlan E s o = some u ∧
      ((active u ≠ ∅ ∧ t = ⟨s.initial, o.sql, u, none⟩) ∨
       (active u = ∅ ∧ ∃ a, r = some a ∧ usable E s.initial o.sql a = true ∧
         t = ⟨s.initial, o.sql, u, some a⟩)) := by
  intro E s o r t
  unfold accept
  cases hsp : stagePlan E s o with
  | none =>
    simp
  | some u =>
    simp only [bind, Option.bind, Option.some.injEq, exists_eq_left']
    by_cases hact : active u = ∅
    · rw [if_pos hact]
      cases r with
      | none =>
        simp [hact]
      | some a =>
        simp only [pure, Option.some.injEq, exists_eq_left']
        cases hu : usable E s.initial o.sql a with
        | false =>
          simp [hact]
        | true =>
          simp [hact]
          exact eq_comm
    · rw [if_neg hact]
      simp [pure, hact]
      exact eq_comm

theorem sourceIdentity : ∀ E s o r t, accept E s o r = some t → o.source = s.current ∧
    t.initial = s.initial ∧ t.current = o.sql := by
  intro E s o r t h
  rcases (accept_some E s o r t).mp h with ⟨u, hsp, ⟨_, rfl⟩ | ⟨_, a, _, _, rfl⟩⟩
  · rcases stagePlan_commit E s o u hsp with ⟨_, _, _, _, _, _, _, _, _, hsrc⟩
    exact ⟨hsrc, rfl, rfl⟩
  · rcases stagePlan_commit E s o u hsp with ⟨_, _, _, _, _, _, _, _, _, hsrc⟩
    exact ⟨hsrc, rfl, rfl⟩

theorem privilege : ∀ E s o r ch, accept E s {o with channel := ch} r = accept E s o r := by
  intro E s o r ch
  rfl

theorem stale : ∀ E s o r, o.source ≠ s.current → accept E s o r = none := by
  intro E s o r hne
  have hsp : stagePlan E s o = none := by
    unfold stagePlan
    have hb : (o.source != s.current) = true := bne_iff_ne.mpr hne
    rw [hb, if_pos rfl]
  unfold accept
  rw [hsp]
  rfl

theorem cannotRunOnClean : ∀ E s o r, active s.ledger = ∅ → accept E s o r = none := by
  intro E s o r hclean
  cases h : accept E s o r with
  | none => rfl
  | some t =>
    exfalso
    rcases (accept_some E s o r t).mp h with ⟨u, hsp, _⟩
    rcases stagePlan_commit E s o u hsp with ⟨_, b, ev, _, _, _, _, _, hcom, _⟩
    have hlt := (PostSQLFix.Transport.Proofs.exactRetirement s.ledger (raw b) ev.transport u hcom).2.1
    rw [hclean, Finset.card_empty] at hlt
    exact Nat.not_lt_zero _ hlt

theorem noStutter : ∀ E s o r t, accept E s o r = some t → t.current ≠ s.current := by
  intro E s o r t h heq
  rcases (accept_some E s o r t).mp h with ⟨u, hsp, hbranch⟩
  have hcur : t.current = o.sql := by
    rcases hbranch with ⟨_, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;> rfl
  rcases stagePlan_commit E s o u hsp with ⟨a, b, ev, _, _, _, _, hst, _, _⟩
  have hasm := structural_assemble E s.current o.sql a b ev o.script hst
  have hne := Lab.Bundle.nontrivial (image s.current) (image o.sql) a.menu o.script hasm
  rw [hcur] at heq
  rw [heq] at hne
  exact hne rfl

theorem noOffPlan : ∀ E s o r t, accept E s o r = some t →
    ∀ p, image s.current p ≠ image t.current p →
      ∃ op ∈ o.script, ∃ w ∈ op.writes, w.pos = p ∧ w.old = image s.current p ∧
        w.next = image t.current p := by
  intro E s o r t h p hne
  rcases (accept_some E s o r t).mp h with ⟨u, hsp, hbranch⟩
  have hcur : t.current = o.sql := by
    rcases hbranch with ⟨_, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;> rfl
  rcases stagePlan_commit E s o u hsp with ⟨a, b, ev, _, _, _, _, hst, _, _⟩
  have hasm := structural_assemble E s.current o.sql a b ev o.script hst
  rw [hcur] at hne ⊢
  rcases Lab.Bundle.provenance (image s.current) (image o.sql) a.menu o.script p hasm hne with
    ⟨op, _, hop, w, hw, hpos, hold, hnext⟩
  exact ⟨op, hop, w, hw, hpos, hold, hnext⟩

theorem unchanged : ∀ E s o r t, accept E s o r = some t →
    ∀ p, (∀ op ∈ o.script, p ∉ slots op.writes) → image t.current p = image s.current p := by
  intro E s o r t h p hnot
  rcases (accept_some E s o r t).mp h with ⟨u, hsp, hbranch⟩
  have hcur : t.current = o.sql := by
    rcases hbranch with ⟨_, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;> rfl
  rcases stagePlan_commit E s o u hsp with ⟨a, b, ev, _, _, _, _, hst, _, _⟩
  have hasm := structural_assemble E s.current o.sql a b ev o.script hst
  rw [hcur]
  exact Lab.Bundle.unchanged (image s.current) (image o.sql) a.menu o.script p hasm hnot

theorem fresh : ∀ E s o r t, accept E s o r = some t → synced E t := by
  intro E s o r t h
  rcases (accept_some E s o r t).mp h with ⟨u, hsp, hbranch⟩
  have ht : t.current = o.sql ∧ t.ledger = u := by
    rcases hbranch with ⟨_, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;> exact ⟨rfl, rfl⟩
  rcases stagePlan_commit E s o u hsp with ⟨_, b, ev, _, _, hb, _, _, hcom, _⟩
  have hret := PostSQLFix.Transport.Proofs.exactRetirement s.ledger (raw b) ev.transport u hcom
  rw [synced, ht.1, ht.2]
  exact ⟨⟨b, hb, hret.1.symm⟩, hret.2.2.1⟩

theorem decrease : ∀ E s o r t, accept E s o r = some t →
    (active t.ledger).card < (active s.ledger).card := by
  intro E s o r t h
  rcases (accept_some E s o r t).mp h with ⟨u, hsp, hbranch⟩
  have hled : t.ledger = u := by
    rcases hbranch with ⟨_, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;> rfl
  rcases stagePlan_commit E s o u hsp with ⟨_, b, ev, _, _, _, _, _, hcom, _⟩
  rw [hled]
  exact (PostSQLFix.Transport.Proofs.exactRetirement s.ledger (raw b) ev.transport u hcom).2.1

theorem retirement : ∀ E s o r t, accept E s o r = some t →
    t.ledger.history = s.ledger.history ∪ (active s.ledger \ active t.ledger) := by
  intro E s o r t h
  rcases (accept_some E s o r t).mp h with ⟨u, hsp, hbranch⟩
  have hled : t.ledger = u := by
    rcases hbranch with ⟨_, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;> rfl
  rcases stagePlan_commit E s o u hsp with ⟨_, b, ev, _, _, _, _, _, hcom, _⟩
  rw [hled]
  exact (PostSQLFix.Transport.Proofs.exactRetirement s.ledger (raw b) ev.transport u hcom).2.2.2.1

theorem pairs : ∀ E s o r t ev, accept E s o r = some t →
    E.compile s.current o.sql = some ev → ∀ a b, (a,b) ∈ ev.transport →
    t.ledger.names a = some (key s.ledger.names a) ∧
    t.ledger.names b = some (key s.ledger.names a) ∧ key s.ledger.names a ∉ t.ledger.history := by
  intro E s o r t ev h hev a b hab
  rcases (accept_some E s o r t).mp h with ⟨u, hsp, hbranch⟩
  have hled : t.ledger = u := by
    rcases hbranch with ⟨_, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;> rfl
  rcases stagePlan_commit E s o u hsp with ⟨_, bAn, ev', _, _, _, hev', _, hcom, _⟩
  have heq : ev' = ev := Option.some.inj (hev'.symm.trans hev)
  subst heq
  rcases PostSQLFix.Transport.Proofs.commit_spec hcom with ⟨m, hprep, _, _, hu⟩
  have hwit := PostSQLFix.Transport.Proofs.witnesses s.ledger (raw bAn) ev'.transport m hprep a b hab
  have hnot := (PostSQLFix.Transport.Proofs.exactRetirement s.ledger (raw bAn) ev'.transport u hcom).2.2.2.2 a b hab
  rw [hled]
  refine ⟨?_, ?_, hnot⟩
  · rw [hu]
    exact hwit.2.2.2.1
  · rw [hu]
    exact hwit.2.2.2.2

theorem locks : ∀ E s o r t, accept E s o r = some t →
    ∀ a b, s.ledger.names a = some b → t.ledger.names a = some b := by
  intro E s o r t h a b hab
  rcases (accept_some E s o r t).mp h with ⟨u, hsp, hbranch⟩
  have hled : t.ledger = u := by
    rcases hbranch with ⟨_, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;> rfl
  rcases stagePlan_commit E s o u hsp with ⟨_, bAn, ev, _, _, _, _, _, hcom, _⟩
  rw [hled]
  exact (PostSQLFix.Transport.Proofs.commit_step hcom).1 a b hab

theorem noImplicitRedirect : ∀ E s o r t ev, accept E s o r = some t →
    E.compile s.current o.sql = some ev → ∀ q ∈ ev.blocks, ∀ l ∈ q.links,
    ¬ LinkOK l → ∃ op ∈ o.script, op.family = .redirect := by
  intro E s o r t ev h hev q hq l hl hnok
  rcases (accept_some E s o r t).mp h with ⟨u, hsp, _⟩
  rcases stagePlan_commit E s o u hsp with ⟨a, b, ev', _, _, _, hev', hst, _, _⟩
  have heq : ev' = ev := Option.some.inj (hev'.symm.trans hev)
  subst heq
  have hSt := (structuralIff E s.current o.sql a b ev' o.script).mp hst
  have hblk := hSt.2.1 q hq
  rcases hblk.2 l hl with hok | ⟨_, hcov⟩
  · exact absurd hok hnok
  · unfold coversRoute at hcov
    rw [List.any_eq_true] at hcov
    rcases hcov with ⟨op, hop, hcond⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at hcond
    exact ⟨op, hop, hcond.1.1⟩

theorem noForeignEvidence : ∀ E s o r t ev, accept E s o r = some t →
    E.compile s.current o.sql = some ev → ∀ p ∈ ev.transport,
    ∃ x y, (x,y) ∈ E.correspondence ∧ x.id = p.1 ∧ y.id = p.2 := by
  intro E s o r t ev h hev p hp
  rcases (accept_some E s o r t).mp h with ⟨u, hsp, _⟩
  rcases stagePlan_commit E s o u hsp with ⟨a, b, ev', _, _, _, hev', hst, _, _⟩
  have heq : ev' = ev := Option.some.inj (hev'.symm.trans hev)
  subst heq
  have hSt := (structuralIff E s.current o.sql a b ev' o.script).mp hst
  rcases hSt.2.2 p hp with ⟨x, y, hmem, hx, hy, _, _⟩
  exact ⟨x, y, hmem, hx, hy⟩

theorem exactScript : ∀ E s o r t, accept E s o r = some t →
    (writesOf o.script).Perm (diff s.current t.current) := by
  intro E s o r t h
  rcases (accept_some E s o r t).mp h with ⟨u, hsp, hbranch⟩
  have hcur : t.current = o.sql := by
    rcases hbranch with ⟨_, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;> rfl
  rcases stagePlan_commit E s o u hsp with ⟨a, b, ev, _, _, _, _, hst, _, _⟩
  unfold structural at hst
  simp only [Bool.and_eq_true] at hst
  rw [hcur]
  exact Lab.Codec.noGhost s.current o.sql (writesOf o.script) hst.1.1.2

theorem partialNoTicket : ∀ E s o r t, accept E s o r = some t →
    active t.ledger ≠ ∅ → t.ticket = none ∧ output E t = s.initial := by
  intro E s o r t h hne
  rcases (accept_some E s o r t).mp h with ⟨u, _, ⟨_, rfl⟩ | ⟨hact, a, _, _, rfl⟩⟩
  · exact ⟨rfl, rfl⟩
  · exact absurd hact hne

theorem receipt : ∀ E s o r t, accept E s o r = some t → active t.ledger = ∅ →
    ∃ a, r = some a ∧ t.ticket = some a ∧ a.origin = s.initial ∧
      a.sql = o.sql ∧ a.executor = E.executor ∧ a.snapshot = E.snapshot ∧
      (a.result = .rows ∨ a.result = .empty) ∧ output E t = o.sql := by
  intro E s o r t h hact
  rcases (accept_some E s o r t).mp h with ⟨u, _, ⟨hne, rfl⟩ | ⟨_, a, hr, hus, rfl⟩⟩
  · exact absurd hact hne
  · have hus' := hus
    unfold usable at hus'
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hus'
    rcases hus' with ⟨⟨⟨⟨hsnap, hexec⟩, horig⟩, hsql⟩, hres⟩
    refine ⟨a, hr, rfl, horig, hsql, hexec, hsnap, hres, ?_⟩
    unfold output
    simp only [hact, decide_true, hus, Bool.and_self, ↓reduceIte]

theorem missing : ∀ E s o u, stagePlan E s o = some u → active u = ∅ →
    accept E s o none = none := by
  intro E s o u hsp hact
  unfold accept
  rw [hsp]
  simp only [bind, Option.bind]
  rw [if_pos hact]

theorem atomic : ∀ E s o u r, stagePlan E s o = some u →
    (active u ≠ ∅ ∨ ∃ a, r = some a ∧ usable E s.initial o.sql a = true) →
    ∃ t, accept E s o r = some t ∧ t.ledger = u := by
  intro E s o u r hsp hor
  by_cases hact : active u = ∅
  · rcases hor with hne | ⟨a, hr, hus⟩
    · exact absurd hact hne
    · refine ⟨⟨s.initial, o.sql, u, some a⟩, ?_, rfl⟩
      exact (accept_some E s o r ⟨s.initial, o.sql, u, some a⟩).mpr
        ⟨u, hsp, Or.inr ⟨hact, a, hr, hus, rfl⟩⟩
  · refine ⟨⟨s.initial, o.sql, u, none⟩, ?_, rfl⟩
    exact (accept_some E s o r ⟨s.initial, o.sql, u, none⟩).mpr
      ⟨u, hsp, Or.inl ⟨hact, rfl⟩⟩

theorem emptyAllowed : ∀ E s o u, stagePlan E s o = some u → active u = ∅ →
    (accept E s o (some ⟨E.snapshot,E.executor,s.initial,o.sql,.empty⟩)).isSome := by
  intro E s o u hsp _hact
  have hus : usable E s.initial o.sql ⟨E.snapshot, E.executor, s.initial, o.sql, .empty⟩ = true := by
    simp [usable]
  rcases atomic E s o u (some ⟨E.snapshot, E.executor, s.initial, o.sql, .empty⟩) hsp
    (Or.inr ⟨⟨E.snapshot, E.executor, s.initial, o.sql, .empty⟩, rfl, hus⟩) with ⟨t, ht, _⟩
  rw [ht]
  rfl

theorem targets : IntegrationTargets :=
  ⟨transfer, block, structuralIff, exact, sourceIdentity, privilege, stale, cannotRunOnClean,
    noStutter, noOffPlan, unchanged, fresh, decrease, retirement, pairs, locks,
    noImplicitRedirect, noForeignEvidence, exactScript, partialNoTicket, receipt, missing,
    atomic, emptyAllowed⟩

end Suite.Lab.Integration
