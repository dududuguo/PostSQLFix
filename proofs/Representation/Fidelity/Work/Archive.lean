import Fidelity.Archive
import FrontierLab.Work.Publish
set_option autoImplicit false
namespace Fidelity.Archive.Proof
open Suite PostSQLFix.Transport FrontierLab Recovery Replay Publish

private structure PartialRestored (j : Job) (c : Checkpoint) : Prop where
  ticket : j.root.ticket = none
  initCur : j.root.initial = j.root.current
  dirty : active j.root.ledger ≠ ∅
  posPer : 0 < j.policy.perState
  posExtra : 0 < j.policy.extra
  underHard : j.header.attempted < (Meter.limits j.policy j.header.initialKeys).hard
  replayed : replay j.env j.keys j.policy.perState (seed j.root) j.events = some c
  unpublished : j.header.published = false
  attempted : j.header.attempted = c.charges.length
  accepted : j.header.accepted = c.parents.length
  cursor : j.header.cursor = c.cursor
  initialKeys : j.header.initialKeys = (active j.root.ledger).card
  partialSQL : j.header.partialSQL = c.tip.current
  perState : j.header.perState = j.policy.perState
  nonemptyParents : c.parents ≠ []

private theorem partialRead_some_iff (j : Job) (c : Checkpoint) :
    partialRead j = some c ↔ PartialRestored j c := by
  unfold partialRead agrees
  simp only [guard, pure, bind, Option.bind_eq_some_iff,
    Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq,
    Option.isNone_iff_eq_none, List.isEmpty_eq_false_iff]
  constructor
  · rintro ⟨_, h1, _, h2, c', hrep, _, h3, hret⟩
    split at h1
    · rename_i hc1
      split at h2
      · rename_i hc2
        split at h3
        · rename_i hc3
          cases hret
          rcases hc1 with ⟨⟨htick, hcur⟩, hdirty⟩
          rcases hc2 with ⟨⟨hper, hextra⟩, hhard⟩
          rcases hc3 with ⟨⟨⟨⟨⟨⟨⟨hpub, hatt⟩, hacc⟩, hcurs⟩, hinit⟩, hsql⟩, hps⟩, hne⟩
          exact ⟨htick, hcur, hdirty, hper, hextra, hhard, hrep,
            hpub, hatt, hacc, hcurs, hinit, hsql, hps, hne⟩
        · cases h3
      · cases h2
    · cases h1
  · intro hr
    refine ⟨(), ?_, (), ?_, c, hr.replayed, (), ?_, rfl⟩
    · rw [if_pos ⟨⟨hr.ticket, hr.initCur⟩, hr.dirty⟩]
    · rw [if_pos ⟨⟨hr.posPer, hr.posExtra⟩, hr.underHard⟩]
    · rw [if_pos ⟨⟨⟨⟨⟨⟨⟨hr.unpublished, hr.attempted⟩, hr.accepted⟩, hr.cursor⟩,
        hr.initialKeys⟩, hr.partialSQL⟩, hr.perState⟩, hr.nonemptyParents⟩]

private theorem readJob_some_iff (j : Job) (c : Checkpoint) :
    readJob j = some c ↔ PartialRestored j c ∧ c.parents.length ≤ j.policy.depth := by
  unfold readJob restore agrees
  simp only [guard, pure, bind, Option.bind_eq_some_iff,
    Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq,
    Option.isNone_iff_eq_none, List.isEmpty_eq_false_iff]
  constructor
  · rintro ⟨_, h1, _, h2, c', hrep, _, h3, hret⟩
    split at h1
    · rename_i hc1
      split at h2
      · rename_i hc2
        split at h3
        · rename_i hc3
          cases hret
          rcases hc1 with ⟨⟨htick, hcur⟩, hdirty⟩
          rcases hc2 with ⟨⟨hper, hextra⟩, hhard⟩
          rcases hc3 with ⟨⟨⟨⟨⟨⟨⟨⟨hpub, hatt⟩, hacc⟩, hcurs⟩, hinit⟩, hsql⟩, hps⟩, hne⟩, hdep⟩
          exact ⟨⟨htick, hcur, hdirty, hper, hextra, hhard, hrep,
            hpub, hatt, hacc, hcurs, hinit, hsql, hps, hne⟩, hdep⟩
        · cases h3
      · cases h2
    · cases h1
  · rintro ⟨hr, hdep⟩
    refine ⟨(), ?_, (), ?_, c, hr.replayed, (), ?_, rfl⟩
    · rw [if_pos ⟨⟨hr.ticket, hr.initCur⟩, hr.dirty⟩]
    · rw [if_pos ⟨⟨hr.posPer, hr.posExtra⟩, hr.underHard⟩]
    · rw [if_pos ⟨⟨⟨⟨⟨⟨⟨⟨hr.unpublished, hr.attempted⟩, hr.accepted⟩, hr.cursor⟩,
        hr.initialKeys⟩, hr.partialSQL⟩, hr.perState⟩, hr.nonemptyParents⟩, hdep⟩]

private theorem load_some_iff (f : String → String) (strict : Bool) (j : Job)
    (rs : List Record) (c : Checkpoint) :
    load f strict j rs = some c ↔
      verifySources f strict rs = true ∧
      partialRead {j with events := rs.map Record.event} = some c ∧
      (strict = true → c.parents.length ≤ j.policy.depth) := by
  unfold load
  simp only [guard, pure, bind, Option.bind_eq_some_iff]
  constructor
  · rintro ⟨_, h1, c', hpr, _, h2, hret⟩
    split at h1
    · rename_i hv
      split at h2
      · rename_i hd
        cases hret
        refine ⟨hv, hpr, ?_⟩
        intro hs
        subst hs
        simpa using hd
      · cases h2
    · cases h1
  · rintro ⟨hv, hpr, hd⟩
    refine ⟨(), ?_, c, hpr, (), ?_, rfl⟩
    · rw [if_pos hv]
    · have hcond : (!strict || decide (c.parents.length ≤ j.policy.depth)) = true := by
        cases strict
        · rfl
        · simpa using hd rfl
      rw [if_pos hcond]

private lemma authenticated_true_iff (f : String → String) (r : Record) :
    authenticated f true r = true ↔ r.supplied = some (f r.actual) := by
  unfold authenticated
  cases r.supplied with
  | none => simp
  | some s => simp

private lemma authenticated_split (f : String → String) (r : Record) :
    authenticated f true r = (authenticated f false r && r.supplied.isSome) := by
  unfold authenticated
  cases r.supplied <;> simp

theorem sources : ∀ f rs, verifySources f true rs = true ↔
    ∀ r ∈ rs, r.supplied = some (f r.actual) := by
  intro f rs
  unfold verifySources
  rw [List.all_eq_true]
  constructor
  · intro h r hr
    exact (authenticated_true_iff f r).mp (h r hr)
  · intro h r hr
    exact (authenticated_true_iff f r).mpr (h r hr)

theorem missing : ∀ f rs, verifySources f true rs = (verifySources f false rs && present rs) := by
  intro f rs
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [verifySources, present, List.all_cons]
    change (authenticated f true r && verifySources f true rs) =
      ((authenticated f false r && verifySources f false rs) &&
        (r.supplied.isSome && present rs))
    rw [ih, authenticated_split]
    cases authenticated f false r <;> cases r.supplied.isSome <;>
      cases verifySources f false rs <;> cases present rs <;> rfl

theorem concat : ∀ f b xs ys, verifySources f b (xs ++ ys) =
    (verifySources f b xs && verifySources f b ys) := by
  intro f b xs ys
  simp [verifySources, List.all_append]

theorem alteration : ∀ f, Function.Injective f → ∀ r t, authenticated f true r →
    t ≠ r.actual → authenticated f true {r with actual := t} = false := by
  intro f hf r t hauth hne
  have hsup : r.supplied = some (f r.actual) := (authenticated_true_iff f r).mp hauth
  unfold authenticated
  simp only [hsup, beq_eq_false_iff_ne]
  intro heq
  exact hne (hf heq.symm)

theorem collision : ∃ f r t, authenticated f true r ∧ t ≠ r.actual ∧ authenticated f true {r with actual := t} := by
  refine ⟨fun _ => "", ⟨"a", some "", Diamond.first⟩, "b", ?_, ?_, ?_⟩ <;> decide

theorem depth : ∀ j c, readJob j = some c ↔ partialRead j = some c ∧ c.parents.length ≤ j.policy.depth := by
  intro j c
  rw [readJob_some_iff, partialRead_some_iff]

theorem header : ∀ j c, partialRead j = some c → j.header.accepted = c.parents.length ∧
    j.header.attempted = j.events.length ∧ c.charges.length = j.events.length := by
  intro j c hpr
  have hr := (partialRead_some_iff j c).mp hpr
  have hlen := FrontierLab.Replay.Proof.exactLength
    j.env j.keys j.policy.perState (seed j.root) j.events c hr.replayed
  simp only [seed, List.length_nil, Nat.zero_add] at hlen
  exact ⟨hr.accepted, hr.attempted.trans hlen.1, hlen.1⟩

theorem strictRead : ∀ f j rs c, load f true j rs = some c ↔
    verifySources f true rs = true ∧ readJob {j with events := rs.map Record.event} = some c := by
  intro f j rs c
  rw [load_some_iff, Fidelity.Archive.Proof.depth]
  simp

theorem delta : ∀ f j rs c, load f false j rs = some c →
    (load f true j rs = some c ↔ present rs = true ∧ j.header.accepted ≤ j.policy.depth) := by
  intro f j rs c hloose
  rcases (load_some_iff f false j rs c).mp hloose with ⟨hv, hpr, _⟩
  have hacc : j.header.accepted = c.parents.length :=
    (Fidelity.Archive.Proof.header {j with events := rs.map Record.event} c hpr).1
  rw [load_some_iff, Fidelity.Archive.Proof.missing, hv, Bool.true_and, hacc]
  constructor
  · rintro ⟨hpres, _, hdep⟩
    exact ⟨hpres, hdep rfl⟩
  · rintro ⟨hpres, hdep⟩
    exact ⟨hpres, hpr, fun _ => hdep⟩

theorem conservative : ∀ f j rs c, load f true j rs = some c → load f false j rs = some c := by
  intro f j rs c hstrict
  rcases (load_some_iff f true j rs c).mp hstrict with ⟨hv, hpr, _⟩
  rw [Fidelity.Archive.Proof.missing, Bool.and_eq_true] at hv
  exact (load_some_iff f false j rs c).mpr ⟨hv.1, hpr, fun h => by cases h⟩

theorem failure : ∀ f j rs, load f false j rs = none → load f true j rs = none := by
  intro f j rs hnone
  cases h : load f true j rs with
  | none => rfl
  | some c =>
    have hsome := Fidelity.Archive.Proof.conservative f j rs c h
    rw [hnone] at hsome
    cases hsome

theorem identical : ∀ f j rs, present rs → j.header.accepted ≤ j.policy.depth →
    load f true j rs = load f false j rs := by
  intro f j rs hpres hdep
  cases h : load f false j rs with
  | none => exact Fidelity.Archive.Proof.failure f j rs h
  | some c => exact (Fidelity.Archive.Proof.delta f j rs c h).mpr ⟨hpres, hdep⟩

private lemma diamond_root_active : active Diamond.root.ledger = {0, 1, 2, 3} := by
  ext x
  simp [Diamond.root, active, keys, key, emptyMap]

private lemma fixture_checkpoint :
    ∃ c s1, replay Diamond.world Diamond.keyPair 5 (seed Diamond.root)
        [Diamond.first, Diamond.second, Diamond.refused] = some c ∧
      c.parents = [s1, Diamond.root] ∧
      c.tip.current = Diamond.qAB ∧
      c.cursor = 1 ∧
      c.charges = [0, 1, 3] ∧
      c.seen = [(0, 1), (1, 3), (3, 4)] := by
  rcases FrontierLab.Diamond.Proof.blocked with ⟨_, hrun, _, _⟩
  unfold Diamond.run at hrun
  simp only [bind, pure, Option.bind_eq_some_iff, Option.some.injEq] at hrun
  rcases hrun with ⟨c, hrep, _⟩
  have hsteps : ∃ c1 c2,
      Replay.step Diamond.world Diamond.keyPair 5 (seed Diamond.root) Diamond.first = some c1 ∧
      Replay.step Diamond.world Diamond.keyPair 5 c1 Diamond.second = some c2 ∧
      Replay.step Diamond.world Diamond.keyPair 5 c2 Diamond.refused = some c := by
    change ((Replay.step Diamond.world Diamond.keyPair 5 (seed Diamond.root) Diamond.first).bind
      fun c1 => (Replay.step Diamond.world Diamond.keyPair 5 c1 Diamond.second).bind
        fun c2 => Replay.step Diamond.world Diamond.keyPair 5 c2 Diamond.refused) = some c at hrep
    rw [Option.bind_eq_some_iff] at hrep
    rcases hrep with ⟨c1, h1, hrep2⟩
    rw [Option.bind_eq_some_iff] at hrep2
    rcases hrep2 with ⟨c2, h2, h3⟩
    exact ⟨c1, c2, h1, h2, h3⟩
  rcases hsteps with ⟨c1, c2, hs1, hs2, hs3⟩
  rcases FrontierLab.Replay.Proof.commitStep Diamond.world Diamond.keyPair 5
    (seed Diamond.root) Diamond.first c1 Diamond.a hs1 rfl with ⟨_, hpar1, _, _, _⟩
  rcases FrontierLab.Replay.Proof.commitStep Diamond.world Diamond.keyPair 5
    c1 Diamond.second c2 Diamond.ab hs2 rfl with ⟨hacc2, hpar2, hcur2, _, _⟩
  rcases FrontierLab.Replay.Proof.refuse Diamond.world Diamond.keyPair 5
    c2 Diamond.refused c hs3 rfl with ⟨htip3, hpar3, hcur3⟩
  have hev := FrontierLab.Replay.Proof.evidence
    Diamond.world Diamond.keyPair 5 (seed Diamond.root)
    [Diamond.first, Diamond.second, Diamond.refused] c hrep
  have hcounts : Replay.counts Diamond.keyPair [Diamond.first, Diamond.second, Diamond.refused] =
      [0, 1, 3] := by decide
  have hedges : Replay.edges Diamond.keyPair [Diamond.first, Diamond.second, Diamond.refused] =
      [(0, 1), (1, 3), (3, 4)] := by decide
  refine ⟨c, c1.tip, hrep, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hpar3, hpar2, hpar1]; rfl
  · rw [htip3]
    exact (Suite.Solution.all.integration.sourceIdentity _ _ _ _ _ hacc2).2.2
  · rw [hcur3, hcur2]
  · simpa [seed, hcounts] using hev.1
  · simpa [seed, hedges] using hev.2

private lemma limits_fixture (n : Nat) :
    (Meter.limits ⟨5, n, 5, none, none⟩ 4).hard = min 4 n * 5 := by
  simp [Meter.limits, Meter.clamp]

private lemma partialRead_fixture_pos {n : Nat} (hn : 1 ≤ n) :
    ∃ c s1, partialRead (fixture n) = some c ∧
      c.parents = [s1, Diamond.root] ∧
      c.charges = [0, 1, 3] ∧
      c.seen = [(0, 1), (1, 3), (3, 4)] := by
  rcases fixture_checkpoint with ⟨c, s1, hrep, hpar, hcur, hcursor, hch, hseen⟩
  have hcard : (active Diamond.root.ledger).card = 4 := by
    rw [diamond_root_active]; decide
  have hhard : 3 < (Meter.limits ⟨5, n, 5, none, none⟩ 4).hard := by
    rw [limits_fixture]
    omega
  have hpr : partialRead (fixture n) = some c := by
    apply (partialRead_some_iff (fixture n) c).mpr
    refine
      { ticket := rfl
        initCur := rfl
        dirty := by dsimp only [fixture]; rw [diamond_root_active]; decide
        posPer := by dsimp only [fixture]; decide
        posExtra := by dsimp only [fixture]; decide
        underHard := hhard
        replayed := hrep
        unpublished := rfl
        attempted := by rw [hch]; rfl
        accepted := by rw [hpar]; rfl
        cursor := hcursor.symm
        initialKeys := hcard.symm
        partialSQL := hcur.symm
        perState := rfl
        nonemptyParents := by rw [hpar]; exact List.cons_ne_nil _ _ }
  exact ⟨c, s1, hpr, hpar, hch, hseen⟩

private lemma partialRead_fixture_zero : partialRead (fixture 0) = none := by
  cases h : partialRead (fixture 0) with
  | none => rfl
  | some c =>
    have hr := (partialRead_some_iff (fixture 0) c).mp h
    have hhard := hr.underHard
    simp [fixture, Meter.limits, Meter.clamp] at hhard

private lemma archive_events (n : Nat) :
    {fixture n with events := (archive n).map Record.event} = fixture n := by
  rfl

private lemma verifySources_archive (b : Bool) (n : Nat) :
    verifySources id b (archive n) = true := by
  cases b <;> rfl

theorem fixtureDepth : ∀ n, (load id true (fixture n) (archive n)).isSome = true ↔ 2 ≤ n := by
  intro n
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨c, hload⟩
    rcases (load_some_iff id true (fixture n) (archive n) c).mp hload with ⟨_, hpr, hdep⟩
    rw [archive_events] at hpr
    have hacc := (Fidelity.Archive.Proof.header (fixture n) c hpr).1
    have hle := hdep rfl
    simp only [fixture] at hacc hle
    omega
  · intro hn
    rcases partialRead_fixture_pos (by omega : 1 ≤ n) with ⟨c, _, hpr, hpar, _, _⟩
    refine ⟨c, (load_some_iff id true (fixture n) (archive n) c).mpr ?_⟩
    rw [archive_events]
    refine ⟨verifySources_archive true n, hpr, ?_⟩
    intro _
    rw [hpar]
    simpa [fixture] using hn

theorem fixtureLoose : ∀ n, (load id false (fixture n) (archive n)).isSome = true ↔ 1 ≤ n := by
  intro n
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨c, hload⟩
    rcases (load_some_iff id false (fixture n) (archive n) c).mp hload with ⟨_, hpr, _⟩
    rw [archive_events] at hpr
    cases n with
    | zero =>
      rw [partialRead_fixture_zero] at hpr
      cases hpr
    | succ k => omega
  · intro hn
    rcases partialRead_fixture_pos hn with ⟨c, _, hpr, _, _, _⟩
    refine ⟨c, (load_some_iff id false (fixture n) (archive n) c).mpr ?_⟩
    rw [archive_events]
    exact ⟨verifySources_archive false n, hpr, fun h => by cases h⟩

theorem noSource : (load id false (fixture 4) ((archive 4).map eraseSource)).isSome ∧
    load id true (fixture 4) ((archive 4).map eraseSource) = none := by
  constructor
  · rw [Option.isSome_iff_exists]
    rcases partialRead_fixture_pos (n := 4) (by decide) with ⟨c, _, hpr, _, _, _⟩
    refine ⟨c, (load_some_iff id false (fixture 4) ((archive 4).map eraseSource) c).mpr ?_⟩
    have hv : verifySources id false ((archive 4).map eraseSource) = true := by decide
    have hev : {fixture 4 with events := ((archive 4).map eraseSource).map Record.event} =
        fixture 4 := by rfl
    rw [hev]
    exact ⟨hv, hpr, fun h => by cases h⟩
  · cases h : load id true (fixture 4) ((archive 4).map eraseSource) with
    | none => rfl
    | some c =>
      have hv := ((load_some_iff id true (fixture 4) ((archive 4).map eraseSource) c).mp h).1
      have hfalse : verifySources id true ((archive 4).map eraseSource) = false := by decide
      rw [hfalse] at hv
      cases hv

private lemma diamond_menu_root :
    Diamond.menu Diamond.root = [⟨Diamond.a, false⟩, ⟨Diamond.b, false⟩] := by
  have h0 : (Diamond.a.offer.source == Diamond.q0) = true := by decide
  have h1 : (Diamond.b.offer.source == Diamond.q0) = true := by decide
  have h2 : (Diamond.ab.offer.source == Diamond.q0) = false := by decide
  have h3 : (Diamond.ba.offer.source == Diamond.q0) = false := by decide
  have h4 : (Diamond.c.offer.source == Diamond.q0) = false := by decide
  have h5 : (Diamond.d.offer.source == Diamond.q0) = false := by decide
  simp only [Diamond.menu, Diamond.root, List.filterMap, h0, h1, h2, h3, h4, h5]
  rfl

private lemma accept_b_dirty :
    ∃ sB, accept Diamond.world Diamond.root Diamond.b.offer Diamond.b.proofOfRun = some sB ∧
      active sB.ledger ≠ ∅ := by
  rcases FrontierLab.Diamond.Proof.obstruction.2 with ⟨_, hfol, _, _⟩
  change ((accept Diamond.world Diamond.root Diamond.b.offer Diamond.b.proofOfRun).bind
    fun s1 => (accept Diamond.world s1 Diamond.ba.offer Diamond.ba.proofOfRun).bind
      fun s2 => (accept Diamond.world s2 Diamond.c.offer Diamond.c.proofOfRun).bind
        fun s3 => accept Diamond.world s3 Diamond.d.offer Diamond.d.proofOfRun) = some _ at hfol
  rw [Option.bind_eq_some_iff] at hfol
  rcases hfol with ⟨sB, hb, hrest⟩
  rw [Option.bind_eq_some_iff] at hrest
  rcases hrest with ⟨s2, hba, _⟩
  refine ⟨sB, hb, ?_⟩
  intro hemp
  have hdec := Suite.Lab.Integration.decrease Diamond.world sB Diamond.ba.offer
    Diamond.ba.proofOfRun s2 hba
  rw [hemp, Finset.card_empty] at hdec
  omega

theorem overflow : ∃ c, partialRead (fixture 1) = some c ∧ readJob (fixture 1) = none ∧
    (DFS.finish (cfg (fixture 1)) (DFS.start (cfg (fixture 1)) c)).core.bill.spent = 4 := by
  rcases partialRead_fixture_pos (n := 1) (by decide) with ⟨c, s1, hpr, hpar, hch, hseen⟩
  have hreadNone : readJob (fixture 1) = none := by
    cases h : readJob (fixture 1) with
    | none => rfl
    | some c' =>
      rcases (Fidelity.Archive.Proof.depth (fixture 1) c').mp h with ⟨hpr', hdep⟩
      rw [hpr] at hpr'
      cases hpr'
      rw [hpar] at hdep
      simp [fixture] at hdep
  have hcard : (active Diamond.root.ledger).card = 4 := by
    rw [diamond_root_active]; decide
  have hcfg : cfg (fixture 1) =
      ⟨Diamond.world, Diamond.keyPair, ⟨5, 5, 5⟩, 1, 2, Diamond.menu⟩ := by
    unfold cfg config
    dsimp only [fixture]
    rw [hcard]
    rfl
  let g : DFS.Config := ⟨Diamond.world, Diamond.keyPair, ⟨5, 5, 5⟩, 1, 2, Diamond.menu⟩
  let tA : DFS.Trial := ⟨Diamond.a, false⟩
  let tB : DFS.Trial := ⟨Diamond.b, false⟩
  let b0 : Bills := Meter.bills [0, 1, 3] []
  let b1 : Bills := ⟨4, fun j => if j = 0 then b0.used j + 1 else b0.used j, 1⟩
  rcases accept_b_dirty with ⟨sB, haccB, hneB⟩
  let m0 : DFS.Machine := DFS.start g c
  have hm0 : m0 = ⟨⟨[s1, Diamond.root], b0⟩,
      [DFS.freshFrame g s1 1, ⟨Diamond.root, 0, [tA, tB]⟩],
      [(0, 1), (1, 3), (3, 4)], [], none, false⟩ := by
    simp only [m0, DFS.start, hpar, hch, hseen, DFS.frames, DFS.freshFrame, List.length_singleton,
      List.length_nil, g, diamond_menu_root, List.take_succ_cons, List.take_zero, b0, tA, tB]
  let m1 : DFS.Machine := ⟨⟨[s1, Diamond.root], b0⟩,
      [⟨Diamond.root, 0, [tA, tB]⟩],
      [(0, 1), (1, 3), (3, 4)], [], none, false⟩
  let m2 : DFS.Machine := ⟨⟨[s1, Diamond.root], b0⟩,
      [⟨Diamond.root, 0, [tB]⟩],
      [(0, 1), (1, 3), (3, 4)], [], none, false⟩
  let eB : DFS.Entry := ⟨Diamond.root, 0, tB, b1.used 0, some sB⟩
  let m3 : DFS.Machine := ⟨⟨[sB, s1, Diamond.root], b1⟩,
      [DFS.freshFrame g sB 1, ⟨Diamond.root, 0, []⟩],
      [(0, 2), (0, 1), (1, 3), (3, 4)], [eB], none, false⟩
  let m4 : DFS.Machine := ⟨⟨[sB, s1, Diamond.root], b1⟩,
      [⟨Diamond.root, 0, []⟩],
      [(0, 2), (0, 1), (1, 3), (3, 4)], [eB], none, false⟩
  let m5 : DFS.Machine := ⟨⟨[sB, s1, Diamond.root], b1⟩,
      [],
      [(0, 2), (0, 1), (1, 3), (3, 4)], [eB], none, false⟩
  have hdeb0 : debit g.lim b0 (g.keys.state Diamond.root.current) = some b1 := by
    have hk : g.keys.state Diamond.root.current = 0 := by decide
    have hu : b0.used 0 = 1 := by decide
    rw [hk]
    unfold debit
    have hc : b0.spent < 5 ∧ b0.trials < 5 ∧ b0.used 0 < 5 := by
      rw [hu]; exact ⟨by decide, by decide, by decide⟩
    rw [if_pos hc]
    rfl
  have h01 : DFS.tick g m0 = m1 := by
    rw [hm0]
    have hl : DFS.live g ⟨⟨[s1, Diamond.root], b0⟩,
        [DFS.freshFrame g s1 1, ⟨Diamond.root, 0, [tA, tB]⟩],
        [(0, 1), (1, 3), (3, 4)], [], none, false⟩ = true := by
      simp [DFS.live, DFS.globalRoom, g, b0, Meter.bills]
    unfold DFS.tick
    rw [hl]
    simp [DFS.freshFrame, g, m1]
  have h12 : DFS.tick g m1 = m2 := by
    have hl : DFS.live g m1 = true := by
      simp [DFS.live, DFS.globalRoom, g, m1, b0, Meter.bills]
    have he : DFS.edgeId g Diamond.root tA = (0, 1) := by decide
    have hall : DFS.allowed g m1 Diamond.root tA = false := by
      unfold DFS.allowed
      rw [he]
      simp [m1]
    unfold DFS.tick
    rw [hl]
    simp only [↓reduceIte, m1, g]
    rw [if_neg (by omega)]
    have hdeb : debit { perState := 5, hard := 5, extra := 5 } b0
        (Diamond.keyPair.state Diamond.root.current) = some b1 := hdeb0
    rw [hdeb]
    change (if DFS.allowed g m1 Diamond.root tA then _ else _) = m2
    rw [hall]
    rfl
  have h23 : DFS.tick g m2 = m3 := by
    have hl : DFS.live g m2 = true := by
      simp [DFS.live, DFS.globalRoom, g, m2, b0, Meter.bills]
    have hk0 : Diamond.keyPair.state Diamond.q0 = 0 := by decide
    have hk2 : Diamond.keyPair.state Diamond.qB = 2 := by decide
    have he : DFS.edgeId g Diamond.root tB = (0, 2) := by decide
    have hall : DFS.allowed g m2 Diamond.root tB = true := by
      unfold DFS.allowed
      rw [he]
      simp [g, m2, Diamond.root, tB, Diamond.b, Diamond.make, hk0, hk2]
    unfold DFS.tick
    rw [hl]
    simp only [↓reduceIte, m2, g]
    rw [if_neg (by omega)]
    have hdeb : debit { perState := 5, hard := 5, extra := 5 } b0
        (Diamond.keyPair.state Diamond.root.current) = some b1 := hdeb0
    rw [hdeb]
    change (if DFS.allowed g m2 Diamond.root tB then
      DFS.record g m2 ⟨Diamond.root, 0, [tB]⟩ tB b1 [⟨Diamond.root, 0, []⟩] else _) = m3
    have hout : DFS.outcome g Diamond.root tB = some sB := haccB
    rw [hall, if_pos rfl]
    unfold DFS.record
    rw [hout, he]
    dsimp only
    rw [if_neg hneB]
    have hkey : g.keys.state Diamond.root.current = 0 := hk0
    rw [hkey]
    rfl
  have h34 : DFS.tick g m3 = m4 := by
    have hl : DFS.live g m3 = true := by
      simp [DFS.live, DFS.globalRoom, g, m3, b1]
    unfold DFS.tick
    rw [hl]
    simp [DFS.freshFrame, g, m3, m4]
  have h45 : DFS.tick g m4 = m5 := by
    have hl : DFS.live g m4 = true := by
      simp [DFS.live, DFS.globalRoom, g, m4, b1]
    unfold DFS.tick
    rw [hl]
    simp [g, m4, m5]
  have hiter : DFS.iterate g m0 5 = m5 := by
    simp only [DFS.iterate, h01, h12, h23, h34, h45]
  have hdead : DFS.live g (DFS.iterate g m0 5) = false := by
    rw [hiter]
    rfl
  have hfin : DFS.finish g m0 = m5 := by
    rw [← FrontierLab.DFS.Proof.uniqueNormal g m0 5 hdead, hiter]
  refine ⟨c, hpr, hreadNone, ?_⟩
  rw [hcfg]
  change (DFS.finish g m0).core.bill.spent = 4
  rw [hfin]

theorem targets : Goals :=
  ⟨Fidelity.Archive.Proof.sources,
   Fidelity.Archive.Proof.missing,
   Fidelity.Archive.Proof.concat,
   Fidelity.Archive.Proof.alteration,
   Fidelity.Archive.Proof.collision,
   Fidelity.Archive.Proof.depth,
   Fidelity.Archive.Proof.header,
   Fidelity.Archive.Proof.strictRead,
   Fidelity.Archive.Proof.delta,
   Fidelity.Archive.Proof.conservative,
   Fidelity.Archive.Proof.failure,
   Fidelity.Archive.Proof.identical,
   Fidelity.Archive.Proof.fixtureDepth,
   Fidelity.Archive.Proof.fixtureLoose,
   Fidelity.Archive.Proof.noSource,
   Fidelity.Archive.Proof.overflow⟩

end Fidelity.Archive.Proof
