import FrontierLab.Publish
import FrontierLab.Work.Oracle
import FrontierLab.Work.Diamond
set_option autoImplicit false
namespace FrontierLab.Publish.Proof
open Suite PostSQLFix.Transport Recovery DFS Replay

private structure Restored (j : Job) (c : Checkpoint) : Prop where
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
  depthBound : c.parents.length ≤ j.policy.depth

private theorem readJob_some_iff (j : Job) (c : Checkpoint) :
    readJob j = some c ↔ Restored j c := by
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
          exact ⟨htick, hcur, hdirty, hper, hextra, hhard, hrep,
            hpub, hatt, hacc, hcurs, hinit, hsql, hps, hne, hdep⟩
        · cases h3
      · cases h2
    · cases h1
  · intro hr
    refine ⟨(), ?_, (), ?_, c, hr.replayed, (), ?_, rfl⟩
    · rw [if_pos ⟨⟨hr.ticket, hr.initCur⟩, hr.dirty⟩]
    · rw [if_pos ⟨⟨hr.posPer, hr.posExtra⟩, hr.underHard⟩]
    · rw [if_pos ⟨⟨⟨⟨⟨⟨⟨⟨hr.unpublished, hr.attempted⟩, hr.accepted⟩, hr.cursor⟩,
        hr.initialKeys⟩, hr.partialSQL⟩, hr.perState⟩, hr.nonemptyParents⟩, hr.depthBound⟩]

private theorem execute_some_iff (j : Job) (m : Machine) :
    execute j = some m ↔ ∃ c, readJob j = some c ∧ m = finish (cfg j) (start (cfg j) c) := by
  unfold execute
  cases h : readJob j with
  | none => simp
  | some c =>
    simp only [Option.map_some, Option.some.injEq]
    constructor
    · intro hm
      exact ⟨c, rfl, hm.symm⟩
    · rintro ⟨c', hc', hm⟩
      cases hc'
      exact hm.symm

theorem counts : ∀ j c, readJob j = some c →
    j.header.attempted = j.events.length ∧
    j.header.accepted = (j.events.filter fun e => e.grant.isSome).length ∧
    j.header.cursor = c.cursor ∧ j.header.partialSQL = c.tip.current := by
  intro j c hread
  have hr := (readJob_some_iff j c).mp hread
  have hlen := FrontierLab.Replay.Proof.exactLength
    j.env j.keys j.policy.perState (seed j.root) j.events c hr.replayed
  simp only [seed, List.length_nil, Nat.zero_add] at hlen
  exact ⟨hr.attempted.trans hlen.1, hr.accepted.trans hlen.2, hr.cursor, hr.partialSQL⟩

theorem stale : ∀ j c, readJob j = some c → ∀ h, readJob {j with header := h} = some c ↔ h = j.header := by
  intro j c hread h
  constructor
  · intro hread'
    have hr := (readJob_some_iff j c).mp hread
    have hr' := (readJob_some_iff {j with header := h} c).mp hread'
    cases h
    cases hj : j.header
    have hatt := hr'.attempted.trans hr.attempted.symm
    have hacc := hr'.accepted.trans hr.accepted.symm
    have hcur := hr'.cursor.trans hr.cursor.symm
    have hinit := hr'.initialKeys.trans hr.initialKeys.symm
    have hsql := hr'.partialSQL.trans hr.partialSQL.symm
    have hpub := hr'.unpublished.trans hr.unpublished.symm
    have hper := hr'.perState.trans hr.perState.symm
    simp only [hj] at hatt hacc hcur hinit hsql hpub hper
    subst hatt; subst hacc; subst hcur; subst hinit; subst hsql; subst hpub; subst hper
    rfl
  · rintro rfl
    exact hread

theorem oldCap : ∀ j c, readJob j = some c →
    (start (cfg j) c).core.bill.spent = j.header.attempted ∧
    (start (cfg j) c).core.bill.trials = 0 ∧
    valid (cfg j).lim (start (cfg j) c).core.bill := by
  intro j c hread
  have hr := (readJob_some_iff j c).mp hread
  refine ⟨?_, rfl, ?_, ?_, ?_⟩
  · simp [DFS.start, Meter.bills, hr.attempted]
  · have hhard : j.header.attempted < (cfg j).lim.hard := by
      have h := hr.underHard
      rw [hr.initialKeys] at h
      exact h
    simp only [DFS.start, Meter.bills, List.length_nil, Nat.add_zero]
    rw [← hr.attempted]
    exact Nat.le_of_lt hhard
  · simp [DFS.start, Meter.bills]
  · intro k
    have hcap := FrontierLab.Replay.Proof.cap
      j.env j.keys j.policy.perState j.root j.events c hr.replayed k
    simpa [DFS.start, Meter.bills, cfg, config, Meter.limits] using hcap

theorem prepared : ∀ j c, readJob j = some c →
    Spine.Line j.env j.root (Spine.stack c) ∧ Model.Admitted (cfg j) j.root (start (cfg j) c) := by
  intro j c hread
  have hr := (readJob_some_iff j c).mp hread
  have hline : Spine.Line j.env j.root (Spine.stack c) :=
    FrontierLab.Spine.Proof.line j.env j.keys j.policy.perState (seed j.root) j.events c j.root
      Spine.Line.rootOnly hr.replayed
  refine ⟨hline, FrontierLab.Model.Proof.init (cfg j) c,
    (FrontierLab.Publish.Proof.oldCap j c hread).2.2, ?_⟩
  intro t ht
  exact FrontierLab.Spine.Proof.fromRoot j.env j.root (Spine.stack c) hline t
    (List.mem_cons_of_mem c.tip ht)

theorem provenance : ∀ j m, execute j = some m → ∀ t ∈ m.core.saved,
    Path j.env j.root t ∧ t.initial = j.root.initial := by
  intro j m hex t ht
  rcases (execute_some_iff j m).mp hex with ⟨c, hread, rfl⟩
  have hadm := (FrontierLab.Publish.Proof.prepared j c hread).2
  have hreach := FrontierLab.Model.Proof.reachable (cfg j) j.root (start (cfg j) c)
    (potential (cfg j) (start (cfg j) c)) hadm
  have hp : Path j.env j.root t := hreach.2.2 t ht
  exact ⟨hp, Recovery.origin hp⟩

theorem noLeak : ∀ j m, execute j = some m → synced j.env j.root → ∀ t ∈ m.core.saved,
    Disjoint (active t.ledger) j.root.ledger.history := by
  intro j m hex hsync t ht
  exact Recovery.noReplay (FrontierLab.Publish.Proof.provenance j m hex t ht).1 hsync

theorem trace : ∀ j m, execute j = some m →
    m.core.bill.spent = j.events.length + m.log.length ∧
    m.core.bill.trials = m.log.length ∧
    ∀ i, m.core.bill.used i = (Replay.counts j.keys j.events).count i +
      (m.log.map (Audit.source (cfg j))).count i := by
  intro j m hex
  rcases (execute_some_iff j m).mp hex with ⟨c, hread, rfl⟩
  have hr := (readJob_some_iff j c).mp hread
  have hev := (FrontierLab.Replay.Proof.evidence
    j.env j.keys j.policy.perState (seed j.root) j.events c hr.replayed).1
  simp only [seed, List.nil_append] at hev
  have hbill := FrontierLab.Audit.Proof.exactBilling
    (cfg j) c (potential (cfg j) (start (cfg j) c))
  change (finish (cfg j) (start (cfg j) c)).core.bill =
    Meter.bills c.charges ((finish (cfg j) (start (cfg j) c)).log.map (Audit.source (cfg j))) at hbill
  rw [hbill, hev]
  refine ⟨?_, ?_, ?_⟩
  · simp [Meter.bills, Replay.counts]
  · simp [Meter.bills]
  · intro i
    simp [Meter.bills]

theorem total : ∀ j m, execute j = some m →
    m.core.bill.spent ≤ j.header.initialKeys * j.policy.perState ∧
    m.core.bill.spent ≤ j.policy.depth * j.policy.perState ∧
    (∀ n, j.policy.jobCap = some n → m.core.bill.spent ≤ n) ∧
    (∀ n, j.policy.requestCap = some n → m.core.bill.spent ≤ n) ∧
    m.log.length ≤ j.policy.extra ∧ ∀ i, m.core.bill.used i ≤ j.policy.perState := by
  intro j m hex
  rcases (execute_some_iff j m).mp hex with ⟨c, hread, hm⟩
  have hr := (readJob_some_iff j c).mp hread
  have hadm := (FrontierLab.Publish.Proof.prepared j c hread).2
  have hval : valid (cfg j).lim m.core.bill := by
    rw [hm]
    exact (FrontierLab.Model.Proof.reachable (cfg j) j.root (start (cfg j) c)
      (potential (cfg j) (start (cfg j) c)) hadm).2.1
  have hspent : m.core.bill.spent ≤ (Meter.limits j.policy j.header.initialKeys).hard := by
    rw [hr.initialKeys]
    exact hval.1
  rcases (FrontierLab.Meter.Proof.caps j.policy j.header.initialKeys m.core.bill.spent).mp hspent with
    ⟨h1, h2, h3, h4⟩
  have htr := (FrontierLab.Publish.Proof.trace j m hex).2.1
  have hlog : m.log.length ≤ j.policy.extra := by
    rw [← htr]
    exact hval.2.1
  exact ⟨h1, h2, h3, h4, hlog, hval.2.2⟩

theorem rejectCache : ∀ j m, execute j = some m →
    ∀ e ∈ m.log, Audit.label (cfg j) e ∉ edges j.keys j.events := by
  intro j m hex e he
  rcases (execute_some_iff j m).mp hex with ⟨c, hread, rfl⟩
  have hr := (readJob_some_iff j c).mp hread
  have hev := (FrontierLab.Replay.Proof.evidence
    j.env j.keys j.policy.perState (seed j.root) j.events c hr.replayed).2
  simp only [seed, List.nil_append] at hev
  rw [← hev]
  exact FrontierLab.Audit.Proof.neverOld (cfg j) c (potential (cfg j) (start (cfg j) c)) e he

theorem noDouble : ∀ j m, execute j = some m → (m.log.map (Audit.label (cfg j))).Nodup := by
  intro j m hex
  rcases (execute_some_iff j m).mp hex with ⟨c, _, rfl⟩
  exact FrontierLab.Audit.Proof.neverDouble (cfg j) c (potential (cfg j) (start (cfg j) c))

theorem fail : ∀ j, readJob j = none → deliver j = j.root.initial := by
  intro j hnone
  unfold deliver execute
  rw [hnone]
  rfl

theorem abandon : ∀ j m, execute j = some m → m.winner = none → deliver j = j.root.initial := by
  intro j m hex hwin
  unfold deliver
  rw [hex, Option.bind_some, hwin]

theorem outage : ∀ j m, execute j = some m → m.aborted = true → deliver j = j.root.initial := by
  intro j m hex hab
  rcases (execute_some_iff j m).mp hex with ⟨c, _, hm⟩
  change m = iterate (cfg j) (start (cfg j) c) (potential (cfg j) (start (cfg j) c)) at hm
  have hcut := FrontierLab.Model.Proof.unavailableCut (cfg j) (start (cfg j) c)
    (potential (cfg j) (start (cfg j) c)) (by rw [← hm]; exact hab)
  rcases hcut with hwin | hstart
  · exact FrontierLab.Publish.Proof.abandon j m hex (by rw [hm]; exact hwin)
  · cases hstart

theorem success : ∀ j m t, execute j = some m → m.winner = some t →
    Model.CleanReceipt j.env j.root t ∧ deliver j = t.current ∧
    (∃ n, 0 < n ∧ n ≤ j.policy.depth ∧ Model.DepthPath j.env j.root n t) := by
  intro j m t hex hwin
  rcases (execute_some_iff j m).mp hex with ⟨c, hread, hm⟩
  rcases FrontierLab.Publish.Proof.prepared j c hread with ⟨hline, hadm⟩
  change m = iterate (cfg j) (start (cfg j) c) (potential (cfg j) (start (cfg j) c)) at hm
  have hwin' : (iterate (cfg j) (start (cfg j) c) (potential (cfg j) (start (cfg j) c))).winner =
      some t := by
    rw [← hm]
    exact hwin
  have hcr : Model.CleanReceipt j.env j.root t :=
    (FrontierLab.Model.Proof.winner (cfg j) j.root (start (cfg j) c)
      (potential (cfg j) (start (cfg j) c)) t hadm rfl hwin').2
  have hdel : deliver j = t.current := by
    unfold deliver
    rw [hex, Option.bind_some, hwin]
    exact hcr.2.2.1
  have hbd : Model.ByDepth (cfg j) j.root (start (cfg j) c) :=
    FrontierLab.Model.Proof.seedDepth (cfg j) j.root c hline
  rcases FrontierLab.Model.Proof.winnerDepth (cfg j) j.root (start (cfg j) c)
      (potential (cfg j) (start (cfg j) c)) t hbd rfl hwin' with ⟨n, hpos, hle, hdp⟩
  exact ⟨hcr, hdel, ⟨n, hpos, Nat.le_trans hle (Nat.min_le_left _ _), hdp⟩⟩

theorem observable : ∀ j, deliver j ≠ j.root.initial →
    ∃ c t, readJob j = some c ∧ t ∈ Oracle.allLeaves (cfg j) c ∧
      t.current = deliver j ∧ Model.CleanReceipt j.env j.root t := by
  intro j hne
  cases hread : readJob j with
  | none =>
    exact absurd (FrontierLab.Publish.Proof.fail j hread) hne
  | some c =>
    let m := finish (cfg j) (start (cfg j) c)
    have hex : execute j = some m := (execute_some_iff j m).mpr ⟨c, hread, rfl⟩
    cases hwin : m.winner with
    | none =>
      exact absurd (FrontierLab.Publish.Proof.abandon j m hex hwin) hne
    | some t =>
      rcases FrontierLab.Publish.Proof.success j m t hex hwin with ⟨hcr, hdel, _⟩
      have hleaf : t ∈ Oracle.allLeaves (cfg j) c :=
        FrontierLab.Oracle.Proof.forecast (cfg j) c (potential (cfg j) (start (cfg j) c)) t hwin
      exact ⟨c, t, rfl, hleaf, hdel.symm, hcr⟩

theorem exactSearchBound : ∀ j c, readJob j = some c →
    execute j = some (iterate (cfg j) (start (cfg j) c)
      ((j.header.accepted + j.policy.extra) * (j.width+1))) := by
  intro j c hread
  have hr := (readJob_some_iff j c).mp hread
  have hbound : potential (cfg j) (start (cfg j) c) ≤
      (j.header.accepted + j.policy.extra) * (j.width + 1) := by
    rw [hr.accepted]
    exact FrontierLab.DFS.Proof.boundStart (cfg j) c
  have hdead : live (cfg j) (iterate (cfg j) (start (cfg j) c)
      ((j.header.accepted + j.policy.extra) * (j.width + 1))) = false :=
    FrontierLab.DFS.Proof.enough (cfg j) (start (cfg j) c) _ hbound
  have heq : iterate (cfg j) (start (cfg j) c)
      ((j.header.accepted + j.policy.extra) * (j.width + 1)) =
      finish (cfg j) (start (cfg j) c) :=
    FrontierLab.DFS.Proof.uniqueNormal (cfg j) (start (cfg j) c) _ hdead
  rw [heq]
  exact (execute_some_iff j _).mpr ⟨c, hread, rfl⟩

theorem idle : ∀ j m, execute j = some m → live (cfg j) m = false := by
  intro j m hex
  rcases (execute_some_iff j m).mp hex with ⟨c, _, rfl⟩
  exact FrontierLab.DFS.Proof.done (cfg j) (start (cfg j) c)

private lemma diamond_root_active : active Diamond.root.ledger = {0,1,2,3} := by
  ext x
  simp [Diamond.root, active, keys, key, emptyMap]

private lemma diamond_menu_avail (s : Session) (tr : Trial) (h : tr ∈ Diamond.menu s) :
    tr.unavailable = false := by
  unfold Diamond.menu at h
  rw [List.mem_filterMap] at h
  rcases h with ⟨x, _, hx⟩
  split at hx
  · cases hx; rfl
  · cases hx

private lemma diamond_choices_mem {s : Session} {att : Attempt} {q : Tree}
    (hcur : s.current = q)
    (hmenu : (⟨att, false⟩ : Trial) ∈
      ([Diamond.a, Diamond.b, Diamond.ab, Diamond.ba, Diamond.c, Diamond.d].filterMap
        fun x => if x.offer.source == q then some (⟨x, false⟩ : Trial) else none).take 2)
    (hne : (Diamond.keyPair.state q != Diamond.keyPair.state att.offer.sql) = true) :
    ⟨att, false⟩ ∈ Oracle.choices (Diamond.cfg 4) s := by
  unfold Oracle.choices Diamond.cfg Diamond.menu
  dsimp only
  rw [hcur, List.mem_filter]
  exact ⟨hmenu, hne⟩

private lemma active_ne_empty_of_accept {E : Environment} {s t : Session} {o : Offer}
    {r : Option ProofOfRun} (h : accept E s o r = some t) : active s.ledger ≠ ∅ := by
  intro hemp
  have hdec := Suite.Lab.Integration.decrease E s o r t h
  rw [hemp, Finset.card_empty] at hdec
  omega

theorem failureNotProof : ∃ j c m, readJob j = some c ∧ execute j = some m ∧
    Oracle.allLeaves (cfg j) c ≠ [] ∧ m.winner = none ∧ ¬ m.aborted ∧
    m.core.bill.trials < j.policy.extra ∧ m.core.bill.spent < (cfg j).lim.hard := by
  let p : Meter.Policy := ⟨5, 4, 4, none, none⟩
  let h : Header := ⟨3, 2, 1, 4, Diamond.qAB, false, 5⟩
  let j : Job := ⟨Diamond.world, Diamond.keyPair, p, Diamond.root, 2, Diamond.menu, h,
    [Diamond.first, Diamond.second, Diamond.refused]⟩
  have hcard : (active Diamond.root.ledger).card = 4 := by
    rw [diamond_root_active]
    decide
  have hcfg : cfg j = Diamond.cfg 4 := by
    unfold cfg config Diamond.cfg
    dsimp only [j, p]
    rw [hcard]
    rfl
  rcases FrontierLab.Diamond.Proof.blocked with ⟨m, hrun, hwin, hloglen⟩
  unfold Diamond.run at hrun
  simp only [bind, pure, Option.bind_eq_some_iff, Option.some.injEq] at hrun
  rcases hrun with ⟨c, hrep, rfl⟩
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
  have hparC : c.parents = [c1.tip, Diamond.root] := by
    rw [hpar3, hpar2, hpar1]
    rfl
  have htipCur : c.tip.current = Diamond.qAB := by
    rw [htip3]
    exact (Suite.Solution.all.integration.sourceIdentity _ _ _ _ _ hacc2).2.2
  have hcurC : c.cursor = 1 := by
    rw [hcur3, hcur2]
  have hlenC := FrontierLab.Replay.Proof.exactLength
    Diamond.world Diamond.keyPair 5 (seed Diamond.root)
    [Diamond.first, Diamond.second, Diamond.refused] c hrep
  have hchLen : c.charges.length = 3 := by
    simpa [seed] using hlenC.1
  have hparLen : c.parents.length = 2 := by
    rw [hparC]
    rfl
  have hread : readJob j = some c := by
    apply (readJob_some_iff j c).mpr
    refine
      { ticket := rfl
        initCur := rfl
        dirty := by rw [diamond_root_active]; decide
        posPer := by decide
        posExtra := by decide
        underHard := by decide
        replayed := hrep
        unpublished := rfl
        attempted := hchLen.symm
        accepted := hparLen.symm
        cursor := hcurC.symm
        initialKeys := hcard.symm
        partialSQL := htipCur.symm
        perState := rfl
        nonemptyParents := by rw [hparC]; exact List.cons_ne_nil _ _
        depthBound := by rw [hparLen]; decide }
  let m := finish (cfg j) (start (cfg j) c)
  have hmEq : m = finish (Diamond.cfg 4) (start (Diamond.cfg 4) c) := by
    dsimp only [m]
    rw [hcfg]
  have hex : execute j = some m := (execute_some_iff j m).mpr ⟨c, hread, rfl⟩
  have hwinM : m.winner = none := by rw [hmEq]; exact hwin
  have hlogM : m.log.length = 2 := by rw [hmEq]; exact hloglen
  have hnotAb : ¬ m.aborted := by
    intro hab
    have hab' : (iterate (cfg j) (start (cfg j) c)
        (potential (cfg j) (start (cfg j) c))).aborted = true := hab
    rcases (FrontierLab.Audit.Proof.abortIff (cfg j) c
        (potential (cfg j) (start (cfg j) c))).mp hab' with ⟨e, rest, hlog, _, hun⟩
    have hmem : e ∈ (iterate (cfg j) (start (cfg j) c)
        (potential (cfg j) (start (cfg j) c))).log := by
      rw [hlog]
      exact List.mem_cons_self ..
    have hmenu : e.trial ∈ ((cfg j).options e.src).take (cfg j).width :=
      FrontierLab.Audit.Proof.fromMenu (cfg j) c (potential (cfg j) (start (cfg j) c)) e hmem
    have hin : e.trial ∈ Diamond.menu e.src := List.mem_of_mem_take hmenu
    have hfalse : e.trial.unavailable = false := diamond_menu_avail e.src e.trial hin
    rw [hfalse] at hun
    cases hun
  have htrace := FrontierLab.Publish.Proof.trace j m hex
  have htrials : m.core.bill.trials < j.policy.extra := by
    rw [htrace.2.1, hlogM]
    decide
  have hspent : m.core.bill.spent < (cfg j).lim.hard := by
    rw [htrace.1, hlogM, hcfg]
    decide
  have hleaves : Oracle.allLeaves (cfg j) c ≠ [] := by
    rw [hcfg]
    rcases FrontierLab.Diamond.Proof.obstruction.2 with ⟨u, hfol, hclean, _⟩
    change ((accept Diamond.world Diamond.root Diamond.b.offer Diamond.b.proofOfRun).bind
      fun s1 => (accept Diamond.world s1 Diamond.ba.offer Diamond.ba.proofOfRun).bind
        fun s2 => (accept Diamond.world s2 Diamond.c.offer Diamond.c.proofOfRun).bind
          fun s3 => accept Diamond.world s3 Diamond.d.offer Diamond.d.proofOfRun) = some u at hfol
    rw [Option.bind_eq_some_iff] at hfol
    rcases hfol with ⟨s1, ha1, hfol1⟩
    rw [Option.bind_eq_some_iff] at hfol1
    rcases hfol1 with ⟨s2, ha2, hfol2⟩
    rw [Option.bind_eq_some_iff] at hfol2
    rcases hfol2 with ⟨s3, ha3, ha4⟩
    have hc1 : s1.current = Diamond.qB :=
      (Suite.Solution.all.integration.sourceIdentity _ _ _ _ _ ha1).2.2
    have hc2 : s2.current = Diamond.qAB :=
      (Suite.Solution.all.integration.sourceIdentity _ _ _ _ _ ha2).2.2
    have hc3 : s3.current = Diamond.qC :=
      (Suite.Solution.all.integration.sourceIdentity _ _ _ _ _ ha3).2.2
    have hch0 : ⟨Diamond.b, false⟩ ∈ Oracle.choices (Diamond.cfg 4) Diamond.root := by
      apply diamond_choices_mem (q := Diamond.q0) rfl _ (by decide)
      have h0 : (Diamond.a.offer.source == Diamond.q0) = true := by decide
      have h1 : (Diamond.b.offer.source == Diamond.q0) = true := by decide
      have h2 : (Diamond.ab.offer.source == Diamond.q0) = false := by decide
      have h3 : (Diamond.ba.offer.source == Diamond.q0) = false := by decide
      have h4 : (Diamond.c.offer.source == Diamond.q0) = false := by decide
      have h5 : (Diamond.d.offer.source == Diamond.q0) = false := by decide
      simp [List.filterMap, h0, h1, h2, h3, h4, h5]
    have hch1 : ⟨Diamond.ba, false⟩ ∈ Oracle.choices (Diamond.cfg 4) s1 := by
      apply diamond_choices_mem hc1 _ (by decide)
      have h0 : (Diamond.a.offer.source == Diamond.qB) = false := by decide
      have h1 : (Diamond.b.offer.source == Diamond.qB) = false := by decide
      have h2 : (Diamond.ab.offer.source == Diamond.qB) = false := by decide
      have h3 : (Diamond.ba.offer.source == Diamond.qB) = true := by decide
      have h4 : (Diamond.c.offer.source == Diamond.qB) = false := by decide
      have h5 : (Diamond.d.offer.source == Diamond.qB) = false := by decide
      simp [List.filterMap, h0, h1, h2, h3, h4, h5]
    have hch2 : ⟨Diamond.c, false⟩ ∈ Oracle.choices (Diamond.cfg 4) s2 := by
      apply diamond_choices_mem hc2 _ (by decide)
      have h0 : (Diamond.a.offer.source == Diamond.qAB) = false := by decide
      have h1 : (Diamond.b.offer.source == Diamond.qAB) = false := by decide
      have h2 : (Diamond.ab.offer.source == Diamond.qAB) = false := by decide
      have h3 : (Diamond.ba.offer.source == Diamond.qAB) = false := by decide
      have h4 : (Diamond.c.offer.source == Diamond.qAB) = true := by decide
      have h5 : (Diamond.d.offer.source == Diamond.qAB) = false := by decide
      simp [List.filterMap, h0, h1, h2, h3, h4, h5]
    have hch3 : ⟨Diamond.d, false⟩ ∈ Oracle.choices (Diamond.cfg 4) s3 := by
      apply diamond_choices_mem hc3 _ (by decide)
      have h0 : (Diamond.a.offer.source == Diamond.qC) = false := by decide
      have h1 : (Diamond.b.offer.source == Diamond.qC) = false := by decide
      have h2 : (Diamond.ab.offer.source == Diamond.qC) = false := by decide
      have h3 : (Diamond.ba.offer.source == Diamond.qC) = false := by decide
      have h4 : (Diamond.c.offer.source == Diamond.qC) = false := by decide
      have h5 : (Diamond.d.offer.source == Diamond.qC) = true := by decide
      simp [List.filterMap, h0, h1, h2, h3, h4, h5]
    have hcan : Oracle.Can (Diamond.cfg 4) Diamond.root 4 u :=
      Oracle.Can.via hch0 ha1 (active_ne_empty_of_accept ha2)
        (Oracle.Can.via hch1 ha2 (active_ne_empty_of_accept ha3)
          (Oracle.Can.via hch2 ha3 (active_ne_empty_of_accept ha4)
            (Oracle.Can.terminal hch3 ha4 hclean)))
    have hfr : freshFrame (Diamond.cfg 4) Diamond.root 0 ∈ frames (Diamond.cfg 4) c.parents := by
      rw [hparC]
      simp [frames]
    have hmemU : u ∈ Oracle.allLeaves (Diamond.cfg 4) c :=
      (FrontierLab.Oracle.Proof.parent (Diamond.cfg 4) c u).mpr
        ⟨freshFrame (Diamond.cfg 4) Diamond.root 0, hfr, 4, by decide, hcan⟩
    intro hnil
    rw [hnil] at hmemU
    cases hmemU
  exact ⟨j, c, m, hread, hex, hleaves, hwinM, hnotAb, htrials, hspent⟩

theorem targets : Goals :=
  ⟨FrontierLab.Publish.Proof.counts,
   FrontierLab.Publish.Proof.stale,
   FrontierLab.Publish.Proof.oldCap,
   FrontierLab.Publish.Proof.prepared,
   FrontierLab.Publish.Proof.provenance,
   FrontierLab.Publish.Proof.noLeak,
   FrontierLab.Publish.Proof.trace,
   FrontierLab.Publish.Proof.total,
   FrontierLab.Publish.Proof.rejectCache,
   FrontierLab.Publish.Proof.noDouble,
   FrontierLab.Publish.Proof.fail,
   FrontierLab.Publish.Proof.abandon,
   FrontierLab.Publish.Proof.outage,
   FrontierLab.Publish.Proof.success,
   FrontierLab.Publish.Proof.observable,
   FrontierLab.Publish.Proof.exactSearchBound,
   FrontierLab.Publish.Proof.idle,
   FrontierLab.Publish.Proof.failureNotProof⟩

end FrontierLab.Publish.Proof
