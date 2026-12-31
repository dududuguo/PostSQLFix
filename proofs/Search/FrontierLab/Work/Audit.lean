import FrontierLab.Audit
import FrontierLab.Work.Simulation
import FrontierLab.Work.Meter
set_option autoImplicit false
namespace FrontierLab.Audit.Proof
open Suite PostSQLFix.Transport Recovery DFS Replay

structure Inv (g : Config) (c : Checkpoint) (m : Machine) : Prop where
  tracked : Tracked m
  submenus : ∀ p ∈ m.todo, offeredAt g p
  sourceBound : ∀ e ∈ m.log, ValidEntry g e
  fromMenu : ∀ e ∈ m.log, e.trial ∈ (g.options e.src).take g.width
  fullAudit : m.core.saved = m.log.filterMap Entry.child ++ c.parents
  fullCache : m.seen = m.log.map (label g) ++ c.seen
  neverDouble : (m.log.map (label g)).Nodup
  neverOld : ∀ e ∈ m.log, label g e ∉ c.seen
  exactBilling : m.core.bill = Meter.bills c.charges (m.log.map (source g))
  numbering : Numbered g (Meter.bills c.charges []) m.log
  terminalIff : ∀ u, m.winner = some u ↔
    ∃ e rest, m.log = e::rest ∧ e.child = some u ∧ active u.ledger = ∅
  abortIff : m.aborted = true ↔
    ∃ e rest, m.log = e::rest ∧ e.child = none ∧ e.trial.unavailable = true
  ancestors : ∀ pre e post, m.log = pre ++ e::post →
    e.src ∈ post.filterMap Entry.child ++ c.parents
  noHiddenTerminal : ∀ e es, m.log = e::es →
    ∀ a ∈ es, ∀ s, a.child = some s → active s.ledger ≠ ∅

private theorem frames_submenus (g : Config) (xs : List Session) :
    ∀ p ∈ frames g xs, offeredAt g p := by
  induction xs with
  | nil =>
    intro p hp
    cases hp
  | cons s ss ih =>
    intro p hp
    rw [frames, List.mem_cons] at hp
    rcases hp with rfl | hp'
    · exact List.Sublist.refl _
    · exact ih p hp'

private theorem debit_used_bounds {l : Limits} {b c : Bills} {k : Nat}
    (h : debit l b k = some c) : 0 < c.used k ∧ c.used k ≤ l.perState := by
  have hk : c.used k = b.used k + 1 := by
    simpa using (Recovery.charge h).2.2 k
  unfold debit at h
  split at h
  · rename_i hcond
    exact ⟨by omega, by omega⟩
  · cases h

private theorem live_fields {g : Config} {m : Machine} (hl : live g m = true) :
    m.winner = none ∧ m.aborted = false := by
  simp only [live, Bool.and_eq_true, Bool.not_eq_true'] at hl
  cases hw : m.winner with
  | none => exact ⟨rfl, hl.1.1.2⟩
  | some _ => simp [hw] at hl

private theorem allowed_unpack {g : Config} {m : Machine} {s : Session} {t : Trial}
    (ha : allowed g m s t = true) :
    g.keys.state s.current ≠ g.keys.state t.a.offer.sql ∧ edgeId g s t ∉ m.seen := by
  simp only [allowed, Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at ha
  refine ⟨ha.1, ?_⟩
  intro hmem
  have hcont : m.seen.contains (edgeId g s t) = true := List.contains_iff_mem.mpr hmem
  rw [ha.2] at hcont
  cases hcont

private theorem record_log (g : Config) (m : Machine) (p : Frame) (t : Trial)
    (b : Bills) (rest : List Frame) :
    (record g m p t b rest).log =
      Entry.mk p.src p.level t (b.used (g.keys.state p.src.current)) (outcome g p.src t) :: m.log := by
  unfold record
  cases outcome g p.src t with
  | none => rfl
  | some u =>
    by_cases hact : active u.ledger = ∅ <;> simp [hact]

private theorem record_seen (g : Config) (m : Machine) (p : Frame) (t : Trial)
    (b : Bills) (rest : List Frame) :
    (record g m p t b rest).seen = edgeId g p.src t :: m.seen := by
  unfold record
  cases outcome g p.src t with
  | none => rfl
  | some u =>
    by_cases hact : active u.ledger = ∅ <;> simp [hact]

private theorem bills_cons (xs ys : List Nat) (k : Nat) (b : Bills)
    (hl : Limits) (hb : debit hl (Meter.bills xs ys) k = some b) :
    b = Meter.bills xs (k :: ys) := by
  obtain ⟨hs, ht, hu⟩ := Recovery.charge hb
  apply FrontierLab.Meter.Proof.bills_ext
  · simp only [Meter.bills, List.length_cons] at hs ⊢
    omega
  · intro j
    have huj := hu j
    simp only [Meter.bills, List.count_cons] at huj ⊢
    by_cases hjk : j = k
    · subst hjk
      simp [huj]
      omega
    · have hne : (k == j) = false := beq_eq_false_iff_ne.mpr (Ne.symm hjk)
      simp [hjk, hne, huj]
  · simp only [Meter.bills, List.length_cons] at ht ⊢
    omega

theorem inv_start (g : Config) (c : Checkpoint) : Inv g c (start g c) := by
  refine
    { tracked := FrontierLab.Model.Proof.init g c
      submenus := frames_submenus g c.parents
      sourceBound := fun _ he => nomatch he
      fromMenu := fun _ he => nomatch he
      fullAudit := rfl
      fullCache := rfl
      neverDouble := List.nodup_nil
      neverOld := fun _ he => nomatch he
      exactBilling := rfl
      numbering := fun pre e post h => by cases pre <;> cases h
      terminalIff := fun _ => ⟨fun h => (by cases h), fun ⟨_, _, h, _, _⟩ => (by cases h)⟩
      abortIff := ⟨fun h => (by cases h), fun ⟨_, _, h, _, _⟩ => (by cases h)⟩
      ancestors := fun pre e post h => by cases pre <;> cases h
      noHiddenTerminal := fun _ _ h => by cases h }

theorem inv_tick (g : Config) (c : Checkpoint) (m : Machine) (h : Inv g c m) :
    Inv g c (tick g m) := by
  rcases FrontierLab.DFS.Proof.tick_cases g m with
    htick | ⟨p, ps, _, ht, htick⟩ | ⟨p, ps, t, ts, b, hl, ht, hd, hp, hb, ⟨_, htick⟩ | ⟨ha, htick⟩⟩
  · rw [htick]; exact h
  · rw [htick]
    exact
      { tracked := fun q hq => h.tracked q (by rw [ht]; exact List.mem_cons_of_mem p hq)
        submenus := fun q hq => h.submenus q (by rw [ht]; exact List.mem_cons_of_mem p hq)
        sourceBound := h.sourceBound
        fromMenu := h.fromMenu
        fullAudit := h.fullAudit
        fullCache := h.fullCache
        neverDouble := h.neverDouble
        neverOld := h.neverOld
        exactBilling := h.exactBilling
        numbering := h.numbering
        terminalIff := h.terminalIff
        abortIff := h.abortIff
        ancestors := h.ancestors
        noHiddenTerminal := h.noHiddenTerminal }
  · rw [htick]
    have hsubp : offeredAt g p := h.submenus p (by rw [ht]; exact List.mem_cons_self ..)
    have hsubts : offeredAt g { p with pending := ts } := by
      unfold offeredAt at hsubp ⊢
      rw [hp] at hsubp
      exact List.Sublist.trans (List.Sublist.cons t (List.Sublist.refl ts)) hsubp
    exact
      { tracked := fun q hq => by
          rw [List.mem_cons] at hq
          rcases hq with rfl | hq'
          · exact h.tracked p (by rw [ht]; exact List.mem_cons_self ..)
          · exact h.tracked q (by rw [ht]; exact List.mem_cons_of_mem p hq')
        submenus := fun q hq => by
          rw [List.mem_cons] at hq
          rcases hq with rfl | hq'
          · exact hsubts
          · exact h.submenus q (by rw [ht]; exact List.mem_cons_of_mem p hq')
        sourceBound := h.sourceBound
        fromMenu := h.fromMenu
        fullAudit := h.fullAudit
        fullCache := h.fullCache
        neverDouble := h.neverDouble
        neverOld := h.neverOld
        exactBilling := h.exactBilling
        numbering := h.numbering
        terminalIff := h.terminalIff
        abortIff := h.abortIff
        ancestors := h.ancestors
        noHiddenTerminal := h.noHiddenTerminal }
  · have htr' : Tracked (tick g m) := FrontierLab.Model.Proof.stepTracked g m h.tracked
    rw [htick] at htr' ⊢
    let rest := { p with pending := ts } :: ps
    let ev := Entry.mk p.src p.level t (b.used (g.keys.state p.src.current)) (outcome g p.src t)
    have hlog : (record g m p t b rest).log = ev :: m.log := record_log g m p t b rest
    have hseen : (record g m p t b rest).seen = edgeId g p.src t :: m.seen :=
      record_seen g m p t b rest
    have hcore : (record g m p t b rest).core = ⟨(outcome g p.src t).toList ++ m.core.saved, b⟩ :=
      FrontierLab.Model.Proof.record_core g m p t b rest
    have hsubp : offeredAt g p := h.submenus p (by rw [ht]; exact List.mem_cons_self ..)
    have hsubrest : ∀ q ∈ rest, offeredAt g q := by
      intro q hq
      rw [List.mem_cons] at hq
      rcases hq with rfl | hq'
      · unfold offeredAt at hsubp ⊢
        rw [hp] at hsubp
        exact List.Sublist.trans (List.Sublist.cons t (List.Sublist.refl ts)) hsubp
      · exact h.submenus q (by rw [ht]; exact List.mem_cons_of_mem p hq')
    have hsub' : ∀ q ∈ (record g m p t b rest).todo, offeredAt g q := by
      unfold record
      cases outcome g p.src t with
      | none => exact hsubrest
      | some u =>
        by_cases hact : active u.ledger = ∅
        · simp only [hact, ↓reduceIte]
          exact hsubrest
        · simp only [hact, ↓reduceIte]
          intro q hq
          rw [List.mem_cons] at hq
          rcases hq with rfl | hq'
          · exact List.Sublist.refl _
          · exact hsubrest q hq'
    obtain ⟨hneq, hnotseen⟩ := allowed_unpack ha
    obtain ⟨hpos, hle⟩ := debit_used_bounds hb
    have hvalid_ev : ValidEntry g ev := ⟨hd, rfl, hneq, hpos, hle⟩
    have htmenu : t ∈ (g.options p.src).take g.width := by
      unfold offeredAt at hsubp
      rw [hp] at hsubp
      exact hsubp.subset (List.mem_cons_self ..)
    have hnotold : edgeId g p.src t ∉ c.seen := by
      intro hc
      apply hnotseen
      rw [h.fullCache]
      exact List.mem_append_right _ hc
    have hnotlog : edgeId g p.src t ∉ m.log.map (label g) := by
      intro hl'
      apply hnotseen
      rw [h.fullCache]
      exact List.mem_append_left _ hl'
    have hbill : b = Meter.bills c.charges (g.keys.state p.src.current :: m.log.map (source g)) := by
      rw [h.exactBilling] at hb
      exact bills_cons c.charges (m.log.map (source g)) (g.keys.state p.src.current) b g.lim hb
    obtain ⟨hwin0, _⟩ := live_fields hl
    have hpsrc : p.src ∈ m.log.filterMap Entry.child ++ c.parents := by
      rw [← h.fullAudit]
      exact h.tracked p (by rw [ht]; exact List.mem_cons_self ..)
    refine
      { tracked := htr'
        submenus := hsub'
        sourceBound := fun e he => by
          rw [hlog, List.mem_cons] at he
          rcases he with rfl | he'
          · exact hvalid_ev
          · exact h.sourceBound e he'
        fromMenu := fun e he => by
          rw [hlog, List.mem_cons] at he
          rcases he with rfl | he'
          · exact htmenu
          · exact h.fromMenu e he'
        fullAudit := by
          rw [hcore, hlog, h.fullAudit]
          dsimp only
          cases ho : outcome g p.src t with
          | none => simp [ev, ho]
          | some u => simp [ev, ho]
        fullCache := by
          rw [hseen, hlog, h.fullCache]
          rfl
        neverDouble := by
          rw [hlog, List.map_cons, List.nodup_cons]
          exact ⟨hnotlog, h.neverDouble⟩
        neverOld := fun e he => by
          rw [hlog, List.mem_cons] at he
          rcases he with rfl | he'
          · exact hnotold
          · exact h.neverOld e he'
        exactBilling := by
          rw [hcore, hlog]
          exact hbill
        numbering := fun pre e post heq => by
          rw [hlog] at heq
          cases pre with
          | nil =>
            cases heq
            have hch := (Recovery.charge hb).2.2 (g.keys.state p.src.current)
            have hused : m.core.bill.used (g.keys.state p.src.current) =
                (Meter.bills c.charges []).used (g.keys.state p.src.current) +
                  (m.log.map (source g)).count (g.keys.state p.src.current) := by
              rw [h.exactBilling]
              simp [Meter.bills]
            simpa [ev, source, hused] using hch
          | cons _ pre' =>
            injection heq with _ htail
            exact h.numbering pre' e post htail
        terminalIff := fun u => by
          rw [hlog]
          unfold record
          cases ho : outcome g p.src t with
          | none =>
            constructor
            · intro hnone
              cases hnone
            · rintro ⟨e, xs, hcons, hch, _⟩
              cases hcons
              simp [ev, ho] at hch
          | some v =>
            by_cases hact : active v.ledger = ∅
            · simp only [hact, ↓reduceIte, Option.some.injEq]
              constructor
              · rintro rfl
                exact ⟨ev, m.log, rfl, ho, hact⟩
              · rintro ⟨e, xs, hcons, hch, _⟩
                cases hcons
                have hveq : some v = some u := by simpa [ev, ho] using hch
                cases hveq
                rfl
            · simp only [hact, ↓reduceIte]
              constructor
              · intro hnone
                cases hnone
              · rintro ⟨e, xs, hcons, hch, huact⟩
                cases hcons
                have hveq : some v = some u := by simpa [ev, ho] using hch
                cases hveq
                exact False.elim (hact huact)
        abortIff := by
          rw [hlog]
          unfold record
          cases ho : outcome g p.src t with
          | none =>
            constructor
            · intro htun
              exact ⟨ev, m.log, rfl, ho, htun⟩
            · rintro ⟨e, xs, hcons, _, htun⟩
              cases hcons
              exact htun
          | some v =>
            by_cases hact : active v.ledger = ∅
            · simp only [hact, ↓reduceIte]
              constructor
              · intro hf
                cases hf
              · rintro ⟨e, xs, hcons, hch, _⟩
                cases hcons
                simp [ev, ho] at hch
            · simp only [hact, ↓reduceIte]
              constructor
              · intro hf
                cases hf
              · rintro ⟨e, xs, hcons, hch, _⟩
                cases hcons
                simp [ev, ho] at hch
        ancestors := fun pre e post heq => by
          rw [hlog] at heq
          cases pre with
          | nil =>
            cases heq
            exact hpsrc
          | cons _ pre' =>
            injection heq with _ htail
            exact h.ancestors pre' e post htail
        noHiddenTerminal := fun e es heq a ha s hch => by
          rw [hlog] at heq
          cases heq
          cases hmlog : m.log with
          | nil =>
            rw [hmlog] at ha
            cases ha
          | cons e₀ es₀ =>
            rw [hmlog, List.mem_cons] at ha
            rcases ha with rfl | ha'
            · intro hact
              have hwin := (h.terminalIff s).mpr ⟨a, es₀, hmlog, hch, hact⟩
              rw [hwin0] at hwin
              cases hwin
            · exact h.noHiddenTerminal e₀ es₀ hmlog a ha' s hch }

theorem invariant_all (g : Config) (c : Checkpoint) (n : Nat) :
    Inv g c (iterate g (start g c) n) := by
  induction n with
  | zero => exact inv_start g c
  | succ n ih => exact inv_tick g c (iterate g (start g c) n) ih

private theorem split_mem {α : Type*} {x : α} {xs : List α} (h : x ∈ xs) :
    ∃ pre post, xs = pre ++ x :: post := by
  induction xs with
  | nil => cases h
  | cons y ys ih =>
    rcases List.mem_cons.mp h with rfl | h'
    · exact ⟨[], ys, rfl⟩
    · rcases ih h' with ⟨pre, post, rfl⟩
      exact ⟨y :: pre, post, rfl⟩

theorem Inv.sourcePresent {g : Config} {c : Checkpoint} {m : Machine} (h : Inv g c m) :
    ∀ e ∈ m.log, e.src ∈ m.core.saved := by
  intro e he
  rcases split_mem he with ⟨pre, post, hlog⟩
  have hanc := h.ancestors pre e post hlog
  rw [h.fullAudit, hlog, List.filterMap_append]
  rcases List.mem_append.mp hanc with hpost | hpar
  · apply List.mem_append_left
    apply List.mem_append_right
    cases hc : e.child with
    | none => simpa [hc] using hpost
    | some u =>
      simp only [List.filterMap_cons, hc]
      exact List.mem_cons_of_mem u hpost
  · exact List.mem_append_right _ hpar

theorem tick_log_cases (g : Config) (m : Machine) :
    (tick g m).log = m.log ∨ ∃ e, (tick g m).log = e :: m.log := by
  rcases FrontierLab.DFS.Proof.tick_cases g m with
    h | ⟨_, _, _, _, h⟩ | ⟨p, ps, t, ts, b, _, _, _, _, _, ⟨_, h⟩ | ⟨_, h⟩⟩
  · left; rw [h]
  · left; rw [h]
  · left; rw [h]
  · right
    rw [h, record_log]
    exact ⟨_, rfl⟩

theorem sourceBound : ∀ g c n, ∀ e ∈ (iterate g (start g c) n).log, ValidEntry g e :=
  fun g c n => (invariant_all g c n).sourceBound

theorem fromMenu : ∀ g c n, ∀ e ∈ (iterate g (start g c) n).log,
    e.trial ∈ (g.options e.src).take g.width :=
  fun g c n => (invariant_all g c n).fromMenu

theorem submenus : ∀ g c n, ∀ p ∈ (iterate g (start g c) n).todo, offeredAt g p :=
  fun g c n => (invariant_all g c n).submenus

theorem sourcePresent : ∀ g c n, ∀ e ∈ (iterate g (start g c) n).log,
    e.src ∈ (iterate g (start g c) n).core.saved :=
  fun g c n => (invariant_all g c n).sourcePresent

theorem fullAudit : ∀ g c n,
    let m := iterate g (start g c) n
    m.core.saved = m.log.filterMap Entry.child ++ c.parents :=
  fun g c n => (invariant_all g c n).fullAudit

theorem fullCache : ∀ g c n,
    let m := iterate g (start g c) n
    m.seen = m.log.map (label g) ++ c.seen :=
  fun g c n => (invariant_all g c n).fullCache

theorem neverDouble : ∀ g c n, ((iterate g (start g c) n).log.map (label g)).Nodup :=
  fun g c n => (invariant_all g c n).neverDouble

theorem neverOld : ∀ g c n, ∀ e ∈ (iterate g (start g c) n).log, label g e ∉ c.seen :=
  fun g c n => (invariant_all g c n).neverOld

theorem exactBilling : ∀ g c n,
    let m := iterate g (start g c) n
    m.core.bill = Meter.bills c.charges (m.log.map (source g)) :=
  fun g c n => (invariant_all g c n).exactBilling

theorem numbering : ∀ g c n,
    Numbered g (Meter.bills c.charges []) (iterate g (start g c) n).log :=
  fun g c n => (invariant_all g c n).numbering

theorem continuity : ∀ g c n k,
    (iterate g (start g c) n).log.IsSuffix (iterate g (start g c) (n+k)).log := by
  intro g c n k
  induction k with
  | zero => exact ⟨[], rfl⟩
  | succ k ih =>
    have hstep : (iterate g (start g c) (n + k)).log.IsSuffix
        (iterate g (start g c) (n + (k + 1))).log := by
      rcases tick_log_cases g (iterate g (start g c) (n + k)) with h | ⟨e, h⟩
      · rw [Nat.add_succ, iterate, h]
      · rw [Nat.add_succ, iterate, h]
        exact ⟨[e], rfl⟩
    exact List.IsSuffix.trans ih hstep

theorem completePrefix : ∀ g c n e rest, (iterate g (start g c) n).log = e::rest →
    ∃ j, j < n ∧ (iterate g (start g c) j).log = rest ∧
      (iterate g (start g c) (j+1)).log = e::rest := by
  intro g c n e rest h
  induction n with
  | zero => cases h
  | succ n ih =>
    rcases tick_log_cases g (iterate g (start g c) n) with hsame | ⟨e', hcons⟩
    · rw [iterate, hsame] at h
      obtain ⟨j, hj, h1, h2⟩ := ih h
      exact ⟨j, Nat.lt_succ_of_lt hj, h1, h2⟩
    · rw [iterate, hcons] at h
      cases h
      exact ⟨n, Nat.lt_succ_self n, rfl, by rw [iterate, hcons]⟩

theorem terminalIff : ∀ g c n u, (iterate g (start g c) n).winner = some u ↔
    ∃ e rest, (iterate g (start g c) n).log = e::rest ∧ e.child = some u ∧ active u.ledger = ∅ :=
  fun g c n => (invariant_all g c n).terminalIff

theorem abortIff : ∀ g c n, (iterate g (start g c) n).aborted = true ↔
    ∃ e rest, (iterate g (start g c) n).log = e::rest ∧
      e.child = none ∧ e.trial.unavailable = true :=
  fun g c n => (invariant_all g c n).abortIff

theorem ancestors : ∀ g c n pre e post, (iterate g (start g c) n).log = pre ++ e::post →
    e.src ∈ post.filterMap Entry.child ++ c.parents :=
  fun g c n => (invariant_all g c n).ancestors

theorem noHiddenTerminal : ∀ g c n e es, (iterate g (start g c) n).log = e::es →
    ∀ a ∈ es, ∀ s, a.child = some s → active s.ledger ≠ ∅ :=
  fun g c n => (invariant_all g c n).noHiddenTerminal

theorem pathTrace : ∀ g s c n, Spine.Line g.env s (Spine.stack c) →
    ∀ e ∈ (iterate g (start g c) n).log, Model.DepthPath g.env s e.level e.src := by
  intro g s c n hline
  have hseed : Model.ByDepth g s (start g c) := FrontierLab.Model.Proof.seedDepth g s c hline
  induction n with
  | zero =>
    intro e he
    cases he
  | succ n ih =>
    let u := iterate g (start g c) n
    have hbd : Model.ByDepth g s u := FrontierLab.Model.Proof.frontier g s (start g c) n hseed
    rcases FrontierLab.DFS.Proof.tick_cases g u with
      h | ⟨_, _, _, _, h⟩ | ⟨p, ps, t, ts, b, _, ht, _, _, _, ⟨_, h⟩ | ⟨_, h⟩⟩
    · rw [iterate, h]; exact ih
    · rw [iterate, h]; exact ih
    · rw [iterate, h]; exact ih
    · intro e he
      rw [iterate, h, record_log, List.mem_cons] at he
      rcases he with rfl | he'
      · exact hbd p (by rw [ht]; exact List.mem_cons_self ..)
      · exact ih e he'

theorem targets : Goals :=
  ⟨FrontierLab.Audit.Proof.sourceBound,
   FrontierLab.Audit.Proof.fromMenu,
   FrontierLab.Audit.Proof.submenus,
   FrontierLab.Audit.Proof.sourcePresent,
   FrontierLab.Audit.Proof.fullAudit,
   FrontierLab.Audit.Proof.fullCache,
   FrontierLab.Audit.Proof.neverDouble,
   FrontierLab.Audit.Proof.neverOld,
   FrontierLab.Audit.Proof.exactBilling,
   FrontierLab.Audit.Proof.numbering,
   FrontierLab.Audit.Proof.continuity,
   FrontierLab.Audit.Proof.completePrefix,
   FrontierLab.Audit.Proof.terminalIff,
   FrontierLab.Audit.Proof.abortIff,
   FrontierLab.Audit.Proof.ancestors,
   FrontierLab.Audit.Proof.noHiddenTerminal,
   FrontierLab.Audit.Proof.pathTrace⟩

end FrontierLab.Audit.Proof
