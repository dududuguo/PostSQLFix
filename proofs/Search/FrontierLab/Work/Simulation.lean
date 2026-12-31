import FrontierLab.Simulation
import FrontierLab.Work.Scheduler
import FrontierLab.Work.Spine
import FrontierLab.Work.Dominance
set_option autoImplicit false
namespace FrontierLab.Model.Proof
open Suite PostSQLFix.Transport Recovery Replay DFS

theorem frozen (g : Config) (m : Machine) : live g m = false → ∀ n, iterate g m n = m :=
  FrontierLab.DFS.Proof.absorbing g m

theorem live_false_of_winner (g : Config) (m : Machine) (t : Session)
    (hw : m.winner = some t) : live g m = false := by
  simp [live, hw]

theorem live_false_of_winner_ne_none (g : Config) (m : Machine)
    (hw : m.winner ≠ none) : live g m = false := by
  cases h : m.winner with
  | none => exact absurd h hw
  | some t => exact live_false_of_winner g m t h

theorem live_false_of_aborted (g : Config) (m : Machine)
    (ha : m.aborted = true) : live g m = false := by
  simp [live, ha]

theorem tick_log_le (g : Config) (m : Machine) : m.log.length ≤ (tick g m).log.length := by
  rcases FrontierLab.DFS.Proof.tickCost g m with h | h <;> omega

theorem iterate_log_le (g : Config) (m : Machine) (n : Nat) :
    m.log.length ≤ (iterate g m n).log.length := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => exact Nat.le_trans ih (tick_log_le g (iterate g m n))

private theorem frames_src_mem (g : Config) (xs : List Session) :
    ∀ p ∈ frames g xs, p.src ∈ xs := by
  induction xs with
  | nil =>
    intro p hp
    cases hp
  | cons s ss ih =>
    intro p hp
    rw [frames, List.mem_cons] at hp
    rcases hp with rfl | hp'
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem s (ih p hp')

theorem init : ∀ g c, Tracked (start g c) := by
  intro g c p hp
  exact frames_src_mem g c.parents p hp

theorem record_core (g : Config) (m : Machine) (p : Frame) (t : Trial)
    (b : Bills) (rest : List Frame) :
    (record g m p t b rest).core = ⟨(outcome g p.src t).toList ++ m.core.saved, b⟩ := by
  unfold record
  cases outcome g p.src t with
  | none => rfl
  | some u =>
    by_cases hact : active u.ledger = ∅ <;> simp [hact]

theorem record_log_length (g : Config) (m : Machine) (p : Frame) (t : Trial)
    (b : Bills) (rest : List Frame) :
    (record g m p t b rest).log.length = m.log.length + 1 := by
  unfold record
  cases outcome g p.src t with
  | none => rfl
  | some u =>
    by_cases hact : active u.ledger = ∅ <;> simp [hact]

theorem stepTracked : ∀ g m, Tracked m → Tracked (tick g m) := by
  intro g m htr
  rcases FrontierLab.DFS.Proof.tick_cases g m with
    h | ⟨p, ps, _, ht, h⟩ | ⟨p, ps, t, ts, b, _, ht, _, _, _, ⟨_, h⟩ | ⟨_, h⟩⟩
  · rw [h]; exact htr
  · rw [h]
    intro q hq
    exact htr q (by rw [ht]; exact List.mem_cons_of_mem p hq)
  · rw [h]
    intro q hq
    rw [List.mem_cons] at hq
    rcases hq with rfl | hq'
    · exact htr p (by rw [ht]; exact List.mem_cons_self ..)
    · exact htr q (by rw [ht]; exact List.mem_cons_of_mem p hq')
  · rw [h]
    have hrest : ∀ q ∈ ({ p with pending := ts } :: ps),
        q.src ∈ (outcome g p.src t).toList ++ m.core.saved := by
      intro q hq
      apply List.mem_append_right
      rw [List.mem_cons] at hq
      rcases hq with rfl | hq'
      · exact htr p (by rw [ht]; exact List.mem_cons_self ..)
      · exact htr q (by rw [ht]; exact List.mem_cons_of_mem p hq')
    unfold record
    cases ho : outcome g p.src t with
    | none =>
      intro q hq
      have hq' := hrest q hq
      simpa [ho] using hq'
    | some u =>
      by_cases hact : active u.ledger = ∅
      · simp only [hact, ↓reduceIte]
        intro q hq
        have hq' := hrest q hq
        simpa [ho] using hq'
      · simp only [hact, ↓reduceIte]
        intro q hq
        rw [List.mem_cons] at hq
        rcases hq with rfl | hq'
        · simp [freshFrame]
        · have hq'' := hrest q hq'
          simpa [ho] using hq''

theorem tracked : ∀ g m n, Tracked m → Tracked (iterate g m n) := by
  intro g m n htr
  induction n with
  | zero => exact htr
  | succ n ih => exact stepTracked g (iterate g m n) ih

theorem step_simulation (g : Config) (m : Machine) (htr : Tracked m) :
    ((tick g m).core = m.core ∧ (tick g m).log.length = m.log.length) ∨
    (Move g.env g.lim g.keys.state m.core (tick g m).core ∧
      (tick g m).log.length = m.log.length + 1) := by
  rcases FrontierLab.DFS.Proof.tick_cases g m with
    h | ⟨_, _, _, _, h⟩ | ⟨p, ps, t, ts, b, _, ht, _, _, hb, ⟨_, h⟩ | ⟨_, h⟩⟩
  · left; rw [h]; exact ⟨rfl, rfl⟩
  · left; rw [h]; exact ⟨rfl, rfl⟩
  · left; rw [h]; exact ⟨rfl, rfl⟩
  · right
    rw [h, record_core, record_log_length]
    have hpsrc : p.src ∈ m.core.saved := htr p (by rw [ht]; exact List.mem_cons_self ..)
    exact ⟨Move.attempt t.a.offer t.a.proofOfRun hpsrc hb, rfl⟩

theorem simulation : ∀ g m n, Tracked m →
    Walk g.env g.lim g.keys.state m.core (cost m (iterate g m n)) (iterate g m n).core := by
  intro g m n htr
  induction n with
  | zero =>
    have h0 : cost m (iterate g m 0) = 0 := by simp [cost, iterate]
    rw [h0]
    exact Walk.nil
  | succ n ih =>
    have hle : m.log.length ≤ (iterate g m n).log.length := iterate_log_le g m n
    rcases step_simulation g (iterate g m n) (tracked g m n htr) with ⟨hcore, hlen⟩ | ⟨hmove, hlen⟩
    · have hcost : cost m (iterate g m (n + 1)) = cost m (iterate g m n) := by
        simp only [cost, iterate, hlen]
      rw [hcost, iterate, hcore]
      exact ih
    · have hcost : cost m (iterate g m (n + 1)) = cost m (iterate g m n) + 1 := by
        simp only [cost, iterate, hlen]
        omega
      rw [hcost, iterate]
      exact Walk.more ih hmove

theorem reachable : ∀ g s m n, Admitted g s m → Admitted g s (iterate g m n) := by
  intro g s m n hadm
  have hw := simulation g m n hadm.1
  exact ⟨tracked g m n hadm.1,
    (Recovery.accounting hw hadm.2.1).1,
    Recovery.archive hw hadm.2.2⟩

theorem balance : ∀ g m n, Tracked m → valid g.lim m.core.bill →
    let u := iterate g m n
    u.core.bill.spent = m.core.bill.spent + cost m u ∧
    u.core.bill.trials = m.core.bill.trials + cost m u ∧
    ∀ i, m.core.bill.used i ≤ u.core.bill.used i := by
  intro g m n htr hval
  exact (Recovery.accounting (simulation g m n htr) hval).2

theorem hardBound : ∀ g s m, Admitted g s m →
    cost m (finish g m) ≤ min (g.lim.hard - m.core.bill.spent)
      (g.lim.extra - m.core.bill.trials) := by
  intro g s m hadm
  exact Recovery.bounded (simulation g m (potential g m) hadm.1) hadm.2.1

theorem origin : ∀ g s m n, Admitted g s m → ∀ t ∈ (iterate g m n).core.saved, t.initial = s.initial := by
  intro g s m n hadm t ht
  exact Recovery.origin ((reachable g s m n hadm).2.2 t ht)

theorem history : ∀ g s m n, Admitted g s m → synced g.env s →
    ∀ t ∈ (iterate g m n).core.saved, Spine.follows t s := by
  intro g s m n hadm hsync t ht
  have hp := (reachable g s m n hadm).2.2 t ht
  exact ⟨Recovery.origin hp, Recovery.history hp, Recovery.locks hp, Recovery.noReplay hp hsync⟩

theorem locked : ∀ g s m n, Admitted g s m → ∀ t ∈ (iterate g m n).core.saved,
    ∀ x k, s.ledger.names x = some k → t.ledger.names x = some k := by
  intro g s m n hadm t ht x k hx
  exact Recovery.locks ((reachable g s m n hadm).2.2 t ht) x k hx

theorem tick_winner_some (g : Config) (m : Machine) (t : Session)
    (hnone : m.winner = none) (hsome : (tick g m).winner = some t) :
    ∃ p ps tr ts b, live g m ∧ m.todo = p :: ps ∧ p.level < g.depth ∧ p.pending = tr :: ts ∧
      debit g.lim m.core.bill (g.keys.state p.src.current) = some b ∧
      allowed g m p.src tr = true ∧
      outcome g p.src tr = some t ∧ active t.ledger = ∅ ∧
      tick g m = record g m p tr b ({ p with pending := ts } :: ps) := by
  rcases FrontierLab.DFS.Proof.tick_cases g m with
    h | ⟨_, _, _, _, h⟩ | ⟨p, ps, tr, ts, b, hl, ht, hd, hp, hb, ⟨_, h⟩ | ⟨ha, h⟩⟩
  · rw [h, hnone] at hsome; cases hsome
  · rw [h] at hsome; dsimp only at hsome; rw [hnone] at hsome; cases hsome
  · rw [h] at hsome; dsimp only at hsome; rw [hnone] at hsome; cases hsome
  · rw [h] at hsome
    unfold record at hsome
    cases ho : outcome g p.src tr with
    | none => simp [ho] at hsome
    | some u =>
      simp only [ho] at hsome
      by_cases hact : active u.ledger = ∅
      · simp only [hact, ↓reduceIte] at hsome
        cases hsome
        exact ⟨p, ps, tr, ts, b, hl, ht, hd, hp, hb, ha, ho, hact, h⟩
      · simp only [hact, ↓reduceIte] at hsome
        cases hsome

theorem winner : ∀ g s m n t, Admitted g s m → m.winner = none →
    (iterate g m n).winner = some t →
    t ∈ (iterate g m n).core.saved ∧ CleanReceipt g.env s t := by
  intro g s m n t hadm hnone hwin
  induction n with
  | zero =>
    rw [iterate, hnone] at hwin
    cases hwin
  | succ n ih =>
    let u := iterate g m n
    cases hu : u.winner with
    | some t' =>
      have htick : iterate g m (n + 1) = u := by
        rw [iterate, tick, live_false_of_winner g u t' hu]
        rfl
      rw [htick] at hwin ⊢
      rw [hu] at hwin
      cases hwin
      exact ih hu
    | none =>
      rcases tick_winner_some g u t hu hwin with
        ⟨p, ps, tr, ts, b, _, ht, _, _, _, _, ho, hact, htick⟩
      have hadmu : Admitted g s u := reachable g s m n hadm
      have hpsrc : p.src ∈ u.core.saved := hadmu.1 p (by rw [ht]; exact List.mem_cons_self ..)
      have hp : Path g.env s p.src := hadmu.2.2 p.src hpsrc
      have hsaved : t ∈ (iterate g m (n + 1)).core.saved := by
        rw [iterate, htick, record_core, ho]
        exact List.mem_cons_self ..
      rcases Recovery.published hp ho hact with
        ⟨proof, _, htickt, horig, hsql, hexec, hsnap, hres, hout⟩
      refine ⟨hsaved, hact, Recovery.origin (Path.step hp ho), hout,
        proof, htickt, horig, hsql, hexec, hsnap, hres⟩

theorem stepByDepth (g : Config) (s : Session) (m : Machine) (hbd : ByDepth g s m) :
    ByDepth g s (tick g m) := by
  rcases FrontierLab.DFS.Proof.tick_cases g m with
    h | ⟨p, ps, _, ht, h⟩ | ⟨p, ps, tr, ts, b, _, ht, _, _, _, ⟨_, h⟩ | ⟨_, h⟩⟩
  · rw [h]; exact hbd
  · rw [h]
    intro q hq
    exact hbd q (by rw [ht]; exact List.mem_cons_of_mem p hq)
  · rw [h]
    intro q hq
    rw [List.mem_cons] at hq
    rcases hq with rfl | hq'
    · exact hbd p (by rw [ht]; exact List.mem_cons_self ..)
    · exact hbd q (by rw [ht]; exact List.mem_cons_of_mem p hq')
  · rw [h]
    have hrest : ∀ q ∈ ({ p with pending := ts } :: ps), DepthPath g.env s q.level q.src := by
      intro q hq
      rw [List.mem_cons] at hq
      rcases hq with rfl | hq'
      · exact hbd p (by rw [ht]; exact List.mem_cons_self ..)
      · exact hbd q (by rw [ht]; exact List.mem_cons_of_mem p hq')
    unfold record
    cases ho : outcome g p.src tr with
    | none => exact hrest
    | some u =>
      by_cases hact : active u.ledger = ∅
      · simp only [hact, ↓reduceIte]
        exact hrest
      · simp only [hact, ↓reduceIte]
        intro q hq
        rw [List.mem_cons] at hq
        rcases hq with rfl | hq'
        · exact DepthPath.next (hbd p (by rw [ht]; exact List.mem_cons_self ..)) ho
        · exact hrest q hq'

theorem frontier : ∀ g s m n, ByDepth g s m → ByDepth g s (iterate g m n) := by
  intro g s m n hbd
  induction n with
  | zero => exact hbd
  | succ n ih => exact stepByDepth g s (iterate g m n) ih

private theorem line_depthPath (E : Environment) (s : Session) (xs : List Session)
    (hline : Spine.Line E s xs) : ∀ u ss, xs = u :: ss → DepthPath E s ss.length u := by
  induction hline with
  | rootOnly =>
    intro u ss h
    cases h
    exact DepthPath.nil
  | @push t v ps a r _ hacc _ ih =>
    intro u ss h
    cases h
    exact DepthPath.next (ih v ps rfl) hacc

private theorem frames_byDepth (g : Config) (s : Session) (xs : List Session)
    (h : xs = [] ∨ Spine.Line g.env s xs) :
    ∀ p ∈ frames g xs, DepthPath g.env s p.level p.src := by
  induction xs with
  | nil =>
    intro p hp
    cases hp
  | cons u ss ih =>
    have hline : Spine.Line g.env s (u :: ss) := by
      rcases h with hnil | hline
      · cases hnil
      · exact hline
    intro p hp
    rw [frames, List.mem_cons] at hp
    rcases hp with rfl | hp'
    · exact line_depthPath g.env s (u :: ss) hline u ss rfl
    · have hss : ss = [] ∨ Spine.Line g.env s ss := by
        rcases FrontierLab.Spine.Proof.line_cons hline with
          ⟨hnil, _⟩ | ⟨v, qs, _, _, hps, hline', _, _⟩
        · exact Or.inl hnil
        · exact Or.inr (by rw [hps]; exact hline')
      exact ih hss p hp'

theorem seedDepth : ∀ g s c, Spine.Line g.env s (Spine.stack c) → ByDepth g s (start g c) := by
  intro g s c hline
  have hpar : c.parents = [] ∨ Spine.Line g.env s c.parents := by
    rcases FrontierLab.Spine.Proof.line_cons hline with
      ⟨hnil, _⟩ | ⟨v, qs, _, _, hps, hline', _, _⟩
    · exact Or.inl hnil
    · exact Or.inr (by rw [hps]; exact hline')
  exact frames_byDepth g s c.parents hpar

theorem depthBound : ∀ E s t n, DepthPath E s n t →
    n + (active t.ledger).card ≤ (active s.ledger).card := by
  intro E s t n hp
  induction hp with
  | nil => omega
  | @next m u v o r _ hacc ih =>
    have hdec := Suite.Lab.Integration.decrease E u o r v hacc
    omega

theorem winnerDepth : ∀ g s m n t, ByDepth g s m → m.winner = none →
    (iterate g m n).winner = some t →
    ∃ d, 0 < d ∧ d ≤ g.depth ∧ DepthPath g.env s d t := by
  intro g s m n t hbd hnone hwin
  induction n with
  | zero =>
    rw [iterate, hnone] at hwin
    cases hwin
  | succ n ih =>
    let u := iterate g m n
    cases hu : u.winner with
    | some t' =>
      have htick : iterate g m (n + 1) = u := by
        rw [iterate, tick, live_false_of_winner g u t' hu]
        rfl
      rw [htick, hu] at hwin
      cases hwin
      exact ih hu
    | none =>
      rcases tick_winner_some g u t hu hwin with
        ⟨p, ps, tr, _, _, _, ht, hd, _, _, _, ho, _, _⟩
      have hbdu : ByDepth g s u := frontier g s m n hbd
      have hdp : DepthPath g.env s p.level p.src :=
        hbdu p (by rw [ht]; exact List.mem_cons_self ..)
      exact ⟨p.level + 1, by omega, by omega, DepthPath.next hdp ho⟩

theorem terminalCut : ∀ g m n t, (iterate g m n).winner = some t →
    ∀ k, iterate g m (n+k) = iterate g m n := by
  intro g m n t hwin k
  rw [FrontierLab.DFS.Proof.add]
  exact frozen g (iterate g m n) (live_false_of_winner g (iterate g m n) t hwin) k

theorem step_aborted (g : Config) (m : Machine) (hab : (tick g m).aborted = true) :
    (tick g m).winner = none ∨ m.aborted = true := by
  rcases FrontierLab.DFS.Proof.tick_cases g m with
    h | ⟨_, _, _, _, h⟩ | ⟨p, ps, tr, ts, b, _, _, _, _, _, ⟨_, h⟩ | ⟨_, h⟩⟩
  · right; rw [h] at hab; exact hab
  · right; rw [h] at hab; exact hab
  · right; rw [h] at hab; exact hab
  · rw [h] at hab ⊢
    unfold record at hab ⊢
    cases ho : outcome g p.src tr with
    | none => left; rfl
    | some u =>
      simp only [ho] at hab
      by_cases hact : active u.ledger = ∅ <;> simp [hact] at hab

theorem unavailableCut : ∀ g m n, (iterate g m n).aborted = true →
    (iterate g m n).winner = none ∨ m.aborted = true := by
  intro g m n hab
  induction n with
  | zero => exact Or.inr hab
  | succ n ih =>
    let u := iterate g m n
    rcases step_aborted g u hab with hwin | huab
    · exact Or.inl hwin
    · have htick : iterate g m (n + 1) = u := by
        rw [iterate, tick, live_false_of_aborted g u huab]
        rfl
      rw [htick]
      exact ih huab

theorem step_winner_cost (g : Config) (m : Machine)
    (hnone : m.winner = none) (hsome : (tick g m).winner ≠ none) :
    (tick g m).log.length = m.log.length + 1 := by
  cases hw : (tick g m).winner with
  | none => exact absurd hw hsome
  | some t =>
    rcases tick_winner_some g m t hnone hw with
      ⟨p, ps, tr, ts, b, _, _, _, _, _, _, _, _, htick⟩
    rw [htick, record_log_length]

theorem noGhost : ∀ g m n, m.winner = none → (iterate g m n).winner ≠ none →
    cost m (iterate g m n) > 0 := by
  intro g m n hnone hwin
  induction n with
  | zero => exact absurd hnone hwin
  | succ n ih =>
    cases hu : (iterate g m n).winner with
    | none =>
      have hlen := step_winner_cost g (iterate g m n) hu hwin
      have hle := iterate_log_le g m n
      simp only [cost, iterate, hlen]
      omega
    | some t =>
      have htick : iterate g m (n + 1) = iterate g m n := by
        rw [iterate, tick, live_false_of_winner g (iterate g m n) t hu]
        rfl
      rw [htick]
      exact ih (by rw [hu]; simp)

theorem targets : Goals :=
  ⟨FrontierLab.Model.Proof.init,
   FrontierLab.Model.Proof.stepTracked,
   FrontierLab.Model.Proof.tracked,
   FrontierLab.Model.Proof.simulation,
   FrontierLab.Model.Proof.reachable,
   FrontierLab.Model.Proof.balance,
   FrontierLab.Model.Proof.hardBound,
   FrontierLab.Model.Proof.origin,
   FrontierLab.Model.Proof.history,
   FrontierLab.Model.Proof.locked,
   FrontierLab.Model.Proof.winner,
   FrontierLab.Model.Proof.frontier,
   FrontierLab.Model.Proof.seedDepth,
   FrontierLab.Model.Proof.depthBound,
   FrontierLab.Model.Proof.winnerDepth,
   FrontierLab.Model.Proof.terminalCut,
   FrontierLab.Model.Proof.unavailableCut,
   FrontierLab.Model.Proof.noGhost⟩

end FrontierLab.Model.Proof
