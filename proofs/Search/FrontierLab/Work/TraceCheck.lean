import FrontierLab.TraceCheck
import FrontierLab.Work.Audit
import FrontierLab.Work.Replay
set_option autoImplicit false
namespace FrontierLab.TraceCheck.Proof
open Suite PostSQLFix.Transport Recovery DFS Replay

private def bump (b : Bills) (k : Nat) : Bills :=
  { b with used := fun j => if j = k then b.used j + 1 else b.used j }

private theorem ordered_congr {b₁ b₂ : Bills} (h : ∀ j, b₁.used j = b₂.used j)
    {xs : List Claim} : ordered b₁ xs ↔ ordered b₂ xs := by
  unfold ordered
  simp only [h]

private theorem ordered_cons (b : Bills) (e : Claim) (xs : List Claim) :
    ordered b (e :: xs) ↔ e.2 = b.used e.1 + 1 ∧ ordered (bump b e.1) xs := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have h0 := h [] e xs rfl
      simpa [sources] using h0
    · intro pre e' post heq
      have h1 := h (e :: pre) e' post (by simp [heq])
      simp only [sources, List.map_cons, List.count_cons, bump] at h1 ⊢
      by_cases h' : e'.1 = e.1
      · simp only [h', beq_self_eq_true, ↓reduceIte] at h1 ⊢
        omega
      · have hne : (e.1 == e'.1) = false := beq_eq_false_iff_ne.mpr (Ne.symm h')
        simp only [h', hne, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
        omega
  · rintro ⟨he, hxs⟩ pre e' post heq
    cases pre with
    | nil =>
      cases heq
      simpa [sources] using he
    | cons a pre' =>
      cases heq
      have h1 := hxs pre' e' post rfl
      simp only [sources, List.map_cons, List.count_cons, bump] at h1 ⊢
      by_cases h' : e'.1 = e.1
      · simp only [h', beq_self_eq_true, ↓reduceIte] at h1 ⊢
        omega
      · have hne : (e.1 == e'.1) = false := beq_eq_false_iff_ne.mpr (Ne.symm h')
        simp only [h', hne, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
        omega

private theorem record_log (g : Config) (m : Machine) (p : Frame) (t : Trial)
    (b : Bills) (rest : List Frame) :
    (record g m p t b rest).log =
      Entry.mk p.src p.level t (b.used (g.keys.state p.src.current)) (outcome g p.src t) :: m.log := by
  unfold record
  cases outcome g p.src t with
  | none => rfl
  | some u =>
    by_cases hact : active u.ledger = ∅ <;> simp [hact]

theorem oneExact : ∀ l b e c, one l b e = some c ↔ debit l b e.1 = some c ∧ e.2 = b.used e.1+1 := by
  intro l b e c
  unfold one
  simp only [guard, pure, bind, Option.bind_eq_some_iff, beq_iff_eq]
  constructor
  · rintro ⟨c', hd, _, hg, hret⟩
    split at hg
    · rename_i hcond
      simp only [Option.some.injEq] at hret
      subst hret
      have hch := (Recovery.charge hd).2.2 e.1
      simp only [↓reduceIte] at hch
      exact ⟨hd, by omega⟩
    · simp at hg
  · rintro ⟨hd, he2⟩
    have hch := (Recovery.charge hd).2.2 e.1
    simp only [↓reduceIte] at hch
    refine ⟨c, hd, (), ?_, rfl⟩
    rw [if_pos (by omega)]

theorem split : ∀ l b xs ys, inspect l b (xs ++ ys) = (inspect l b xs).bind (fun c => inspect l c ys) := by
  intro l b xs ys
  unfold inspect
  exact List.foldlM_append

theorem strip : ∀ b ks, sources (tag b ks) = ks := by
  intro b ks
  induction ks generalizing b with
  | nil => rfl
  | cons k ks ih =>
    simp only [tag, sources, List.map_cons]
    exact congrArg (k :: ·) (ih _)

theorem canonical : ∀ b xs, ordered b xs ↔ xs = tag b (sources xs) := by
  intro b xs
  induction xs generalizing b with
  | nil =>
    constructor
    · intro _; rfl
    · intro _ pre e post h
      cases pre <;> cases h
  | cons e xs ih =>
    rw [ordered_cons, ih (bump b e.1)]
    cases e with
    | mk k n =>
      simp only [sources, List.map_cons, tag, bump, List.cons.injEq, Prod.mk.injEq, true_and]

theorem numberingUnique : ∀ b xs ys, ordered b xs → ordered b ys → sources xs = sources ys → xs = ys := by
  intro b xs ys hx hy hs
  rw [(canonical b xs).mp hx, (canonical b ys).mp hy, hs]

theorem projection : ∀ l b xs c, inspect l b xs = some c ↔
    Meter.pay l b (sources xs) = some c ∧ ordered b xs := by
  intro l b xs
  induction xs generalizing b with
  | nil =>
    intro c
    simp only [inspect, Meter.pay, sources, List.map_nil, List.foldlM_nil]
    constructor
    · intro h
      exact ⟨h, fun pre e post heq => by cases pre <;> cases heq⟩
    · exact And.left
  | cons e xs ih =>
    intro c
    simp only [inspect, Meter.pay, sources, List.map_cons, List.foldlM_cons, bind,
      Option.bind_eq_some_iff]
    constructor
    · rintro ⟨b', h1, hrest⟩
      obtain ⟨hd, he2⟩ := (oneExact l b e b').mp h1
      obtain ⟨hpay, hord⟩ := (ih b' c).mp hrest
      have hused : ∀ j, b'.used j = (bump b e.1).used j := by
        intro j
        have hch := (Recovery.charge hd).2.2 j
        simp only [bump]
        by_cases hj : j = e.1 <;> simp [hj] at hch ⊢ <;> omega
      exact ⟨⟨b', hd, hpay⟩, (ordered_cons b e xs).mpr ⟨he2, (ordered_congr hused).mp hord⟩⟩
    · rintro ⟨⟨b', hd, hpay⟩, hord⟩
      obtain ⟨he2, hord'⟩ := (ordered_cons b e xs).mp hord
      have hused : ∀ j, b'.used j = (bump b e.1).used j := by
        intro j
        have hch := (Recovery.charge hd).2.2 j
        simp only [bump]
        by_cases hj : j = e.1 <;> simp [hj] at hch ⊢ <;> omega
      exact ⟨b', (oneExact l b e b').mpr ⟨hd, he2⟩,
        (ih b' c).mpr ⟨hpay, (ordered_congr hused).mpr hord'⟩⟩

theorem complete : ∀ l b ks, inspect l b (tag b ks) = Meter.pay l b ks := by
  intro l b ks
  have hord : ordered b (tag b ks) :=
    (canonical b (tag b ks)).mpr (by rw [strip])
  cases hi : inspect l b (tag b ks) with
  | none =>
    cases hp : Meter.pay l b ks with
    | none => rfl
    | some c =>
      have hi' : inspect l b (tag b ks) = some c :=
        (projection l b (tag b ks) c).mpr ⟨by rw [strip]; exact hp, hord⟩
      rw [hi] at hi'
      cases hi'
  | some c =>
    have hp : Meter.pay l b ks = some c := by
      have h := ((projection l b (tag b ks) c).mp hi).1
      rw [strip] at h
      exact h
    rw [hp]

theorem failureSite : ∀ l b xs, inspect l b xs = none →
    ∃ pre e post c, xs = pre ++ e::post ∧ inspect l b pre = some c ∧
      (debit l c e.1 = none ∨ e.2 ≠ c.used e.1+1) := by
  intro l b xs
  induction xs generalizing b with
  | nil =>
    intro h
    simp [inspect] at h
  | cons e xs ih =>
    intro h
    simp only [inspect, List.foldlM_cons, bind] at h
    cases h1 : one l b e with
    | none =>
      refine ⟨[], e, xs, b, rfl, rfl, ?_⟩
      cases hd : debit l b e.1 with
      | none => exact Or.inl rfl
      | some c' =>
        right
        intro he2
        have hsome := (oneExact l b e c').mpr ⟨hd, he2⟩
        rw [h1] at hsome
        cases hsome
    | some b' =>
      rw [h1, Option.bind_some] at h
      obtain ⟨pre, e', post, c, hxs, hpre, hfail⟩ := ih b' h
      refine ⟨e :: pre, e', post, c, by rw [hxs]; rfl, ?_, hfail⟩
      simp only [inspect, List.foldlM_cons, bind, h1, Option.bind_some]
      exact hpre

theorem tampering : ∀ l b xs ys c, inspect l b xs = some c → sources xs = sources ys →
    xs ≠ ys → inspect l b ys = none := by
  intro l b xs ys c hx hs hne
  cases hy : inspect l b ys with
  | none => rfl
  | some d =>
    exfalso
    have hox := ((projection l b xs c).mp hx).2
    have hoy := ((projection l b ys d).mp hy).2
    exact hne (numberingUnique b xs ys hox hoy hs)

theorem reset : ∀ l b xs ys c (e : Claim), inspect l b xs = some c →
    e.1 ∈ sources xs → e.2 = 1 → inspect l b (xs ++ e::ys) = none := by
  intro l b xs ys _ e _ hmem he2
  cases hall : inspect l b (xs ++ e :: ys) with
  | none => rfl
  | some d =>
    exfalso
    have hord := ((projection l b (xs ++ e :: ys) d).mp hall).2
    have heq := hord xs e ys rfl
    have hpos : 0 < (sources xs).count e.1 := List.count_pos_iff.mpr hmem
    omega

theorem certified : ∀ g cp n,
    let m := iterate g (start g cp) n
    inspect g.lim (Meter.bills cp.charges []) (claims g m) = some m.core.bill := by
  intro g cp n
  induction n with
  | zero =>
    rfl
  | succ n ih =>
    let u := iterate g (start g cp) n
    change inspect g.lim (Meter.bills cp.charges []) (claims g (tick g u)) = some (tick g u).core.bill
    rcases FrontierLab.DFS.Proof.tick_cases g u with
      htick | ⟨_, _, _, _, htick⟩ | ⟨p, ps, t, ts, b, _, _, _, _, hb, ⟨_, htick⟩ | ⟨_, htick⟩⟩
    · rw [htick]; exact ih
    · rw [htick]; exact ih
    · rw [htick]; exact ih
    · rw [htick]
      let rest := { p with pending := ts } :: ps
      let ev := Entry.mk p.src p.level t (b.used (g.keys.state p.src.current)) (outcome g p.src t)
      have hlog : (record g u p t b rest).log = ev :: u.log := record_log g u p t b rest
      have hcore : (record g u p t b rest).core = ⟨(outcome g p.src t).toList ++ u.core.saved, b⟩ :=
        FrontierLab.Model.Proof.record_core g u p t b rest
      have hcl : claims g (record g u p t b rest) = claims g u ++ [(Audit.source g ev, ev.number)] := by
        simp only [claims, hlog, List.reverse_cons, List.map_append, List.map_cons, List.map_nil]
      rw [hcl, hcore, split, ih, Option.bind_some]
      simp only [inspect, List.foldlM_cons, List.foldlM_nil, bind, pure, Option.bind_fun_some]
      apply (oneExact g.lim u.core.bill (Audit.source g ev, ev.number) b).mpr
      have hch := (Recovery.charge hb).2.2 (g.keys.state p.src.current)
      simp only [↓reduceIte] at hch
      exact ⟨hb, hch⟩

private theorem restore_replay {E : Environment} {k : Keys} {p : Meter.Policy}
    {s : Session} {h : Publish.Header} {xs : List Event} {cp : Checkpoint}
    (hr : Publish.restore E k p s h xs = some cp) :
    replay E k p.perState (seed s) xs = some cp := by
  unfold Publish.restore at hr
  simp only [guard, pure, bind, Option.bind_eq_some_iff] at hr
  rcases hr with ⟨_, _, _, _, c, hrep, _, hg, hret⟩
  split at hg
  · simp only [Option.some.injEq] at hret
    subst hret
    exact hrep
  · simp at hg

theorem full : ∀ j m, Publish.execute j = some m →
    inspect (Publish.cfg j).lim (Meter.bills (Replay.counts j.keys j.events) [])
      (claims (Publish.cfg j) m) = some m.core.bill := by
  intro j m hexec
  unfold Publish.execute at hexec
  rw [Option.map_eq_some_iff] at hexec
  rcases hexec with ⟨cp, hread, rfl⟩
  have hrep : replay j.env j.keys j.policy.perState (seed j.root) j.events = some cp :=
    restore_replay hread
  have hch : cp.charges = Replay.counts j.keys j.events := by
    have hev := (FrontierLab.Replay.Proof.evidence j.env j.keys j.policy.perState
      (seed j.root) j.events cp hrep).1
    simpa [seed] using hev
  rw [← hch]
  exact certified (Publish.cfg j) cp (potential (Publish.cfg j) (start (Publish.cfg j) cp))

theorem not_unavoidable : ¬ (∀ l xs ys, Meter.Fits l xs [] →
    (∃ cs, sources cs = ys ∧ (inspect l (Meter.bills xs []) cs).isSome) ↔ Meter.Fits l xs ys) := by
  intro h
  have h0 := (h ⟨0, 0, 0⟩ [0] []).mp (fun hfit => by
    have h1 := hfit.1
    simp at h1)
  have h1 := h0.1
  simp at h1

theorem unavoidable_intended : ∀ l xs ys, Meter.Fits l xs [] →
    ((∃ cs, sources cs = ys ∧ (inspect l (Meter.bills xs []) cs).isSome) ↔ Meter.Fits l xs ys) := by
  intro l xs ys hfit
  constructor
  · rintro ⟨cs, rfl, his⟩
    cases hc : inspect l (Meter.bills xs []) cs with
    | none =>
      rw [hc] at his
      cases his
    | some c =>
      have hpay : Meter.run l xs (sources cs) = some c :=
        ((projection l (Meter.bills xs []) cs c).mp hc).1
      have his' : (Meter.run l xs (sources cs)).isSome = true := by
        rw [hpay]
        rfl
      exact (FrontierLab.Meter.Proof.feasible_intended l xs (sources cs) hfit).mp his'
  · intro hf
    refine ⟨tag (Meter.bills xs []) ys, strip (Meter.bills xs []) ys, ?_⟩
    rw [complete]
    exact (FrontierLab.Meter.Proof.feasible_intended l xs ys hfit).mpr hf

theorem sameTotalsWrongOrder : ∃ l b xs ys, List.Perm xs ys ∧ (inspect l b xs).isSome ∧
    inspect l b ys = none := by
  refine ⟨⟨5, 5, 5⟩, Meter.bills [] [], [(0, 1), (0, 2)], [(0, 2), (0, 1)],
    List.Perm.swap (0, 2) (0, 1) [], ?_, ?_⟩
  · decide
  · decide

theorem targets : Goals where
  oneExact := oneExact
  split := split
  strip := strip
  canonical := canonical
  numberingUnique := numberingUnique
  projection := projection
  complete := complete
  failureSite := failureSite
  tampering := tampering
  reset := reset
  certified := certified
  full := full
  unavoidable := unavoidable_intended
  sameTotalsWrongOrder := sameTotalsWrongOrder

end FrontierLab.TraceCheck.Proof
