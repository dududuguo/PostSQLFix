import FrontierLab.Scheduler
set_option autoImplicit false
namespace FrontierLab.DFS.Proof
open Suite PostSQLFix.Transport Recovery Replay

private theorem mass_cons (p : Frame) (ps : List Frame) :
    mass (p :: ps) = p.pending.length + 1 + mass ps := by
  simp [mass]

private theorem mass_frames_le (g : Config) (xs : List Session) :
    mass (frames g xs) ≤ xs.length * (g.width + 1) := by
  induction xs with
  | nil => simp [frames, mass]
  | cons s ss ih =>
    simp only [frames, mass_cons, freshFrame, List.length_cons]
    have htake : ((g.options s).take g.width).length ≤ g.width := List.length_take_le _ _
    rw [Nat.add_mul, Nat.one_mul]
    omega

theorem tick_cases (g : Config) (m : Machine) :
    tick g m = m ∨
    (∃ p ps, live g m ∧ m.todo = p::ps ∧ tick g m = {m with todo := ps}) ∨
    (∃ p ps t ts b, live g m ∧ m.todo = p::ps ∧ p.level < g.depth ∧ p.pending = t::ts ∧
      debit g.lim m.core.bill (g.keys.state p.src.current) = some b ∧
      ((allowed g m p.src t = false ∧ tick g m = {m with todo := {p with pending := ts} :: ps}) ∨
       (allowed g m p.src t = true ∧ tick g m = record g m p t b ({p with pending := ts} :: ps)))) := by
  cases hl : live g m with
  | false =>
    left
    simp [tick, hl]
  | true =>
    cases ht : m.todo with
    | nil =>
      left
      simp [tick, hl, ht]
    | cons p ps =>
      by_cases hd : p.level ≥ g.depth
      · right; left
        exact ⟨p, ps, rfl, rfl, by simp [tick, hl, ht, hd]⟩
      · cases hp : p.pending with
        | nil =>
          right; left
          exact ⟨p, ps, rfl, rfl, by simp [tick, hl, ht, hd, hp]⟩
        | cons t ts =>
          cases hb : debit g.lim m.core.bill (g.keys.state p.src.current) with
          | none =>
            right; left
            exact ⟨p, ps, rfl, rfl, by simp [tick, hl, ht, hd, hp, hb]⟩
          | some b =>
            right; right
            refine ⟨p, ps, t, ts, b, rfl, rfl, by omega, hp, hb, ?_⟩
            cases ha : allowed g m p.src t with
            | false =>
              left
              exact ⟨rfl, by simp [tick, hl, ht, hd, hp, hb, ha]⟩
            | true =>
              right
              exact ⟨rfl, by simp [tick, hl, ht, hd, hp, hb, ha]⟩

theorem zero : ∀ g m, potential g m = 0 → live g m = false := by
  intro g m h
  cases ht : m.todo with
  | nil => simp [live, ht]
  | cons p ps =>
    rw [potential, ht, mass_cons] at h
    omega

theorem strict : ∀ g m, live g m → potential g (tick g m) < potential g m := by
  intro g m hl
  have hlive := hl
  simp only [live, globalRoom, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hlive
  cases ht : m.todo with
  | nil => simp [ht] at hlive
  | cons p ps =>
    by_cases hd : p.level ≥ g.depth
    · have htick : tick g m = { m with todo := ps } := by simp [tick, hl, ht, hd]
      simp only [htick, potential, ht, mass_cons]
      omega
    · cases hp : p.pending with
      | nil =>
        have htick : tick g m = { m with todo := ps } := by simp [tick, hl, ht, hd, hp]
        simp only [htick, potential, ht, mass_cons]
        omega
      | cons t ts =>
        cases hb : debit g.lim m.core.bill (g.keys.state p.src.current) with
        | none =>
          have htick : tick g m = { m with todo := ps } := by simp [tick, hl, ht, hd, hp, hb]
          simp only [htick, potential, ht, mass_cons]
          omega
        | some b =>
          cases ha : allowed g m p.src t with
          | false =>
            have htick : tick g m = { m with todo := { p with pending := ts } :: ps } := by
              simp [tick, hl, ht, hd, hp, hb, ha]
            rw [htick, potential, potential, ht, mass_cons, mass_cons, hp]
            simp only [List.length_cons]
            omega
          | true =>
            have htick : tick g m = record g m p t b ({ p with pending := ts } :: ps) := by
              simp [tick, hl, ht, hd, hp, hb, ha]
            have hbt : b.trials = m.core.bill.trials + 1 := (Recovery.charge hb).2.1
            have htr : m.core.bill.trials < g.lim.extra := hlive.2.2
            have hmul : (g.lim.extra - m.core.bill.trials) * (g.width + 1) =
                (g.lim.extra - b.trials) * (g.width + 1) + (g.width + 1) := by
              have hsub : g.lim.extra - m.core.bill.trials =
                  (g.lim.extra - b.trials) + 1 := by omega
              rw [hsub, Nat.add_mul, Nat.one_mul]
            rw [htick, record]
            cases ho : outcome g p.src t with
            | none =>
              simp only [potential, ht, mass_cons, hp, List.length_cons]
              rw [hmul]
              omega
            | some u =>
              by_cases hact : active u.ledger = ∅
              · simp only [hact, ↓reduceIte, potential, ht, mass_cons, hp, List.length_cons]
                rw [hmul]
                omega
              · simp only [hact, ↓reduceIte, potential, ht, mass_cons, freshFrame, hp,
                  List.length_cons]
                have htake : ((g.options u).take g.width).length ≤ g.width :=
                  List.length_take_le _ _
                rw [hmul]
                omega

theorem absorbing : ∀ g m, live g m = false → ∀ n, iterate g m n = m := by
  intro g m hl n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate, ih]
    simp [tick, hl]

theorem add : ∀ g m n k, iterate g m (n+k) = iterate g (iterate g m n) k := by
  intro g m n k
  induction k with
  | zero => rfl
  | succ k ih =>
    exact congrArg (tick g) ih

theorem iterate_succ' (g : Config) (m : Machine) (n : Nat) :
    iterate g m (n+1) = iterate g (tick g m) n := by
  rw [Nat.add_comm, add]
  rfl

theorem nonincrease : ∀ g m n, potential g (iterate g m n) ≤ potential g m := by
  intro g m n
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    cases hl : live g (iterate g m n) with
    | false =>
      have htick : tick g (iterate g m n) = iterate g m n := by simp [tick, hl]
      rw [iterate, htick]
      exact ih
    | true =>
      rw [iterate]
      exact Nat.le_trans (Nat.le_of_lt (strict g (iterate g m n) hl)) ih

theorem enough : ∀ g m n, potential g m ≤ n → live g (iterate g m n) = false := by
  intro g m n
  induction n generalizing m with
  | zero =>
    intro h
    exact zero g m (Nat.eq_zero_of_le_zero h)
  | succ n ih =>
    intro h
    rw [iterate_succ']
    cases hl : live g m with
    | false =>
      have htick : tick g m = m := by simp [tick, hl]
      rw [htick, absorbing g m hl n]
      exact hl
    | true =>
      have hlt := strict g m hl
      exact ih (tick g m) (by omega)

theorem done : ∀ g m, live g (finish g m) = false := by
  intro g m
  exact enough g m (potential g m) (Nat.le_refl _)

theorem uniqueNormal : ∀ g m n, live g (iterate g m n) = false → iterate g m n = finish g m := by
  intro g m n hn
  unfold finish
  rcases Nat.le_total n (potential g m) with h | h
  · have hadd := add g m n (potential g m - n)
    rw [Nat.add_sub_of_le h] at hadd
    rw [hadd, absorbing g (iterate g m n) hn (potential g m - n)]
  · have hadd := add g m (potential g m) (n - potential g m)
    rw [Nat.add_sub_of_le h] at hadd
    rw [hadd, absorbing g (iterate g m (potential g m)) (done g m) (n - potential g m)]

theorem idempotent : ∀ g m, finish g (finish g m) = finish g m := by
  intro g m
  exact absorbing g (finish g m) (done g m) (potential g (finish g m))

theorem invariant : ∀ g m n, finish g (iterate g m n) = finish g m := by
  intro g m n
  unfold finish
  rw [← add g m n (potential g (iterate g m n))]
  exact uniqueNormal g m (n + potential g (iterate g m n))
    (by rw [add]; exact done g (iterate g m n))

theorem tickCost : ∀ g m, (tick g m).log.length = m.log.length ∨
    (tick g m).log.length = m.log.length + 1 := by
  intro g m
  rcases tick_cases g m with h | ⟨_, _, _, _, h⟩ | ⟨p, ps, t, ts, b, _, _, _, _, _, ⟨_, h⟩ | ⟨_, h⟩⟩
  · left; rw [h]
  · left; rw [h]
  · left; rw [h]
  · right
    rw [h]
    unfold record
    cases outcome g p.src t with
    | none => rfl
    | some u =>
      by_cases hact : active u.ledger = ∅ <;> simp [hact]

theorem maxCost : ∀ g m n, cost m (iterate g m n) ≤ n := by
  intro g m n
  have hlen : (iterate g m n).log.length ≤ m.log.length + n := by
    induction n with
    | zero => simp [iterate]
    | succ n ih =>
      rcases tickCost g (iterate g m n) with h | h <;> rw [iterate] <;> omega
  unfold cost
  omega

theorem pruning : ∀ g m p ps t ts, live g m → m.todo = p::ps → p.level < g.depth →
    p.pending = t::ts → allowed g m p.src t = false →
    (tick g m).core = m.core ∧ (tick g m).log = m.log ∧
    (tick g m).seen = m.seen := by
  intro g m p ps t ts hl ht hd hp ha
  have hnd : ¬ (p.level ≥ g.depth) := by omega
  unfold tick
  simp only [hl, ↓reduceIte, ht, hnd, hp]
  cases debit g.lim m.core.bill (g.keys.state p.src.current) with
  | none => exact ⟨rfl, rfl, rfl⟩
  | some _ => simp [ha]

theorem close : ∀ g m p ps, live g m → m.todo = p::ps →
    (p.level ≥ g.depth ∨ p.pending = [] ∨
     g.lim.perState ≤ m.core.bill.used (g.keys.state p.src.current)) →
    tick g m = {m with todo := ps} := by
  intro g m p ps hl ht h
  unfold tick
  simp only [hl, ↓reduceIte, ht]
  rcases h with hd | hp | hu
  · simp [hd]
  · by_cases hd : p.level ≥ g.depth <;> simp [hd, hp]
  · by_cases hd : p.level ≥ g.depth
    · simp [hd]
    · cases p.pending with
      | nil => simp [hd]
      | cons _ _ =>
        have hdeb : debit g.lim m.core.bill (g.keys.state p.src.current) = none := by
          unfold debit
          split
          · omega
          · rfl
        simp [hd, hdeb]

theorem lifo : ∀ g m p ps t ts b u, live g m → m.todo = p::ps → p.pending = t::ts →
    p.level < g.depth → debit g.lim m.core.bill (g.keys.state p.src.current) = some b →
    allowed g m p.src t → outcome g p.src t = some u → active u.ledger ≠ ∅ →
    (tick g m).todo = freshFrame g u (p.level+1) :: {p with pending := ts} :: ps := by
  intro g m p ps t ts b u hl ht hp hd hb ha ho hact
  have hnd : ¬ (p.level ≥ g.depth) := by omega
  simp [tick, hl, ht, hnd, hp, hb, ha, record, ho, hact]

theorem boundStart : ∀ g c, potential g (start g c) ≤
    (c.parents.length + g.lim.extra) * (g.width + 1) := by
  intro g c
  simp only [potential, start, Meter.bills, List.length_nil, Nat.sub_zero]
  have h := mass_frames_le g c.parents
  rw [Nat.add_mul]
  omega

theorem targets : Goals :=
  ⟨FrontierLab.DFS.Proof.zero, FrontierLab.DFS.Proof.strict, FrontierLab.DFS.Proof.absorbing,
   FrontierLab.DFS.Proof.add, FrontierLab.DFS.Proof.nonincrease, FrontierLab.DFS.Proof.enough,
   FrontierLab.DFS.Proof.done, FrontierLab.DFS.Proof.uniqueNormal,
   FrontierLab.DFS.Proof.idempotent, FrontierLab.DFS.Proof.invariant,
   FrontierLab.DFS.Proof.tickCost, FrontierLab.DFS.Proof.maxCost,
   FrontierLab.DFS.Proof.pruning, FrontierLab.DFS.Proof.close,
   FrontierLab.DFS.Proof.lifo, FrontierLab.DFS.Proof.boundStart⟩

end FrontierLab.DFS.Proof
