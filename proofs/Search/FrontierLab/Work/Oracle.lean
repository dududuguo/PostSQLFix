import FrontierLab.Oracle
import FrontierLab.Work.Audit
set_option autoImplicit false
namespace FrontierLab.Oracle.Proof
open Suite PostSQLFix.Transport Recovery DFS Replay

theorem exact : ∀ g s n u, u ∈ leaves g s n ↔ ∃ d, d ≤ n ∧ Can g s d u := by
  intro g s n
  induction n generalizing s with
  | zero =>
    intro u
    constructor
    · intro hu
      cases hu
    · rintro ⟨d, hd, hcan⟩
      cases hcan <;> omega
  | succ n ih =>
    intro u
    constructor
    · intro hu
      rw [leaves, List.mem_flatMap] at hu
      rcases hu with ⟨t, ht, hu⟩
      cases ho : outcome g s t with
      | none =>
        simp [ho] at hu
      | some w =>
        simp only [ho] at hu
        by_cases hact : active w.ledger = ∅
        · simp only [hact, ↓reduceIte, List.mem_singleton] at hu
          subst hu
          exact ⟨1, by omega, Can.terminal ht ho hact⟩
        · simp only [hact, ↓reduceIte] at hu
          rcases (ih w u).mp hu with ⟨d, hd, hcan⟩
          exact ⟨d + 1, by omega, Can.via ht ho hact hcan⟩
    · rintro ⟨d, hd, hcan⟩
      rw [leaves, List.mem_flatMap]
      cases hcan with
      | @terminal _ t _ ht ho hact =>
        refine ⟨t, ht, ?_⟩
        simp [ho, hact]
      | @via _ t w k _ ht ho hact hcan' =>
        refine ⟨t, ht, ?_⟩
        simp only [ho, hact, ↓reduceIte]
        exact (ih w u).mpr ⟨k, by omega, hcan'⟩

theorem positive : ∀ g s n u, Can g s n u → 0 < n ∧ n ≤ (active s.ledger).card := by
  intro g s n u hcan
  induction hcan with
  | @terminal s t u _ ho _ =>
    have hdec := Suite.Lab.Integration.decrease g.env s t.a.offer t.a.proofOfRun u ho
    omega
  | @via s t u k _ _ ho _ _ ih =>
    have hdec := Suite.Lab.Integration.decrease g.env s t.a.offer t.a.proofOfRun u ho
    omega

private theorem depthPath_trans {E : Environment} {s u v : Session} {m n : Nat}
    (h1 : Model.DepthPath E s m u) (h2 : Model.DepthPath E u n v) :
    Model.DepthPath E s (m + n) v := by
  induction h2 with
  | nil => exact h1
  | next _ hacc ih => exact Model.DepthPath.next ih hacc

theorem path : ∀ g s n u, Can g s n u → Model.DepthPath g.env s n u := by
  intro g s n u hcan
  induction hcan with
  | @terminal _ _ _ _ ho _ =>
    exact Model.DepthPath.next Model.DepthPath.nil ho
  | @via _ _ _ k _ _ ho _ _ ih =>
    have h1 : Model.DepthPath g.env _ 1 _ := Model.DepthPath.next Model.DepthPath.nil ho
    have htr := depthPath_trans h1 ih
    rwa [Nat.add_comm 1 k] at htr

theorem witness : ∀ g s n u, Can g s n u →
    ∃ xs : List Attempt, xs.length = n ∧ Dominance.follow g.env s xs = some u := by
  intro g s n u hcan
  induction hcan with
  | @terminal _ t u _ ho _ =>
    refine ⟨[t.a], rfl, ?_⟩
    unfold Dominance.follow
    rw [List.foldlM_cons]
    exact Option.bind_eq_some_iff.mpr ⟨u, ho, rfl⟩
  | @via _ t w _ _ _ ho _ _ ih =>
    rcases ih with ⟨xs, hlen, hfol⟩
    refine ⟨t.a :: xs, by simp [hlen], ?_⟩
    unfold Dominance.follow
    rw [List.foldlM_cons]
    exact Option.bind_eq_some_iff.mpr ⟨w, ho, hfol⟩

private theorem receipt_aux {g : Config} {root s u : Session} {n : Nat}
    (hp : Path g.env root s) (hcan : Can g s n u) : Model.CleanReceipt g.env root u := by
  induction hcan generalizing root with
  | terminal _ ho hact =>
    rcases Recovery.published hp ho hact with
      ⟨proof, _, htick, horig, hsql, hexec, hsnap, hres, hout⟩
    exact ⟨hact, Recovery.origin (Path.step hp ho), hout,
      proof, htick, horig, hsql, hexec, hsnap, hres⟩
  | via _ ho _ _ ih =>
    exact ih (Path.step hp ho)

theorem receipt : ∀ g s n u, Can g s n u → Model.CleanReceipt g.env s u :=
  fun _ _ _ _ hcan => receipt_aux Path.root hcan

theorem monotone : ∀ g s m n, m ≤ n → leaves g s m ⊆ leaves g s n := by
  intro g s m n hmn u hu
  rcases (FrontierLab.Oracle.Proof.exact g s m u).mp hu with ⟨d, hd, hcan⟩
  exact (FrontierLab.Oracle.Proof.exact g s n u).mpr ⟨d, Nat.le_trans hd hmn, hcan⟩

theorem saturation : ∀ g (s : Session) n, (active s.ledger).card ≤ n → ∀ u,
    u ∈ leaves g s n ↔ u ∈ leaves g s (active s.ledger).card := by
  intro g s n hle u
  constructor
  · intro hu
    rcases (FrontierLab.Oracle.Proof.exact g s n u).mp hu with ⟨d, _, hcan⟩
    have hpos := FrontierLab.Oracle.Proof.positive g s d u hcan
    exact (FrontierLab.Oracle.Proof.exact g s (active s.ledger).card u).mpr ⟨d, hpos.2, hcan⟩
  · exact fun hu => FrontierLab.Oracle.Proof.monotone g s (active s.ledger).card n hle hu

private theorem can_grow {g h : Config} (hsub : MenuSub g h) {s u : Session} {d : Nat}
    (hcan : Can g s d u) : Can h s d u := by
  induction hcan with
  | terminal ht ho hact =>
    exact Can.terminal (hsub.2 _ ht) (by unfold outcome at ho ⊢; rw [← hsub.1]; exact ho) hact
  | via ht ho hact _ ih =>
    exact Can.via (hsub.2 _ ht) (by unfold outcome at ho ⊢; rw [← hsub.1]; exact ho) hact ih

theorem grow : ∀ g h, MenuSub g h → ∀ s n, leaves g s n ⊆ leaves h s n := by
  intro g h hsub s n u hu
  rcases (FrontierLab.Oracle.Proof.exact g s n u).mp hu with ⟨d, hd, hcan⟩
  exact (FrontierLab.Oracle.Proof.exact h s n u).mpr ⟨d, hd, can_grow hsub hcan⟩

private theorem perm_flatMap_right {α β : Type*} {xs : List α} {f g : α → List β}
    (hf : ∀ x ∈ xs, (f x).Perm (g x)) : (xs.flatMap f).Perm (xs.flatMap g) := by
  induction xs with
  | nil => exact List.Perm.nil
  | cons a as ih =>
    simp only [List.flatMap_cons]
    exact (hf a (List.mem_cons_self ..)).append
      (ih (fun x hx => hf x (List.mem_cons_of_mem a hx)))

private theorem perm_flatMap_left {α β : Type*} {xs ys : List α} {f : α → List β}
    (hp : xs.Perm ys) : (xs.flatMap f).Perm (ys.flatMap f) := by
  induction hp with
  | nil => exact List.Perm.nil
  | cons x _ ih =>
    simp only [List.flatMap_cons]
    exact List.Perm.append_left (f x) ih
  | swap x y l =>
    simp only [List.flatMap_cons, ← List.append_assoc]
    exact List.Perm.append_right (l.flatMap f) List.perm_append_comm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private theorem perm_flatMap {α β : Type*} {xs ys : List α} {f g : α → List β}
    (hp : xs.Perm ys) (hf : ∀ x ∈ xs, (f x).Perm (g x)) :
    (xs.flatMap f).Perm (ys.flatMap g) :=
  (perm_flatMap_right hf).trans (perm_flatMap_left hp)

theorem orderInvariant : ∀ (g h : Config), g.env = h.env → (∀ s, (choices g s).Perm (choices h s)) →
    ∀ s n, (leaves g s n).Perm (leaves h s n) := by
  intro g h henv hperm s n
  induction n generalizing s with
  | zero => exact List.Perm.nil
  | succ n ih =>
    simp only [leaves]
    apply perm_flatMap (hperm s)
    intro t _
    have ho : outcome g s t = outcome h s t := by
      unfold outcome
      rw [henv]
    rw [ho]
    cases outcome h s t with
    | none => exact List.Perm.nil
    | some u =>
      by_cases hact : active u.ledger = ∅
      · simp only [hact, ↓reduceIte]
        exact List.Perm.refl [u]
      · simp only [hact, ↓reduceIte]
        exact ih u

theorem parent : ∀ g c u, u ∈ allLeaves g c ↔
    ∃ p ∈ frames g c.parents, ∃ d, p.level+d ≤ g.depth ∧ Can g p.src d u := by
  intro g c u
  rw [allLeaves, List.mem_flatMap]
  constructor
  · rintro ⟨p, hp, hu⟩
    rcases (FrontierLab.Oracle.Proof.exact g p.src (g.depth - p.level) u).mp hu with ⟨d, hd, hcan⟩
    have hpos := FrontierLab.Oracle.Proof.positive g p.src d u hcan
    exact ⟨p, hp, d, by omega, hcan⟩
  · rintro ⟨p, hp, d, hle, hcan⟩
    refine ⟨p, hp, (FrontierLab.Oracle.Proof.exact g p.src (g.depth - p.level) u).mpr ?_⟩
    exact ⟨d, by omega, hcan⟩

private inductive Chain (g : Config) (s : Session) : Nat → Session → Prop
  | refl : Chain g s 0 s
  | step {u v : Session} {k : Nat} {t : Trial} :
      Chain g s k u → t ∈ choices g u → outcome g u t = some v →
      active v.ledger ≠ ∅ → Chain g s (k + 1) v

private theorem chain_can {g : Config} {s u v : Session} {k d : Nat}
    (hch : Chain g s k u) (hcan : Can g u d v) : Can g s (k + d) v := by
  induction hch generalizing d with
  | refl => simpa using hcan
  | step _ ht ho hact ih =>
    have h := ih (Can.via ht ho hact hcan)
    rwa [← Nat.add_assoc, Nat.add_right_comm] at h

private def Origin (g : Config) (c : Checkpoint) (m : Machine) : Prop :=
  ∀ p ∈ m.todo, ∃ p0 ∈ frames g c.parents, p0.level ≤ p.level ∧
    Chain g p0.src (p.level - p0.level) p.src

private theorem trial_mem_choices {g : Config} {m : Machine} {p : Frame} {t : Trial} {ts : List Trial}
    (hsub : Audit.offeredAt g p) (hp : p.pending = t :: ts) (ha : allowed g m p.src t = true) :
    t ∈ choices g p.src := by
  have hmem : t ∈ (g.options p.src).take g.width := by
    unfold Audit.offeredAt at hsub
    rw [hp] at hsub
    exact hsub.subset (List.mem_cons_self ..)
  have hneq : (g.keys.state p.src.current != g.keys.state t.a.offer.sql) = true := by
    unfold allowed at ha
    exact (Bool.and_eq_true _ _).mp ha |>.1
  exact List.mem_filter.mpr ⟨hmem, hneq⟩

private theorem origin_start (g : Config) (c : Checkpoint) : Origin g c (start g c) := by
  intro p hp
  refine ⟨p, hp, Nat.le_refl _, ?_⟩
  simpa using (Chain.refl : Chain g p.src 0 p.src)

private theorem origin_tick (g : Config) (c : Checkpoint) (m : Machine)
    (hsub : ∀ p ∈ m.todo, Audit.offeredAt g p) (horig : Origin g c m) :
    Origin g c (tick g m) := by
  rcases FrontierLab.DFS.Proof.tick_cases g m with
    htick | ⟨p, ps, _, ht, htick⟩ | ⟨p, ps, t, ts, b, _, ht, _, hp, _, ⟨_, htick⟩ | ⟨ha, htick⟩⟩
  · rw [htick]; exact horig
  · rw [htick]
    intro q hq
    exact horig q (by rw [ht]; exact List.mem_cons_of_mem p hq)
  · rw [htick]
    intro q hq
    rw [List.mem_cons] at hq
    rcases hq with rfl | hq'
    · exact horig p (by rw [ht]; exact List.mem_cons_self ..)
    · exact horig q (by rw [ht]; exact List.mem_cons_of_mem p hq')
  · rw [htick]
    have hrest : ∀ q ∈ ({ p with pending := ts } :: ps),
        ∃ p0 ∈ frames g c.parents, p0.level ≤ q.level ∧
          Chain g p0.src (q.level - p0.level) q.src := by
      intro q hq
      rw [List.mem_cons] at hq
      rcases hq with rfl | hq'
      · exact horig p (by rw [ht]; exact List.mem_cons_self ..)
      · exact horig q (by rw [ht]; exact List.mem_cons_of_mem p hq')
    unfold record
    cases ho : outcome g p.src t with
    | none => exact hrest
    | some u =>
      by_cases hact : active u.ledger = ∅
      · simp only [hact, ↓reduceIte]
        exact hrest
      · simp only [hact, ↓reduceIte]
        intro q hq
        rw [List.mem_cons] at hq
        rcases hq with rfl | hq'
        · rcases horig p (by rw [ht]; exact List.mem_cons_self ..) with ⟨p0, hp0, hle, hch⟩
          have htch : t ∈ choices g p.src :=
            trial_mem_choices (hsub p (by rw [ht]; exact List.mem_cons_self ..)) hp ha
          refine ⟨p0, hp0, by simp only [freshFrame]; omega, ?_⟩
          have hsubeq : (freshFrame g u (p.level + 1)).level - p0.level =
              (p.level - p0.level) + 1 := by
            simp only [freshFrame]
            omega
          rw [hsubeq]
          exact Chain.step hch htch ho hact
        · exact hrest q hq'

private theorem origin_all (g : Config) (c : Checkpoint) (n : Nat) :
    Origin g c (iterate g (start g c) n) := by
  induction n with
  | zero => exact origin_start g c
  | succ n ih =>
    exact origin_tick g c (iterate g (start g c) n)
      (FrontierLab.Audit.Proof.submenus g c n) ih

theorem forecast : ∀ g c n u, (iterate g (start g c) n).winner = some u → u ∈ allLeaves g c := by
  intro g c n u hwin
  induction n with
  | zero => cases hwin
  | succ n ih =>
    let m := iterate g (start g c) n
    cases hm : m.winner with
    | some u' =>
      have htick : iterate g (start g c) (n + 1) = m := by
        rw [iterate, tick, FrontierLab.Model.Proof.live_false_of_winner g m u' hm]
        rfl
      rw [htick, hm] at hwin
      cases hwin
      exact ih hm
    | none =>
      rcases FrontierLab.Model.Proof.tick_winner_some g m u hm hwin with
        ⟨p, ps, tr, ts, _, _, ht, hd, hp, _, ha, ho, hact, _⟩
      have htch : tr ∈ choices g p.src :=
        trial_mem_choices (FrontierLab.Audit.Proof.submenus g c n p
          (by rw [ht]; exact List.mem_cons_self ..)) hp ha
      rcases origin_all g c n p (by rw [ht]; exact List.mem_cons_self ..) with ⟨p0, hp0, hle, hch⟩
      have hcan : Can g p0.src ((p.level - p0.level) + 1) u :=
        chain_can hch (Can.terminal htch ho hact)
      exact (FrontierLab.Oracle.Proof.parent g c u).mpr
        ⟨p0, hp0, (p.level - p0.level) + 1, by omega, hcan⟩

theorem impossible : ∀ g c, allLeaves g c = [] → (finish g (start g c)).winner = none := by
  intro g c hnil
  cases hw : (finish g (start g c)).winner with
  | none => rfl
  | some u =>
    have hmem : u ∈ allLeaves g c :=
      FrontierLab.Oracle.Proof.forecast g c (potential g (start g c)) u hw
    rw [hnil] at hmem
    cases hmem

theorem singleton : ∀ g c q, (∀ u ∈ allLeaves g c, u.current = q) →
    ∀ t, (finish g (start g c)).winner = some t → t.current = q := by
  intro g c q hall t hw
  exact hall t (FrontierLab.Oracle.Proof.forecast g c (potential g (start g c)) t hw)

theorem frontier : ∀ g c n, ∀ p ∈ (iterate g (start g c) n).todo,
    p.level ≤ g.depth → leaves g p.src (g.depth-p.level) ⊆ allLeaves g c := by
  intro g c n p hp hple u hu
  rcases (FrontierLab.Oracle.Proof.exact g p.src (g.depth - p.level) u).mp hu with ⟨d, hd, hcan⟩
  rcases origin_all g c n p hp with ⟨p0, hp0, hle, hch⟩
  have hcan' : Can g p0.src ((p.level - p0.level) + d) u := chain_can hch hcan
  exact (FrontierLab.Oracle.Proof.parent g c u).mpr
    ⟨p0, hp0, (p.level - p0.level) + d, by omega, hcan'⟩

private theorem frames_lim (g : Config) (l : Limits) (xs : List Session) :
    frames { g with lim := l } xs = frames g xs := by
  induction xs with
  | nil => rfl
  | cons s ss ih =>
    simp only [frames, freshFrame, ih]

private theorem leaves_lim (g : Config) (l : Limits) (s : Session) (n : Nat) :
    leaves { g with lim := l } s n = leaves g s n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    simp only [leaves]
    have hch : choices { g with lim := l } s = choices g s := rfl
    rw [hch]
    congr 1
    funext t
    have ho : outcome { g with lim := l } s t = outcome g s t := rfl
    rw [ho]
    cases outcome g s t with
    | none => rfl
    | some u =>
      by_cases hact : active u.ledger = ∅ <;> simp [hact, ih]

theorem noBudgetChange : ∀ g c l, allLeaves {g with lim := l} c = allLeaves g c := by
  intro g c l
  unfold allLeaves
  rw [frames_lim]
  congr 1
  funext p
  exact leaves_lim g l p.src (g.depth - p.level)

theorem targets : Goals :=
  ⟨FrontierLab.Oracle.Proof.exact,
   FrontierLab.Oracle.Proof.positive,
   FrontierLab.Oracle.Proof.path,
   FrontierLab.Oracle.Proof.witness,
   FrontierLab.Oracle.Proof.receipt,
   FrontierLab.Oracle.Proof.monotone,
   FrontierLab.Oracle.Proof.saturation,
   FrontierLab.Oracle.Proof.grow,
   FrontierLab.Oracle.Proof.orderInvariant,
   FrontierLab.Oracle.Proof.parent,
   FrontierLab.Oracle.Proof.forecast,
   FrontierLab.Oracle.Proof.impossible,
   FrontierLab.Oracle.Proof.singleton,
   FrontierLab.Oracle.Proof.frontier,
   FrontierLab.Oracle.Proof.noBudgetChange⟩

end FrontierLab.Oracle.Proof
