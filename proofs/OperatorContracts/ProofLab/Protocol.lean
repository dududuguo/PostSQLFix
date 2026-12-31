import Suite.Protocol
import ProofLab.Integration
import Proofs.Transport.Targets
set_option autoImplicit false
namespace Suite.Lab.Protocol

open PostSQLFix.Transport

private theorem room_iff (k : Nat) (c : Cursor) :
    room k c = true ↔ c.spent < k ∧ active c.session.ledger ≠ ∅ := by
  unfold room
  simp only [Bool.and_eq_true, decide_eq_true_eq]

private theorem attempt_some {E : Environment} {k : Nat} {c d : Cursor} {a : Attempt}
    (h : attempt E k c a = some d) :
    room k c = true ∧
      ((accept E c.session a.offer a.proofOfRun = none ∧ d = ⟨c.session, c.spent + 1⟩) ∨
       (∃ t, accept E c.session a.offer a.proofOfRun = some t ∧ d = ⟨t, 0⟩)) := by
  unfold attempt at h
  cases hr : room k c with
  | false =>
    rw [hr, if_neg Bool.false_ne_true] at h
    cases h
  | true =>
    rw [hr, if_pos rfl] at h
    cases hacc : accept E c.session a.offer a.proofOfRun with
    | none =>
      rw [hacc] at h
      exact ⟨rfl, Or.inl ⟨rfl, (Option.some.inj h).symm⟩⟩
    | some t =>
      rw [hacc] at h
      exact ⟨rfl, Or.inr ⟨t, rfl, (Option.some.inj h).symm⟩⟩

private theorem reach_trans {a b c : Snapshot} (hab : Reach a b) (hbc : Reach b c) :
    Reach a c := by
  induction hbc with
  | refl => exact hab
  | step _ hcom ih => exact Reach.step ih hcom

private theorem active_or_history {E : Environment} {k : Nat} {c d : Cursor}
    {xs : List Attempt} {a : Nat} (hp : Prefix E k c xs d)
    (h0 : a ∈ active c.session.ledger ∨ a ∈ c.session.ledger.history) :
    a ∈ active d.session.ledger ∨ a ∈ d.session.ledger.history := by
  induction hp with
  | nil _ => exact h0
  | cons hat _ ih =>
    apply ih
    rcases (attempt_some hat).2 with ⟨_, rfl⟩ | ⟨t, hacc, rfl⟩
    · exact h0
    · by_cases ha : a ∈ active t.ledger
      · exact Or.inl ha
      · right
        rw [Lab.Integration.retirement _ _ _ _ _ hacc]
        rcases h0 with hact | hhist
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hact, ha⟩)
        · exact Finset.mem_union_left _ hhist

theorem initSync : ∀ E q c, initial E q = some c → synced E c.session ∧
    c.session.initial = q ∧ c.session.current = q ∧ output E c.session = q ∧ c.spent = 0 := by
  intro E q c h
  unfold initial at h
  cases ha : E.analyze q with
  | none =>
    rw [ha] at h
    cases h
  | some a =>
    rw [ha] at h
    simp only [bind, Option.bind_some, pure, Option.some.injEq] at h
    subst h
    refine ⟨⟨⟨a, ha, rfl⟩, Finset.disjoint_empty_right _⟩, rfl, rfl, rfl, rfl⟩

theorem enabled : ∀ E k c a, (attempt E k c a).isSome ↔
    c.spent < k ∧ active c.session.ledger ≠ ∅ := by
  intro E k c a
  rw [← room_iff]
  unfold attempt
  cases hr : room k c with
  | false =>
    rw [if_neg Bool.false_ne_true]
    simp
  | true =>
    rw [if_pos rfl]
    cases accept E c.session a.offer a.proofOfRun with
    | none => simp
    | some _ => simp

theorem reject : ∀ E k c a, room k c → accept E c.session a.offer a.proofOfRun = none →
    attempt E k c a = some ⟨c.session,c.spent+1⟩ := by
  intro E k c a hroom hacc
  unfold attempt
  rw [if_pos hroom, hacc]

theorem reset : ∀ E k c a t, room k c → accept E c.session a.offer a.proofOfRun = some t →
    attempt E k c a = some ⟨t,0⟩ := by
  intro E k c a t hroom hacc
  unfold attempt
  rw [if_pos hroom, hacc]

theorem count : ∀ E k c a d, attempt E k c a = some d → d.spent ≤ k := by
  intro E k c a d h
  rcases attempt_some h with ⟨hroom, ⟨_, rfl⟩ | ⟨_, _, rfl⟩⟩
  · have hlt := ((room_iff k c).mp hroom).1
    exact Nat.succ_le_of_lt hlt
  · exact Nat.zero_le k

theorem descends : ∀ E k c a d, attempt E k c a = some d → remaining k d < remaining k c := by
  intro E k c a d h
  rcases attempt_some h with ⟨hroom, hbranch⟩
  rcases (room_iff k c).mp hroom with ⟨hlt, hne⟩
  unfold remaining
  rcases hbranch with ⟨_, rfl⟩ | ⟨t, hacc, rfl⟩
  · have hpos : 1 ≤ (active c.session.ledger).card :=
      Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
    have hmul : k ≤ (active c.session.ledger).card * k := by
      simpa [Nat.one_mul] using Nat.mul_le_mul_right k hpos
    generalize (active c.session.ledger).card * k = m at hmul ⊢
    dsimp only
    omega
  · have hdec : (active t.ledger).card + 1 ≤ (active c.session.ledger).card :=
      Lab.Integration.decrease E c.session a.offer a.proofOfRun t hacc
    have hmul : (active t.ledger).card * k + k ≤ (active c.session.ledger).card * k := by
      simpa [Nat.add_mul, Nat.one_mul] using Nat.mul_le_mul_right k hdec
    generalize (active t.ledger).card * k = m1 at hmul ⊢
    generalize (active c.session.ledger).card * k = m2 at hmul ⊢
    dsimp only
    omega

theorem replayIff : ∀ E k c xs d, applyLog E k c xs = some d ↔ Prefix E k c xs d := by
  intro E k c xs d
  induction xs generalizing c with
  | nil =>
    constructor
    · intro h
      unfold applyLog at h
      have heq := Option.some.inj h
      subst heq
      exact Prefix.nil c
    · intro hp
      cases hp
      rfl
  | cons a rest ih =>
    constructor
    · intro h
      unfold applyLog at h
      cases hat : attempt E k c a with
      | none =>
        rw [hat] at h
        cases h
      | some u =>
        rw [hat] at h
        simp only [bind, Option.bind_some] at h
        exact Prefix.cons hat ((ih u).mp h)
    · intro hp
      cases hp with
      | cons hat hrest =>
        unfold applyLog
        rw [hat]
        simp only [bind, Option.bind_some]
        exact (ih _).mpr hrest

theorem deterministic : ∀ E k c xs d e, Prefix E k c xs d → Prefix E k c xs e → d = e := by
  intro E k c xs d e hd he
  have h1 := (replayIff E k c xs d).mpr hd
  have h2 := (replayIff E k c xs e).mpr he
  exact Option.some.inj (h1.symm.trans h2)

theorem split : ∀ E k c xs ys d, Prefix E k c (xs ++ ys) d ↔
    ∃ u, Prefix E k c xs u ∧ Prefix E k u ys d := by
  intro E k c xs ys d
  induction xs generalizing c with
  | nil =>
    constructor
    · intro h
      exact ⟨c, Prefix.nil c, h⟩
    · rintro ⟨u, h1, h2⟩
      cases h1
      exact h2
  | cons a rest ih =>
    constructor
    · intro h
      cases h with
      | cons hat hrest =>
        rcases (ih _).mp hrest with ⟨u, h1, h2⟩
        exact ⟨u, Prefix.cons hat h1, h2⟩
    · rintro ⟨u, h1, h2⟩
      cases h1 with
      | cons hat hrest =>
        exact Prefix.cons hat ((ih _).mpr ⟨u, hrest, h2⟩)

theorem globalBound : ∀ E k c xs d, Prefix E k c xs d →
    xs.length + remaining k d ≤ remaining k c := by
  intro E k c xs d hp
  induction hp with
  | nil s =>
    simp
  | cons hat _ ih =>
    have hd := descends E k _ _ _ hat
    simp only [List.length_cons]
    omega

theorem commitsBound : ∀ E k c xs d, Prefix E k c xs d →
    taken E k c xs + (active d.session.ledger).card ≤ (active c.session.ledger).card := by
  intro E k c xs d hp
  induction hp with
  | nil s =>
    simp [taken]
  | cons hat _ ih =>
    unfold taken
    rw [hat]
    rcases (attempt_some hat).2 with ⟨_, rfl⟩ | ⟨t, hacc, rfl⟩
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.zero_add]
      exact ih
    · simp only [↓reduceIte]
      dsimp only at ih
      have hdec := Lab.Integration.decrease E _ _ _ t hacc
      omega

theorem sync : ∀ E k c xs d, synced E c.session → Prefix E k c xs d → synced E d.session := by
  intro E k c xs d hsync hp
  induction hp with
  | nil _ => exact hsync
  | cons hat _ ih =>
    apply ih
    rcases (attempt_some hat).2 with ⟨_, rfl⟩ | ⟨t, hacc, rfl⟩
    · exact hsync
    · exact Lab.Integration.fresh E _ _ _ t hacc

theorem origin : ∀ E k c xs d, Prefix E k c xs d → d.session.initial = c.session.initial := by
  intro E k c xs d hp
  induction hp with
  | nil _ => rfl
  | cons hat _ ih =>
    rcases (attempt_some hat).2 with ⟨_, rfl⟩ | ⟨t, hacc, rfl⟩
    · exact ih
    · exact ih.trans (Lab.Integration.sourceIdentity E _ _ _ t hacc).2.1

theorem mapToKernel : ∀ E k c xs d, Prefix E k c xs d →
    Reach c.session.ledger d.session.ledger := by
  intro E k c xs d hp
  induction hp with
  | nil s => exact Reach.refl s.session.ledger
  | cons hat _ ih =>
    rcases (attempt_some hat).2 with ⟨_, rfl⟩ | ⟨t, hacc, rfl⟩
    · exact ih
    · rcases (Lab.Integration.accept_some E _ _ _ t).mp hacc with ⟨u, hsp, hbranch⟩
      have hled : t.ledger = u := by
        rcases hbranch with ⟨_, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;> rfl
      rcases Lab.Integration.stagePlan_commit E _ _ u hsp with
        ⟨_, _, _, _, _, _, _, _, hcom, _⟩
      rw [← hled] at hcom
      exact reach_trans (Reach.step (Reach.refl _) hcom) ih

theorem historical : ∀ E k c xs d, Prefix E k c xs d →
    c.session.ledger.history ⊆ d.session.ledger.history := by
  intro E k c xs d hp
  induction hp with
  | nil _ => exact Finset.Subset.refl _
  | @cons s _ _ _ _ hat _ ih =>
    rcases (attempt_some hat).2 with ⟨_, rfl⟩ | ⟨t, hacc, rfl⟩
    · exact ih
    · have hsub : s.session.ledger.history ⊆ t.ledger.history := by
        rw [Lab.Integration.retirement E _ _ _ t hacc]
        exact Finset.subset_union_left
      exact Finset.Subset.trans hsub ih

theorem exactRetired : ∀ E k c xs d a, synced E c.session → Prefix E k c xs d →
    a ∈ active c.session.ledger → (a ∈ d.session.ledger.history ↔ a ∉ active d.session.ledger) := by
  intro E k c xs d a hsync hp ha
  have hdisj : Disjoint (active d.session.ledger) d.session.ledger.history :=
    (sync E k c xs d hsync hp).2
  have hor := active_or_history hp (Or.inl ha)
  constructor
  · intro hhist hact
    exact Finset.disjoint_left.mp hdisj hact hhist
  · intro hnot
    exact hor.resolve_left hnot

theorem interval : ∀ E k c xs d ys f a, synced E c.session →
    Prefix E k c xs d → Prefix E k d ys f → a ∈ active c.session.ledger →
    a ∈ active f.session.ledger → a ∈ active d.session.ledger := by
  intro E k c xs d ys f a hsync hcd hdf hac haf
  by_contra hnot
  have hhistd : a ∈ d.session.ledger.history :=
    (exactRetired E k c xs d a hsync hcd hac).mpr hnot
  have hhistf : a ∈ f.session.ledger.history :=
    historical E k d ys f hdf hhistd
  have hdisjf : Disjoint (active f.session.ledger) f.session.ledger.history :=
    (sync E k d ys f (sync E k c xs d hsync hcd) hdf).2
  exact Finset.disjoint_left.mp hdisjf haf hhistf

theorem noReappearance : ∀ E k (c : Cursor) (a : Attempt) t ev x y u xs v ys,
    accept E c.session a.offer a.proofOfRun = some t →
    E.compile c.session.current a.offer.sql = some ev → (x,y) ∈ ev.transport →
    Prefix E k ⟨t,0⟩ xs u → key c.session.ledger.names x ∉ active u.session.ledger →
    Prefix E k u ys v → x ∉ v.session.ledger.raw ∧ y ∉ v.session.ledger.raw := by
  intro E k c a t ev x y u xs v ys hacc hev hxy htu hnot huv
  rcases (Lab.Integration.accept_some E c.session a.offer a.proofOfRun t).mp hacc with
    ⟨led, hsp, hbranch⟩
  have hled : t.ledger = led := by
    rcases hbranch with ⟨_, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;> rfl
  rcases Lab.Integration.stagePlan_commit E c.session a.offer led hsp with
    ⟨_, bAn, ev', _, _, _, hev', _, hcom, _⟩
  have heq : ev' = ev := Option.some.inj (hev'.symm.trans hev)
  subst heq
  rw [← hled] at hcom
  have hrtu : Reach t.ledger u.session.ledger := mapToKernel E k ⟨t, 0⟩ xs u htu
  have hruv : Reach u.session.ledger v.session.ledger := mapToKernel E k u ys v huv
  have hnr := PostSQLFix.Transport.Proofs.noResurrection
    c.session.ledger (raw bAn) ev'.transport t.ledger x y u.session.ledger v.session.ledger
    hcom hxy hrtu hnot hruv
  exact ⟨hnr.1, hnr.2.1⟩

theorem cleanTerminal : ∀ E k c xs d, active c.session.ledger = ∅ → Prefix E k c xs d →
    xs = [] ∧ d = c := by
  intro E k c xs d hclean hp
  cases hp with
  | nil _ => exact ⟨rfl, rfl⟩
  | cons hat _ =>
    have hne := ((room_iff k c).mp (attempt_some hat).1).2
    exact absurd hclean hne

theorem exhausted : ∀ E k c xs d, k ≤ c.spent → Prefix E k c xs d → xs = [] ∧ c = d := by
  intro E k c xs d hle hp
  cases hp with
  | nil _ => exact ⟨rfl, rfl⟩
  | cons hat _ =>
    have hlt := ((room_iff k c).mp (attempt_some hat).1).1
    omega

theorem partialRollback : ∀ E q c k xs d, initial E q = some c → Prefix E k c xs d →
    active d.session.ledger ≠ ∅ → output E d.session = q := by
  intro E q c k xs d h0 hp hne
  have hdinit : d.session.initial = q := (origin E k c xs d hp).trans (initSync E q c h0).2.1
  unfold output
  cases d.session.ticket with
  | none => exact hdinit
  | some r =>
    dsimp only
    have hdec : decide (active d.session.ledger = ∅) = false := decide_eq_false hne
    rw [hdec, Bool.false_and, if_neg Bool.false_ne_true]
    exact hdinit

theorem publication : ∀ E q c k xs d, initial E q = some c → Prefix E k c xs d →
    output E d.session ≠ q → active d.session.ledger = ∅ ∧
    ∃ r, d.session.ticket = some r ∧ r.origin = q ∧ r.sql = output E d.session ∧
    r.snapshot = E.snapshot ∧ r.executor = E.executor ∧ (r.result = .rows ∨ r.result = .empty) := by
  intro E q c k xs d h0 hp hne
  have hdinit : d.session.initial = q := (origin E k c xs d hp).trans (initSync E q c h0).2.1
  cases htk : d.session.ticket with
  | none =>
    unfold output at hne
    rw [htk, hdinit] at hne
    exact absurd rfl hne
  | some r =>
    cases hcond : (decide (active d.session.ledger = ∅) &&
        usable E d.session.initial d.session.current r) with
    | false =>
      unfold output at hne
      rw [htk] at hne
      dsimp only at hne
      rw [hcond, if_neg Bool.false_ne_true, hdinit] at hne
      exact absurd rfl hne
    | true =>
      have hout : output E d.session = d.session.current := by
        unfold output
        rw [htk]
        dsimp only
        rw [hcond, if_pos rfl]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      rcases hcond with ⟨hact, hus⟩
      unfold usable at hus
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hus
      rcases hus with ⟨⟨⟨⟨hsnap, hexec⟩, horig⟩, hsql⟩, hres⟩
      rw [hdinit] at horig
      exact ⟨hact, r, rfl, horig, hsql.trans hout.symm, hsnap, hexec, hres⟩

theorem frontierIff : ∀ E k s xs t, t ∈ frontier E k s xs ↔
    ∃ ys, ys.Sublist xs ∧ Prefix E k s ys t := by
  intro E k s xs t
  induction xs generalizing s with
  | nil =>
    unfold frontier
    constructor
    · intro h
      have heq : t = s := List.mem_singleton.mp h
      subst heq
      exact ⟨[], List.Sublist.slnil, Prefix.nil t⟩
    · rintro ⟨ys, hsub, hp⟩
      cases hsub
      cases hp
      exact List.mem_singleton.mpr rfl
  | cons a rest ih =>
    unfold frontier
    rw [List.mem_append]
    constructor
    · intro h
      rcases h with hl | hr
      · rcases (ih s).mp hl with ⟨ys, hsub, hp⟩
        exact ⟨ys, List.Sublist.cons a hsub, hp⟩
      · cases hat : attempt E k s a with
        | none =>
          rw [hat] at hr
          cases hr
        | some u =>
          rw [hat] at hr
          rcases (ih u).mp hr with ⟨ys, hsub, hp⟩
          exact ⟨a :: ys, List.Sublist.cons₂ a hsub, Prefix.cons hat hp⟩
    · rintro ⟨ys, hsub, hp⟩
      cases hsub with
      | cons _ hsub' =>
        exact Or.inl ((ih s).mpr ⟨ys, hsub', hp⟩)
      | cons₂ _ hsub' =>
        cases hp with
        | cons hat hrest =>
          right
          rw [hat]
          exact (ih _).mpr ⟨_, hsub', hrest⟩

theorem noLostPath : ∀ E k s xs ys t, xs.Sublist ys → t ∈ frontier E k s xs →
    t ∈ frontier E k s ys := by
  intro E k s xs ys t hxy hmem
  rcases (frontierIff E k s xs t).mp hmem with ⟨zs, hsub, hp⟩
  exact (frontierIff E k s ys t).mpr ⟨zs, hsub.trans hxy, hp⟩

theorem traceBound : ∀ E k s xs t, t ∈ frontier E k s xs →
    ∃ ys, ys.Sublist xs ∧ ys.length ≤ remaining k s ∧ applyLog E k s ys = some t := by
  intro E k s xs t hmem
  rcases (frontierIff E k s xs t).mp hmem with ⟨ys, hsub, hp⟩
  have hgb := globalBound E k s ys t hp
  exact ⟨ys, hsub, by omega, (replayIff E k s ys t).mpr hp⟩

theorem targets : ProtocolTargets :=
  ⟨initSync, enabled, reject, reset, count, descends, replayIff, deterministic, split, globalBound,
    commitsBound, sync, origin, mapToKernel, historical, exactRetired, interval, noReappearance,
    cleanTerminal, exhausted, partialRollback, publication, frontierIff, noLostPath, traceBound⟩

end Suite.Lab.Protocol
