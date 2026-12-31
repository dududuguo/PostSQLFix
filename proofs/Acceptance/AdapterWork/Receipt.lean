import Adapter

namespace AdapterWork.Receipt
open Adapter Adapter.Receipt

theorem publish_iff (v : View) (p : Proof) (s : Seal) :
    Publish v p s ↔ Base v p ∧ s = some (v.now,p) := Iff.rfl

theorem publish_issue (v w : View) (p q : Proof) :
    Publish v p (Issue w q) ↔ Base v p ∧ w.now = v.now ∧ q = p := by
  simp only [publish_iff, Issue, Option.some.injEq, Prod.mk.injEq]

theorem not_publish_of_start (v : View) (p : Proof) (s : Seal) (h : v.start ≠ .sql) :
    ¬Publish v p s := fun hp => h hp.1.1

theorem deliver_pos (v : View) (p : Proof) (s : Seal) (h : Publish v p s) :
    deliver v p s = (v.candidate,p.status) := by
  simp [deliver, h]

theorem deliver_neg (v : View) (p : Proof) (s : Seal) (h : ¬Publish v p s) :
    deliver v p s = (v.original,v.start) := by
  simp [deliver, h]

theorem stale (v w : View) (p q : Proof) (h : w.now ≠ v.now) : ¬Publish v p (Issue w q) :=
  fun hp => h ((publish_issue v w p q).1 hp).2.1

def sample : View :=
  ⟨"a", "a", "b", "b", "a", 0, 0, ⟨0, 0, 0, none⟩, .sql, true, true⟩

theorem sample_base (st : Result) (h : ok st) : Base sample ⟨"b", st⟩ := by
  refine ⟨rfl, by decide, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, h⟩

theorem targets : Adapter.Receipt.Targets where
  exactRows := by intro b r e; cases b <;> cases r <;> cases e <;> decide
  exactEmpty := by intro b r e; cases b <;> cases r <;> cases e <;> decide
  exactSql := by intro b r e; cases b <;> cases r <;> cases e <;> decide
  exactInfra := by intro b r e; cases b <;> cases r <;> cases e <;> decide
  invalidPair := by intro r e; rfl
  conflicting := by intro e h; cases e <;> first | exact absurd rfl h | rfl
  silentEmpty := rfl
  absentRows := rfl
  malformedVeto := by intro b e; cases b <;> cases e <;> simp [normalize, ok]
  infraVeto := by intro b r; cases b <;> cases r <;> simp [normalize, ok]
  exactSeal := fun v p w q => publish_issue v w p q
  canIssue := by intro v p h; exact ⟨h, rfl⟩
  noMissing := by intro v p h; cases h.2
  noSwap := by
    intro v p q s h1 h2
    rw [h1.2] at h2
    have := h2.2
    simp only [Option.some.injEq, Prod.mk.injEq, true_and] at this
    exact this
  noRetag := by
    intro v p q hs h
    have := ((publish_issue v v p q).1 h).2.2
    exact hs (congrArg Proof.status this.symm)
  byteExact := by
    intro v p s h
    exact ⟨h.1.2.2.2.2.2.1, h.1.2.2.2.2.1.2.2.1⟩
  ownerExact := by
    intro v p s h
    obtain ⟨_, _, _, h4, h5⟩ := h.1.2.2.2.2.1
    exact ⟨h4.trans h5.symm, h5.symm⟩
  staleMonitor := by
    intro v w p q h
    exact stale v w p q (fun e => h (congrArg Stamp.monitor e))
  staleTip := by
    intro v w p q h
    exact stale v w p q (fun e => h (congrArg Stamp.tip e))
  staleSnapshot := by
    intro v w p q h
    exact stale v w p q (fun e => h (congrArg Stamp.snapshot e))
  staleExecutor := by
    intro v w p q h
    exact stale v w p q (fun e => h (congrArg Stamp.executor e))
  originalProtected := by
    intro v p s h
    apply deliver_neg
    apply not_publish_of_start
    intro e
    rw [e] at h
    rcases h with h | h <;> cases h
  outage := by
    intro v p s h
    apply deliver_neg
    apply not_publish_of_start
    rw [h]
    decide
  dirty := by
    intro v p s h hp
    rw [hp.1.2.2.1] at h
    cases h
  deadTip := by
    intro v p s h hp
    rw [hp.1.2.2.2.1] at h
    cases h
  noChange := by
    intro v p s h hp
    exact hp.1.2.1 h
  publishIff := by
    intro v p s
    by_cases hp : Publish v p s
    · rw [deliver_pos v p s hp]
      exact ⟨fun _ => hp, fun _ e => hp.1.2.1 e.symm⟩
    · rw [deliver_neg v p s hp]
      exact ⟨fun h => absurd rfl h, fun h => absurd h hp⟩
  preserveOutcome := by
    intro v p s h
    rw [deliver_pos v p s h, h.1.2.2.2.2.2.1]
    exact ⟨rfl, h.1.2.2.2.2.2.2⟩
  rollback := deliver_neg
  refines := by
    intro v p s h
    refine ⟨h.1, Or.inr ?_⟩
    rw [h.2]
    rfl
  lostSealExample := by
    refine ⟨sample, ⟨"b", .rows⟩, ⟨sample_base _ (Or.inl rfl), Or.inl rfl⟩, ?_⟩
    intro h
    cases h.2
  retagExample := by
    refine ⟨sample, ⟨"b", .rows⟩, ⟨"b", .empty⟩, rfl, rfl,
      ⟨sample_base _ (Or.inl rfl), rfl⟩, ⟨sample_base _ (Or.inr rfl), Or.inr rfl⟩, ?_⟩
    intro h
    have := ((publish_issue _ _ _ _).1 h).2.2
    cases this
  absentSnapshotExample := ⟨sample, ⟨"b", .rows⟩, rfl, ⟨sample_base _ (Or.inl rfl), rfl⟩⟩

end AdapterWork.Receipt
