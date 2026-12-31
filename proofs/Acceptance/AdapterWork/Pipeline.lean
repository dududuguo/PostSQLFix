import Adapter
import AdapterWork.Scope
import AdapterWork.Bind
import AdapterWork.Identity
import AdapterWork.Receipt

namespace AdapterWork.Pipeline
open Adapter Adapter.Scope Adapter.Bind Adapter.Identity Adapter.Receipt Adapter.Pipeline

theorem runs_reach : ∀ (s : State) (xs : List State) (t : State), Runs s xs t → Reach s t
  | s, [], t, h => by
    cases h
    exact .refl _
  | s, u :: us, t, h =>
    AdapterWork.Identity.reach_trans (.next (.refl s) h.1) (runs_reach u us t h.2)

theorem runs_len : ∀ (s : State) (xs : List State) (t : State), Runs s xs t →
    xs.length + (keys t.locks t.active).length ≤ (keys s.locks s.active).length
  | s, [], t, h => by
    cases h
    simp
  | s, u :: us, t, h => by
    have h1 := AdapterWork.Identity.step_len s u h.1
    have h2 := runs_len u us t h.2
    simp only [List.length_cons]
    omega

theorem runs_terminal : ∀ (s : State) (xs : List State) (t : State), Runs s xs t →
    t.active = [] → ∀ u us, ¬Runs s (xs ++ [u]) us
  | s, [], t, h, ht, u, us, h' => by
    cases h
    exact AdapterWork.Identity.targets.terminal s u ht h'.1
  | s, w :: ws, t, h, ht, u, us, h' =>
    runs_terminal w ws t h.2 ht u us h'.2

theorem no_outstanding (s t : State) (xs : List Site) (v : View) (p : Proof) (stamp : Seal)
    (h : Eligible s t xs v p stamp) : xs = [] ∧ t.active = [] := by
  obtain ⟨_, hS, hC, hP⟩ := h
  have hk : keys t.locks t.active = [] := hC.1 hP.1.2.2.1
  have ht : t.active = [] := by
    cases ha : t.active with
    | nil => rfl
    | cons y ys =>
      have := AdapterWork.Identity.canon_mem t.locks y t.active (by rw [ha]; simp)
      rw [hk] at this
      cases this
  refine ⟨?_, ht⟩
  cases xs with
  | nil => rfl
  | cons y ys =>
    have := (hS (extract y)).2 (by simp)
    rw [ht] at this
    cases this

theorem targets : Adapter.Pipeline.Targets where
  slotDominates := by
    intro s t i hs ht
    unfold extract
    rw [hs, ht]
    rfl
  pathWitness := by
    intro x p k h
    unfold extract at h
    cases hx : x.slot with
    | some i =>
      rw [hx] at h
      cases h
    | none =>
      rw [hx] at h
      simp only [raw, Key.binding.injEq] at h
      exact AdapterWork.Bind.key_witness _ _ _ _ p k h
  captureAvoided := by
    intro x fs f outer hx
    show raw x.slot (some (key x.reader x.alias x.field (collect (x.frames ++ outer))))
        (.function none) = raw x.slot (some (key x.reader x.alias x.field (collect x.frames)))
        (.function none)
    rw [hx, AdapterWork.Scope.collect_barrier]
  aliasStable := by
    intro r a b c p s fs gs ha hb
    exact congrArg Key.binding
      (AdapterWork.Bind.targets.sameRole r a b c p s (collect fs) (collect gs) ha hb)
  foldOrder := by
    intro xs ys m hp
    apply AdapterWork.Identity.keys_perm
    intro k
    exact (hp.map extract).mem_iff
  historyBlock := by
    intro s t x hx hh hs
    exact hs.1.2.2.2.2.1 _ (AdapterWork.Identity.canon_mem t.locks _ t.active hx) hh
  carry := by
    intro s t x y h hx hy he hh
    have hK : canon s.locks (extract x) ∈ keys t.locks t.active := by
      rw [he]
      exact AdapterWork.Identity.canon_mem t.locks _ t.active hy
    rcases (h.2 _).1 hh with h1 | ⟨_, h2⟩
    · exact h.1.2.2.2.2.1 _ hK h1
    · exact h2 hK
  noReturn := by
    intro s t u x k h hr hk hh
    exact AdapterWork.Identity.locked_never_returns s t u (extract x) k h hr hk hh
  runsReach := runs_reach
  lengthBound := runs_len
  cleanTerminal := runs_terminal
  noOutstanding := no_outstanding
  retiredAll := by
    intro s t xs v p stamp h k hk
    have ht := (no_outstanding s t xs v p stamp h).2
    refine (h.1.2 k).2 (Or.inr ⟨hk, ?_⟩)
    rw [ht]
    simp [keys]
  noMissing := by
    intro s t xs v p h
    cases h.2.2.2.2
  noPartial := by
    intro s t x xs v p stamp h
    cases (no_outstanding s t _ v p stamp h).1
  exactOrigin := by
    intro s t xs v p w q h
    obtain ⟨hB, hw, hq⟩ := (AdapterWork.Receipt.publish_issue v w p q).1 h.2.2.2
    exact ⟨hw.symm, hq.symm, hB.2.2.2.2.2.1, hB.2.2.2.2.1.1⟩
  success := by
    intro s t xs v p stamp h
    exact ⟨AdapterWork.Receipt.deliver_pos v p stamp h.2.2.2, h.2.2.2.1.2.2.2.2.2.2⟩
  examplePair := by
    have ks : keys (fun _ => none) [Key.slot 0] = [.slot 0] := by decide
    have kt : keys (fun _ => none) ([] : List Key) = [] := rfl
    have step : Step ⟨[.slot 0], fun _ => none, []⟩ ⟨[], fun _ => none, [.slot 0]⟩ := by
      refine ⟨⟨fun _ => Iff.rfl, fun _ _ h => h, fun _ _ => rfl, ?_, ?_, ?_⟩, ?_⟩
      · intro k v _ h2
        cases h2
      · intro k _ h
        cases h
      · simp only [ks, kt]
        decide
      · intro k
        simp only [ks, kt]
        simp
    have elig : ∀ st, ok st → Eligible ⟨[.slot 0], fun _ => none, []⟩ ⟨[], fun _ => none, [.slot 0]⟩
        [] AdapterWork.Receipt.sample ⟨"b", st⟩ (Issue AdapterWork.Receipt.sample ⟨"b", st⟩) := by
      intro st hst
      refine ⟨step, fun _ => Iff.rfl, ⟨fun _ => kt, fun _ => rfl⟩, ?_⟩
      exact ⟨AdapterWork.Receipt.sample_base st hst, rfl⟩
    refine ⟨_, _, AdapterWork.Receipt.sample, ⟨"b", .rows⟩, ⟨"b", .empty⟩, rfl, rfl, rfl, rfl,
      elig _ (Or.inl rfl), elig _ (Or.inr rfl), ?_⟩
    intro h
    have := ((AdapterWork.Receipt.publish_issue _ _ _ _).1 h.2.2.2).2.2
    cases this

end AdapterWork.Pipeline
