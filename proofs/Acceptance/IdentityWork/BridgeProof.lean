import IdentityWork.ContinuityProof
set_option autoImplicit false
namespace P0.Work
open Spec Eval Bridge Adapter.Identity

theorem token_inj : Function.Injective token := by
  rintro ⟨⟨r,o,t,n⟩,f⟩ ⟨⟨r',o',t',n'⟩,f'⟩ h
  simp only [token, Adapter.Key.binding.injEq, Adapter.Binding.bound.injEq, List.cons.injEq,
    Prod.mk.injEq, Option.some.injEq, Adapter.Role.physical.injEq, true_and, and_true] at h
  obtain ⟨rfl,rfl,⟨rfl,rfl⟩,rfl⟩ := h
  rfl

theorem mem_tokens (l : List Fault) (f : Fault) : token f ∈ l.map token ↔ f ∈ l := by
  rw [List.mem_map]
  exact ⟨fun ⟨_,h,e⟩ => token_inj e ▸ h,fun h => ⟨f,h,rfl⟩⟩

theorem tokens_nodup (l : List Fault) (h : l.Nodup) : (l.map token).Nodup :=
  nodup_map_on _ _ h fun _ _ _ _ e => token_inj e

theorem mem_decodeAll {db : Catalog} {q : Query} {xs : List Raw}
    (h : ∀ k, k ∈ xs ↔ Reported db q k) (z : Raw) :
    z ∈ decodeAll q xs ↔ z ∈ (active db q).map token := by
  simp only [decodeAll, mem_eraseDups, List.mem_map, List.mem_filterMap, h, mem_active]
  constructor
  · rintro ⟨f,⟨_,⟨x,g,hx,rfl⟩,hd⟩,rfl⟩
    rw [decode_at hx] at hd; cases hd
    exact ⟨_,⟨x,hx⟩,rfl⟩
  · rintro ⟨f,⟨x,hx⟩,rfl⟩
    exact ⟨f,⟨_,⟨x,f,hx,rfl⟩,decode_at hx⟩,rfl⟩

theorem decodeAll_perm {db : Catalog} {q : Query} {xs : List Raw}
    (h : ∀ k, k ∈ xs ↔ Reported db q k) : (decodeAll q xs).Perm ((active db q).map token) :=
  perm_of_mem _ _ (nodup_eraseDups _) (tokens_nodup _ (active_nodup db q)) (mem_decodeAll h)

theorem keys_plain (m : Locks) (hm : ∀ k, m k = none) (xs : List Raw) (h : xs.Nodup) :
    keys m xs = xs := by
  have : xs.map (canon m) = xs := by
    conv => rhs; rw [← List.map_id xs]
    exact List.map_congr_left fun k _ => by simp [canon, hm]
  rw [keys, this, eraseDups_eq_self _ h]

theorem gate_input {c : Context} {s : State} {a : Offer}
    (h : Faithful c.db s.point.tip a.target a.proof) :
    Adapter.Ledger.check (input c s a) = true ↔
      Fewer c.db s.point.tip a.target ∧ (∀ f ∈ s.point.history, ¬Present c.db a.target f) := by
  have hp := decodeAll_perm h.1
  have hq := decodeAll_perm h.2.1
  have hold : Adapter.Ledger.oldKeys (input c s a) = decodeAll s.point.tip a.proof.previous :=
    keys_plain _ (fun _ => rfl) _ (nodup_eraseDups _)
  have hnew : Adapter.Ledger.newKeys (input c s a) = decodeAll a.target a.proof.proposed :=
    keys_plain _ (fun _ => rfl) _ (nodup_eraseDups _)
  have h1 : Adapter.Ledger.sameRaw (input c s a) = true := by
    simp only [Adapter.Ledger.sameRaw, Adapter.Ledger.subset, input, Bool.and_eq_true,
      List.all_eq_true, decide_eq_true_eq]
    exact ⟨fun k hk => hp.mem_iff.2 hk,fun k hk => hp.mem_iff.1 hk⟩
  have h2 : Adapter.Ledger.retains (input c s a) = true := rfl
  have h3 : Adapter.Ledger.stableRaw (input c s a) = true := by
    simp only [Adapter.Ledger.stableRaw, List.all_eq_true, decide_eq_true_eq]
    intro _ _; rfl
  have h4 : Adapter.Ledger.supported (input c s a) = true := rfl
  have h5 : Adapter.Ledger.safe (input c s a) = true ↔
      ∀ f ∈ s.point.history, ¬Present c.db a.target f := by
    simp only [Adapter.Ledger.safe, hnew, List.all_eq_true, decide_eq_true_eq]
    constructor
    · intro hs f hf hpf
      exact hs (token f) (hq.mem_iff.2 ((mem_tokens _ _).2 ((mem_active _ _ _).2 hpf)))
        ((mem_tokens _ _).2 hf)
    · intro hs k hk hr
      obtain ⟨f,hf,rfl⟩ := List.mem_map.1 (hq.mem_iff.1 hk)
      exact hs f ((mem_tokens _ _).1 hr) ((mem_active _ _ _).1 hf)
  simp only [Adapter.Ledger.check, h1, h2, h3, h4, Bool.true_and, Bool.and_eq_true, h5,
    decide_eq_true_eq, hold, hnew, hp.length_eq, hq.length_eq, List.length_map, fewer_iff]
  exact and_comm

theorem frozen_step {c : Context} {s : State} {a : Offer} {u : State}
    (h : attempt c s a = some u) : Step (project c s) (project c u) := by
  obtain ⟨⟨_,_,_,_,_,hl,hh⟩,hp⟩ := attempt_pre h
  have k1 : keys (project c s).locks (project c s).active = (active c.db s.point.tip).map token :=
    keys_plain _ (fun _ => rfl) _ (tokens_nodup _ (active_nodup _ _))
  have k2 : keys (project c u).locks (project c u).active = (active c.db a.target).map token := by
    have : (project c u).active = (active c.db a.target).map token := by
      simp only [project, hp, candidate]
    rw [this]
    exact keys_plain _ (fun _ => rfl) _ (tokens_nodup _ (active_nodup _ _))
  refine ⟨⟨fun _ => Iff.rfl,fun _ _ h => h,fun _ _ => rfl,fun _ _ _ h => (by cases h),?_,?_⟩,?_⟩
  · rw [k2]
    intro k hk hr
    obtain ⟨f,hf,rfl⟩ := List.mem_map.1 hk
    exact hh f ((mem_tokens _ _).1 hr) ((mem_active _ _ _).1 hf)
  · rw [k1, k2, List.length_map, List.length_map]; exact hl
  · intro k
    rw [k1, k2]
    have e : ∀ f, f ∈ u.point.history ↔ f ∈ s.point.history ∨
        (Present c.db s.point.tip f ∧ ¬Present c.db a.target f) := by
      rw [hp]; exact history_candidate c s.point a.target
    show k ∈ u.point.history.map token ↔ k ∈ s.point.history.map token ∨ _
    constructor
    · intro hk
      obtain ⟨f,hf,rfl⟩ := List.mem_map.1 hk
      simpa only [mem_tokens, mem_active] using (e f).1 hf
    · rintro (hk | ⟨hk,hn⟩)
      · obtain ⟨f,hf,rfl⟩ := List.mem_map.1 hk
        exact (mem_tokens _ _).2 ((e f).2 (Or.inl hf))
      · obtain ⟨f,hf,rfl⟩ := List.mem_map.1 hk
        rw [mem_tokens, mem_active] at hn
        exact (mem_tokens _ _).2 ((e f).2 (Or.inr ⟨(mem_active _ _ _).1 hf,hn⟩))

theorem reach_trans {s t u : Adapter.Identity.State} (h : Reach s t) (k : Reach t u) :
    Reach s u := by
  induction k with
  | refl => exact h
  | next _ hs ih => exact .next ih hs

theorem frozen_run (c : Context) (s : State) (xs : List Offer) :
    Reach (project c s) (project c (scan c s xs)) := by
  induction xs generalizing s with
  | nil => exact .refl _
  | cons a xs ih =>
    rw [scan_cons]
    refine reach_trans ?_ (ih _)
    cases h : attempt c s a with
    | none =>
      obtain ⟨h1,h2,_⟩ := step_none h
      have : project c (step c s a) = project c s := by simp only [project, h1, h2]
      rw [this]; exact .refl _
    | some u =>
      have : step c s a = u := by simp [step, (attempt_pre h).1.1, h]
      rw [this]; exact .next (.refl _) (frozen_step h)

theorem bridge : Bridge.Targets where
  decodeExact := fun _ _ _ _ _ h => decode_at h
  decodable := by
    rintro db q k _ ⟨x,f,h,rfl⟩; exact ⟨f,decode_at h,x,h⟩
  decodeIff := by
    intro db q x t y f g _ _ h k
    rw [decode_at h, decode_at k]
    constructor
    · intro e; cases e; exact ⟨f,h,k⟩
    · rintro ⟨j,h1,h2⟩; rw [at_unique h h1, at_unique k h2]
  injective := token_inj
  versioned := by
    intro db q t e k u f _ _ hv hl hd
    obtain ⟨x,y,g,h1,h2,e'⟩ := (required_iff _ _ _ _).1 ((((verify_iff _ _ _ _).1 hv).2.2 _).1 hl)
    simp only [Prod.mk.injEq] at e'
    rw [e'.1, decode_at h1] at hd; cases hd
    rw [e'.2]; exact decode_at h2
  total := fun _ _ _ _ h => decodeAll_perm h
  oldGate := fun _ _ _ _ _ h => gate_input ((verify_iff _ _ _ _).1 h)
  frozenStep := fun _ _ _ _ => frozen_step
  frozenRun := frozen_run
  actualLedger := by
    intro c s a u h
    obtain ⟨⟨_,_,_,_,hv,hl,hh⟩,hp⟩ := attempt_pre h
    have hc := (gate_input hv).2 ⟨(fewer_iff _ _ _).2 hl,hh⟩
    have h1 := decodeAll_perm hv.1
    have h2 := decodeAll_perm hv.2.1
    have hold : Adapter.Ledger.oldKeys (input c s a) = decodeAll s.point.tip a.proof.previous :=
      keys_plain _ (fun _ => rfl) _ (nodup_eraseDups _)
    have hnew : Adapter.Ledger.newKeys (input c s a) = decodeAll a.target a.proof.proposed :=
      keys_plain _ (fun _ => rfl) _ (nodup_eraseDups _)
    have hu : (project c u).active = (active c.db a.target).map token := by
      simp only [project, hp, candidate]
    have hk := (frozen_step h).2
    rw [show keys (project c s).locks (project c s).active = _ from
        keys_plain _ (fun _ => rfl) _ (tokens_nodup _ (active_nodup _ _)),
      show keys (project c u).locks (project c u).active = _ from
        keys_plain _ (fun _ => rfl) _ (tokens_nodup _ (active_nodup _ _)), hu] at hk
    simp only [Adapter.Ledger.run, hc, if_true]
    refine ⟨fun k => ?_,fun k => ?_⟩
    · rw [hu]; exact h2.mem_iff
    · rw [hk]
      simp only [Adapter.Ledger.commit, hold, hnew, List.mem_append, List.mem_filter,
        decide_eq_true_eq, h1.mem_iff, h2.mem_iff]
      exact Iff.rfl
end P0.Work
