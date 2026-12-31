import IdentityWork.Attempt
set_option autoImplicit false
namespace P0.Work
open Spec Eval

theorem attempt_pre {c : Context} {s : State} {a : Offer} {u : State}
    (h : attempt c s a = some u) : Pre c s a ∧ u.point = candidate c s.point a.target :=
  ⟨((attempt_iff _ _ _ _).1 h).1,((attempt_iff _ _ _ _).1 h).2.1⟩

theorem gate_iff (c : Context) (s : State) (a : Offer) :
    (∃ u, attempt c s a = some u) ↔ Allowed c s a := by
  simp only [attempt_iff]
  constructor
  · rintro ⟨u,⟨he,hs,ht,hf,hv,hl,hh⟩,hp,hu⟩
    obtain ⟨h1,h2,h3,h4,h5,_⟩ := (enabled_iff _ _).1 he
    refine ⟨h1,h2,h3,h4,hs,h5,ht,hf,hv,(fewer_iff _ _ _).2 hl,hh,fun hc => ?_⟩
    rcases hu with ⟨_,r,_,hr,hr'⟩ | ⟨hn,_⟩
    · exact (executed_iff _ _).2 ⟨r,hp ▸ hr,hr'⟩
    · exact absurd ((clean_iff ht).2 hc) hn
  · rintro ⟨h1,h2,h3,h4,hs,h5,ht,hf,hv,hl,hh,hx⟩
    have hl := (fewer_iff _ _ _).1 hl
    have he : enabled c s = true := (enabled_iff _ _).2
      ⟨h1,h2,h3,h4,h5,fun h => by rw [h] at hl; simp at hl⟩
    have hp : Pre c s a := ⟨he,hs,ht,hf,hv,hl,hh⟩
    by_cases hn : active c.db a.target = []
    · obtain ⟨r,hr,hr'⟩ := (executed_iff _ _).1 (hx ((clean_iff ht).1 hn))
      exact ⟨⟨candidate c s.point a.target,some r⟩,hp,rfl,Or.inl ⟨hn,r,rfl,hr,hr'⟩⟩
    · exact ⟨⟨candidate c s.point a.target,none⟩,hp,rfl,Or.inr ⟨hn,rfl⟩⟩

theorem step_none {c : Context} {s : State} {a : Offer} (h : attempt c s a = none) :
    (step c s a).point.tip = s.point.tip ∧ (step c s a).point.history = s.point.history ∧
    (step c s a).point.commits = s.point.commits ∧ (step c s a).ticket = s.ticket := by
  unfold step
  split
  · simp [h]
  · simp

theorem gate : GateTargets where
  parseDomain := supported_iff
  extension := sameBlock_iff
  frame := fun db q t h _ => frame_iff db q t h
  progress := fewer_iff
  exactGate := gate_iff
  fromFixed := by
    intro c s a u h
    obtain ⟨⟨_,_,_,hf,_⟩,hp⟩ := attempt_pre h
    rw [hp]; exact fixed_map hf.1 fun _ _ h => h.2.2.2
  skeletonFixed := by
    intro c s a u h
    obtain ⟨⟨_,_,_,hf,_⟩,hp⟩ := attempt_pre h
    rw [hp]; exact fixed_map hf.1 fun _ _ h => h.1
  commit := by
    intro c s a u h
    rw [(attempt_pre h).2]
    exact ⟨rfl,history_candidate c s.point a.target,rfl,rfl,rfl⟩
  noCapture := by
    intro c s a u x y r h hz hr
    obtain ⟨⟨_,_,_,hf,_⟩,hp⟩ := attempt_pre h
    obtain ⟨r',h1,h2,h3⟩ := hf.2.2 x y hz
    cases reads_unique _ _ _ _ hr h1
    rw [hp]; exact ⟨h2,h3⟩
  noFakeProgress := by
    intro c s a h
    rw [attempt_none]
    rintro ⟨u,hu⟩
    obtain ⟨⟨_,_,_,_,_,hl,_⟩,_⟩ := attempt_pre hu
    have := length_le_of_subset _ (active c.db a.target) (active_nodup c.db s.point.tip)
      fun f hf => (mem_active _ _ _).2 (h f ((mem_active _ _ _).1 hf))
    omega
  strictRetirement := by
    intro c s a u h
    obtain ⟨⟨_,_,_,_,_,hl,_⟩,hp⟩ := attempt_pre h
    have : ∃ f, Present c.db s.point.tip f ∧ ¬Present c.db a.target f := by
      apply Classical.byContradiction
      intro hn
      have := length_le_of_subset _ (active c.db a.target) (active_nodup c.db s.point.tip)
        fun f hf => (mem_active _ _ _).2 (Classical.byContradiction fun hc =>
          hn ⟨f,(mem_active _ _ _).1 hf,hc⟩)
      omega
    obtain ⟨f,h1,h2⟩ := this
    refine ⟨f,h1,by rw [hp]; exact h2,?_⟩
    rw [hp, history_candidate]; exact Or.inr ⟨h1,h2⟩
  carried := by
    intro c s a u x y f h hx hs
    obtain ⟨⟨_,_,_,_,_,_,hh⟩,hp⟩ := attempt_pre h
    obtain ⟨g,h1,h2⟩ := hs
    cases at_unique hx h1
    rw [hp, history_candidate]
    rintro (hf | ⟨_,hf⟩)
    · exact hh f hf ⟨y,h2⟩
    · exact hf ⟨y,h2⟩
  rejected := fun _ _ _ => step_none
  stale := by
    intro c s a h
    rw [attempt_none]
    rintro ⟨u,hu⟩
    exact h (attempt_pre hu).1.2.1
  lossless := by
    intro c s a u h
    rw [attempt_iff] at h ⊢
    obtain ⟨⟨h1,h2,h3,h4,_,h5,h6⟩,h7⟩ := h
    exact ⟨⟨h1,h2,h3,h4,faithful_evidence _ _ _,h5,h6⟩,h7⟩
  noSilentMove := by
    intro c s a x y hs hn
    rw [attempt_none]
    rintro ⟨u,hu⟩
    exact hn (((attempt_pre hu).1.2.2.2.2.1.2.2 _).2 ⟨x,y,hs,rfl,rfl⟩)
end P0.Work
