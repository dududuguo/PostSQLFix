import IdentityWork.FrameProof
set_option autoImplicit false
namespace P0.Work
open Spec Eval

theorem fetch_iff (c : Context) (p : Cursor) (r : Receipt) :
    fetch c p = some r ↔ c.observe (request c p) = some r ∧ r.request = request c p := by
  simp only [fetch, Option.bind_eq_bind, Option.bind_eq_some_iff]
  constructor
  · rintro ⟨a,h,h'⟩
    split at h'
    · rename_i e; cases h'; exact ⟨h,eq_of_beq e⟩
    · cases h'
  · rintro ⟨h,e⟩; exact ⟨r,h,by simp [e]⟩

theorem observed_iff (c : Context) (p : Cursor) (z : Result) :
    Observed c p z ↔ ∃ r, fetch c p = some r ∧ r.result = z := by
  constructor
  · intro h; exact ⟨⟨request c p,z⟩,(fetch_iff _ _ _).2 ⟨h,rfl⟩,rfl⟩
  · rintro ⟨r,h,rfl⟩
    obtain ⟨h1,h2⟩ := (fetch_iff _ _ _).1 h
    have : r = ⟨request c p,r.result⟩ := by rw [← h2]
    exact h1.trans (congrArg some this)

theorem success_iff (z : Result) : success z = true ↔ z = .rows ∨ z = .empty := by
  cases z <;> decide

theorem executed_iff (c : Context) (p : Cursor) :
    Executed c p ↔ ∃ r, fetch c p = some r ∧ success r.result = true := by
  simp only [Executed, observed_iff, success_iff]
  constructor
  · rintro (⟨r,h,e⟩ | ⟨r,h,e⟩)
    · exact ⟨r,h,Or.inl e⟩
    · exact ⟨r,h,Or.inr e⟩
  · rintro ⟨r,h,e | e⟩
    · exact Or.inl ⟨r,h,e⟩
    · exact Or.inr ⟨r,h,e⟩

theorem enabled_iff (c : Context) (s : State) : enabled c s = true ↔
    Observed c (start c).point .sql ∧ s.ticket = none ∧ s.point.retries < c.k ∧
    s.point.spent < c.limit ∧ Supported c.db s.point.tip ∧ active c.db s.point.tip ≠ [] := by
  simp [enabled, observed_iff, supported_iff, and_assoc]

/-- Every condition examined before staging a cursor. -/
def Pre (c : Context) (s : State) (a : Offer) :=
  enabled c s = true ∧ a.source = request c s.point ∧ Supported c.db a.target ∧
  FrameOK c.db s.point.tip a.target ∧ Faithful c.db s.point.tip a.target a.proof ∧
  (active c.db a.target).length < (active c.db s.point.tip).length ∧
  ∀ f ∈ s.point.history, ¬Present c.db a.target f

def Installed (c : Context) (s : State) (a : Offer) (u : State) :=
  u.point = candidate c s.point a.target ∧
  ((active c.db a.target = [] ∧ ∃ r, u.ticket = some r ∧ fetch c u.point = some r ∧
      success r.result = true) ∨
    (active c.db a.target ≠ [] ∧ u.ticket = none))

theorem attempt_iff (c : Context) (s : State) (a : Offer) (u : State) :
    attempt c s a = some u ↔ Pre c s a ∧ Installed c s a u := by
  have hc : (!enabled c s || a.source != request c s.point || !supported c.db a.target ||
      !frameOK c.db s.point.tip a.target || !verify c.db s.point.tip a.target a.proof ||
      decide ((active c.db a.target).length ≥ (active c.db s.point.tip).length) ||
      (active c.db a.target).any (fun k => s.point.history.contains k)) = false ↔ Pre c s a := by
    simp only [Bool.or_eq_false_iff, Bool.not_eq_false', bne_eq_false_iff_eq, Pre, verify_iff,
      supported_iff, decide_eq_false_iff_not, Nat.not_le, ge_iff_le, List.any_eq_false,
      List.contains_iff_mem, mem_active, and_assoc]
    refine and_congr_right fun he => and_congr_right fun _ => and_congr_right fun ht => ?_
    rw [frame_iff _ _ _ ((enabled_iff _ _).1 he).2.2.2.2.1]
    refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
    exact ⟨fun h f hf hp => h f hp hf,fun h f hp hf => h f hf hp⟩
  unfold attempt
  by_cases hp : Pre c s a
  · simp only [hc.2 hp, Bool.false_eq_true, if_false, hp, true_and, Installed]
    by_cases hn : active c.db a.target = []
    · simp only [hn, List.isEmpty_nil, if_true, Option.bind_eq_bind, Option.bind_eq_some_iff,
        true_and, ne_eq, not_true_eq_false, false_and, or_false]
      constructor
      · rintro ⟨r,hr,h⟩
        split at h
        · rename_i hs; cases h; exact ⟨rfl,r,rfl,hr,hs⟩
        · cases h
      · rintro ⟨h1,r,h2,h3,h4⟩
        rw [h1] at h3
        refine ⟨r,h3,?_⟩
        rw [if_pos h4]
        cases u; simp_all
    · have he : (active c.db a.target).isEmpty = false := by simp [hn]
      simp only [he, Bool.false_eq_true, if_false, hn, false_and, false_or, ne_eq,
        not_false_eq_true, true_and, Option.some.injEq]
      constructor
      · rintro rfl; exact ⟨rfl,rfl⟩
      · rintro ⟨h1,h2⟩; cases u; simp_all
  · have : (!enabled c s || a.source != request c s.point || !supported c.db a.target ||
        !frameOK c.db s.point.tip a.target || !verify c.db s.point.tip a.target a.proof ||
        decide ((active c.db a.target).length ≥ (active c.db s.point.tip).length) ||
        (active c.db a.target).any (fun k => s.point.history.contains k)) = true := by
      rw [← Bool.not_eq_false]; exact fun h => hp (hc.1 h)
    simp only [this, if_true, hp, false_and, reduceCtorEq]

theorem attempt_none (c : Context) (s : State) (a : Offer) :
    attempt c s a = none ↔ ¬∃ u, attempt c s a = some u := by
  cases h : attempt c s a <;> simp

theorem history_candidate (c : Context) (p : Cursor) (t : Query) (f : Fault) :
    f ∈ (candidate c p t).history ↔
      f ∈ p.history ∨ (Present c.db p.tip f ∧ ¬Present c.db t f) := by
  simp only [candidate, List.mem_append, List.mem_filter, Bool.not_eq_true',
    List.contains_eq_mem, decide_eq_false_iff_not, mem_active]
end P0.Work
