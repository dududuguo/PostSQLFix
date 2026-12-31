/- Continuation at a committed MySQL state. The parser and the executor supply
   the resolved site and the observation stamp. The existing monitor, including
   its frame and history checks, supplies the decision on the new proposal. -/
namespace GroupContinuation

structure Tip where
  stamp : Nat
  site : Nat
  remaining : Nat
  perState : Nat
  deriving DecidableEq

structure Receipt where
  stamp : Nat
  code : Nat
  site : Nat

def eligible (t : Tip) (r : Receipt) : Prop :=
  t.stamp = r.stamp ∧ r.code = 1055 ∧ t.site = r.site ∧
  0 < t.remaining ∧ 0 < t.perState

instance (t : Tip) (r : Receipt) : Decidable (eligible t r) := by
  unfold eligible
  infer_instance

inductive Outcome where
  | skip
  | rejected
  | committed
  deriving DecidableEq

def dispatch (t : Tip) (r : Receipt) (gate : Bool) : Outcome × Nat :=
  if eligible t r then
    (if gate then .committed else .rejected, t.remaining - 1)
  else (.skip, t.remaining)

theorem commit_iff (t : Tip) (r : Receipt) (g : Bool) :
    (dispatch t r g).1 = .committed ↔ eligible t r ∧ g = true := by
  by_cases h : eligible t r <;> cases g <;> simp [dispatch,h]

theorem stale (t : Tip) (r : Receipt) (g : Bool) (h : t.stamp ≠ r.stamp) :
    dispatch t r g = (.skip, t.remaining) := by simp [dispatch,eligible,h]

theorem wrong_site (t : Tip) (r : Receipt) (g : Bool) (h : t.site ≠ r.site) :
    dispatch t r g = (.skip, t.remaining) := by simp [dispatch,eligible,h]

theorem exhausted (t : Tip) (r : Receipt) (g : Bool)
    (h : t.remaining = 0 ∨ t.perState = 0) :
    dispatch t r g = (.skip, t.remaining) := by
  rcases h with e | e <;> simp [dispatch,eligible,e]

theorem charged_once (t : Tip) (r : Receipt) (g : Bool) (h : eligible t r) :
    (dispatch t r g).2 + 1 = t.remaining := by
  simp only [dispatch, if_pos h]
  exact Nat.sub_add_cancel h.2.2.2.1

/- A non-decreasing draft has already consumed a trial. A read-only probe
   leaves the SQL and history unchanged. Only the combined edit can commit. -/
structure State where
  tip : Tip
  history : List Nat
  sql : Nat

def retry (s : State) (r : Receipt) (localEdit fresh gate : Bool)
    (next : State) : State × Nat :=
  if localEdit && fresh then
    let result := dispatch s.tip r gate
    (if result.1 == .committed then next else s, result.2)
  else (s, s.tip.remaining)

theorem no_intermediate (s next : State) (r : Receipt) (localEdit fresh gate : Bool) :
    (retry s r localEdit fresh gate next).1 ≠ s →
      localEdit = true ∧ fresh = true ∧ eligible s.tip r ∧ gate = true ∧
      (retry s r localEdit fresh gate next).1 = next := by
  intro h
  cases localEdit <;> cases fresh <;> simp [retry] at h ⊢
  by_cases hc : (dispatch s.tip r gate).1 = .committed
  · obtain ⟨he, hg⟩ := (commit_iff _ _ _).mp hc
    exact ⟨he, hg, fun hn => False.elim (hn hc)⟩
  · simp [hc] at h

theorem failed_gate (s next : State) (r : Receipt) (a b : Bool) :
    (retry s r a b false next).1 = s := by
  cases a <;> cases b <;> simp [retry, commit_iff]

#print axioms no_intermediate
#print axioms failed_gate
#guard dispatch ⟨1,3,1,1⟩ ⟨1,1055,3⟩ false == (.rejected,0)
#guard dispatch ⟨1,3,1,1⟩ ⟨1,1140,3⟩ true == (.skip,1)
#print axioms commit_iff
#print axioms stale
#print axioms wrong_site
#print axioms exhausted
#print axioms charged_once
end GroupContinuation
