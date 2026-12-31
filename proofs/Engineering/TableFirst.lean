import EngineeringRetry
import MissingTableMenu

/- Only a local menu can move ahead of the free draft. Keep any earlier
   authorized queue. All proposals use the existing charged transition.
   The comparison is conditional on replaying the same event sequence.
   It does not equate outputs of two calls to a stochastic model. -/
namespace TableFirst
open EngineeringRetry
set_option autoImplicit false

def first (prior : List String) (candidates : List String)
    (reject : String → Option String) : List String :=
  if prior.isEmpty then MissingTableMenu.screen candidates reject else prior

theorem priority (p q : List String) (f : String → Option String) (h : p ≠ []) :
    first p q f = p := by simp [first, h]

theorem submitted (q : List String) (f : String → Option String) (i : Nat) (sql : String)
    (h : MissingTableMenu.submit (first [] q f) i = some sql) :
    sql ∈ q ∧ f sql = none :=
  MissingTableMenu.selectedFresh q f i sql h

/-- Same SQL, seen set, verification outcomes and receipts. Only the counters differ. -/
def pad (n k : Nat) (s : State) : State :=
  {s with attempts := s.attempts+n, retries := s.retries+k}

theorem earlier (l : Limits) (n k : Nat) (s : State)
    (late : enabled l (pad n k s) = true) :
    enabled l s = true := by
  simp [enabled, pad, stateHit, totalHit, iterationHit] at late ⊢
  grind

def oversize : Event := ⟨.llm,0,.malformed,.opaque,false⟩

theorem missed (l : Limits) (s : State) (h : enabled l s = true) :
    step true l s oversize = pad 1 1 s := by
  simp [step, h, oversize, charge, accepted, rejectCause, pad]
  simp [enabled] at h
  exact h.1.1.1.1.1.symm

theorem missedPrefix (l : Limits) (s : State) (n : Nat) (h : enabled l (pad n n s) = true) :
    (List.replicate n oversize).foldl (step true l) s = pad n n s := by
  induction n with
  | zero => simp [pad]
  | succ n ih =>
    have eq : pad (n+1) (n+1) s = pad 1 1 (pad n n s) := by simp [pad,Nat.add_assoc]
    rw [eq] at h ⊢
    have h' := earlier _ _ _ _ h
    rw [List.replicate_succ',List.foldl_append,ih h']
    exact missed l _ h'

theorem sameDecision (e : Event) (s : State) (n k : Nat) :
    accepted true (pad n k s) e = accepted true s e := rfl

theorem sameOutput (s : State) (n k : Nat) :
    publish (pad n k s) = publish s := rfl

theorem charged (e : Event) (s : State) (n k : Nat) :
    charge true (pad n k s) e =
    pad n (if accepted true s e then 0 else k) (charge true s e) := by
  unfold charge
  rw [sameDecision]
  split <;> simp [pad,Nat.add_right_comm]

/-- The late scheduler may exhaust its budget first. While it can act,
    the early one can take any of the very same checked events. -/
theorem simulation (l : Limits) (s : State) (e : Event) (n k : Nat)
    (late : enabled l (pad n k s) = true) :
    ∃ k' ≤ k, step true l (pad n k s) e = pad n k' (step true l s e) := by
  have ok := earlier l n k s late
  simp only [step, late, ok, if_true]
  cases r : e.result with
  | noPlan | interrupted => exact ⟨k,Nat.le_refl _,rfl⟩
  | _ =>
    refine ⟨_,?_,charged e s n k⟩
    split <;> omega

#guard summary true 5 0 5 true 0 [(4,1,4,0,0),(3,2,0,1,0)] == "success 2 1 0 2 0 0 0"
#guard summary true 1 0 5 true 0 [(4,1,4,0,0),(3,2,0,1,0)] == "state_limit 1 0 1 0 0 1 0"
#guard summary true 5 0 5 true 0 [(4,1,0,3,0)] == "stalled 1 0 1 0 0 0 0"

#print axioms priority
#print axioms submitted
#print axioms earlier
#print axioms missed
#print axioms missedPrefix
#print axioms sameDecision
#print axioms sameOutput
#print axioms charged
#print axioms simulation
end TableFirst
