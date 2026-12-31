import Std

/-!
Engineering model of the *scheduler* in code/postsqlfix_lastest.

This module complements EngineeringLoop.lean. The static gate, lift transport,
frame and SQL parser are observed at their Python return boundary. Here we
model _record_attempt, _has_budget, _install_commit, the explicit break sites
in repair(), _finish and the execution receipt checked by verified_output.
SQL ids include the initial id 0. The only external effect is the script
of proposal outcomes, in the order they reach repair(). No SQL equivalence
or caller-controlled diagnostic is assumed.

`patched = false` replays the legacy behavior before independent stop causes
and the engine-only edit authorization check. `patched = true` is the
reference policy. The negative cache is modeled separately below because
it also has to inspect the exact candidate text.
-/
set_option autoImplicit false
namespace EngineeringRetry

structure Limits where
  perState : Nat
  total : Nat -- zero encodes None, not an actual zero global cap
  steps : Nat
  deriving Repr, DecidableEq

inductive Feedback where
  | sqlError | rows | empty | unavailable | opaque
  deriving Repr, DecidableEq

def feedback : Nat → Feedback
  | 0 => .sqlError
  | 1 => .rows
  | 2 => .empty
  | 3 => .unavailable
  | _ => .opaque

def Feedback.ok : Feedback → Bool
  | .rows | .empty => true
  | _ => false

/-- The lexical recognizers in repair/feedback.py are boundary observations.
Model the precedence of _SQL_CODE / _SQL over _INFRA after definite transport
errors and malformed executor responses have been excluded. -/
def errorClass (patched definiteFailure sqlDiagnostic transportWord : Bool) : Feedback :=
  if definiteFailure then .unavailable
  else if patched && sqlDiagnostic then .sqlError
  else if transportWord then .unavailable
  else if sqlDiagnostic then .sqlError else .opaque

def initialFeedback (patched : Bool) : Nat → Feedback
  | 0 => errorClass patched false true false
  | 1 => .rows
  | 2 => .empty
  | 3 => errorClass patched true false true
  | 5 => errorClass patched false true true
  | _ => errorClass patched false false false

inductive Kind where
  | auto | dialect | lookup | llm | localRetry
  deriving Repr, DecidableEq

def kind : Nat → Kind
  | 0 => .auto
  | 1 => .dialect
  | 2 => .lookup
  | 4 => .localRetry
  | _ => .llm

inductive Outcome where
  | clean | partialFix | rejected | malformed | abstain | invalidChoice
  | finalPlanRejected | noPlan | interrupted | nonIntegerZero
  deriving Repr, DecidableEq

def outcome : Nat → Outcome
  | 0 => .clean
  | 1 => .partialFix
  | 2 => .rejected
  | 3 => .malformed
  | 4 => .abstain
  | 5 => .invalidChoice
  | 6 => .finalPlanRejected
  | 7 => .noPlan
  | 8 => .interrupted
  | 9 => .nonIntegerZero
  | _ => .malformed

structure Event where
  proposer : Kind
  target : Nat
  result : Outcome
  execution : Feedback
  permitted : Bool -- at startup, whether an engine plan exists, later its exact match
  deriving Repr, DecidableEq

abbrev Input := Nat × Nat × Nat × Nat × Nat

def decode : Input → Event
  | (p,q,r,e,a) => ⟨kind p, q, outcome r, feedback e, a == 1⟩

structure State where
  current : Nat := 0
  seen : List Nat := [0]
  active : Bool := false
  engineOnly : Bool := false
  attempts : Nat := 0
  commits : Nat := 0
  retries : Nat := 0
  receipt : Option Nat := none
  explicit : Option String := none
  deriving Repr, DecidableEq

def start (hasStatic : Bool) (initial : Feedback) : State :=
  {active := hasStatic
   engineOnly := !hasStatic && initial == .sqlError
   explicit := match initial with
     | .rows | .empty => some "skipped"
     | .unavailable => some "unavailable"
     | .opaque => if hasStatic then none else some "unclassified_feedback"
     | .sqlError => none}

def totalHit (l : Limits) (s : State) : Bool := l.total != 0 && l.total ≤ s.attempts
def stateHit (l : Limits) (s : State) : Bool := l.perState ≤ s.retries
def iterationHit (l : Limits) (s : State) : Bool := l.steps ≤ s.commits

def enabled (l : Limits) (s : State) : Bool :=
  s.explicit.isNone && s.receipt.isNone && (s.active || s.engineOnly) &&
  !totalHit l s && !stateHit l s && !iterationHit l s

/-- The positive static path already includes the nonempty-plan and
strict descent checks. Neither of these authorizes V = ∅ → ∅. -/
def accepted (patched : Bool) (s : State) (e : Event) : Bool :=
  !s.seen.contains e.target &&
  match e.result with
  | .partialFix => s.active
  | .clean =>
    e.execution.ok && (s.active ||
      (s.engineOnly && s.commits == 0 && (!patched || e.permitted)))
  | _ => false

def rejectCause (patched : Bool) (e : Event) : Option String :=
  match e.result with
  | .abstain => if e.proposer == .localRetry then none else some "abstained"
  | .invalidChoice => some "invalid_choice"
  | .nonIntegerZero =>
    if patched then some "invalid_choice"
    else if e.proposer == .localRetry then none else some "abstained"
  | .finalPlanRejected =>
    if e.proposer == .localRetry then none else some "plans_exhausted"
  | _ => none

/-- Every proposal including malformed replies consumes a slot. A failed
deterministic edit counts even if the next call in the same state is a model.
Local NONE falls back to the full-query proposer. Main lookup NONE stops. -/
def charge (patched : Bool) (s : State) (e : Event) : State :=
  if accepted patched s e then
    let partialStep := e.result == .partialFix
    {s with current := e.target, seen := e.target :: s.seen,
            attempts := s.attempts + 1, commits := s.commits + 1, retries := 0,
            active := partialStep, engineOnly := false,
            receipt := if partialStep then none else some e.target}
  else
    {s with attempts := s.attempts + 1, retries := s.retries + 1,
            explicit := rejectCause patched e}

def step (patched : Bool) (l : Limits) (s : State) (e : Event) : State :=
  if enabled l s then
    match e.result with
    | .noPlan => {s with explicit := some "no_authorized_plan"}
    | .interrupted => {s with explicit := some "unavailable"}
    | _ => charge patched s e
  else s

def run (patched : Bool) (l : Limits) (hasStatic : Bool) (initial : Feedback)
    (events : List Event) : State :=
  let s := start hasStatic initial
  -- For a failing, statically clean base the observer computes whether an
  -- engine plan exists before requesting any proposal. The first event is
  -- the direct deterministic proposal if such a plan exists.
  if patched && s.engineOnly && !(events.head?.any (·.permitted)) then
    {s with explicit := some "no_authorized_plan"}
  else events.foldl (step patched l) s

def cap (l : Limits) (s : State) : Option String :=
  if totalHit l s then some "k_max"
  else if stateHit l s then some "state_limit"
  else if iterationHit l s then some "iteration_limit"
  else none

def publish (s : State) : Nat :=
  if !s.active && s.receipt == some s.current then s.current else 0

/-- With no explicit stop, the cap that prevented another proposal is
the reason. At a simultaneous stop and cap the flags remain observable. -/
def finish (patched : Bool) (l : Limits) (s : State) : String :=
  if publish s != 0 then "success"
  else if patched then s.explicit.getD ((cap l s).getD "stalled")
  else (cap l s).getD (s.explicit.getD "stalled")

/-- Wire adapter. Each event is (kind,target,check,feedback,enginePermit).
Kinds 0..4 are auto, dialect, lookup, llm, localRetry.
Checks 0..9 are clean, partial, rejected, malformed, NONE, invalid choice,
last plan rejected, no authorized plan, interrupted between proposals,
and a non-integer value comparing equal to zero (False or 0.0).
Feedback 0..4 denotes SQL error, rows, empty, unavailable and opaque.
Initial code 5 is a concrete SQL diagnostic containing a timeout-like name.
The final three bits encode global, per-state, and iteration limits. -/
def summary (patched : Bool) (k total steps : Nat) (hasStatic : Bool) (initial : Nat)
    (events : List Input) : String :=
  let l := Limits.mk k total steps
  let s := run patched l hasStatic (initialFeedback patched initial) (events.map decode)
  let raw := [s.attempts, s.commits, s.retries, publish s,
              (totalHit l s).toNat, (stateHit l s).toNat, (iterationHit l s).toNat]
  String.intercalate " " (finish patched l s :: raw.map toString)

/-! Executable regressions. The same model is used for legacy and checked traces. -/

theorem stopCollision :
    summary false 1 0 5 true 0 [(3,1,4,0,0)] = "state_limit 1 0 1 0 0 1 0" ∧
    summary true 1 0 5 true 0 [(3,1,4,0,0)] = "abstained 1 0 1 0 0 1 0" ∧
    summary true 1 1 5 true 0 [(2,1,4,0,0)] = "abstained 1 0 1 0 1 1 0" := by
  decide

/-- An engine code and a successfully executed candidate did not suffice
to justify changing NOT_A_FUNCTION(t.a) into a literal. -/
theorem engineWithoutPlan :
    summary false 1 0 5 false 0 [(3,1,0,1,0)] = "success 1 1 0 1 0 0 0" ∧
    summary true 1 0 5 false 0 [(3,1,0,1,0)] = "no_authorized_plan 0 0 0 0 0 0 0" := by
  decide

#guard summary true 1 0 5 false 0 [(3,1,0,1,1)] == "success 1 1 0 1 0 0 0"
#guard summary true 2 0 5 true 1 [(3,1,0,1,1)] == "skipped 0 0 0 0 0 0 0"
#guard summary true 2 0 5 true 2 [(3,1,0,1,1)] == "skipped 0 0 0 0 0 0 0"
#guard summary true 2 0 5 true 3 [(0,1,1,1,1)] == "unavailable 0 0 0 0 0 0 0"
#guard summary true 2 0 5 false 4 [(0,1,0,1,1)] == "unclassified_feedback 0 0 0 0 0 0 0"
#guard summary true 2 0 1 true 0 [(0,1,1,0,0),(3,2,0,1,1)] == "iteration_limit 1 1 0 0 0 0 1"
#guard summary true 2 2 5 true 0 [(0,1,2,1,0),(1,2,1,0,0)] == "k_max 2 1 0 0 1 0 0"
#guard summary true 2 0 5 true 0 [(0,1,2,1,0),(1,2,1,0,0),(3,3,0,2,0)] == "success 3 2 0 3 0 0 0"
#guard summary true 3 0 5 true 0 [(3,1,3,0,0),(4,2,4,0,0),(3,1,0,1,0)] == "success 3 1 0 1 0 0 0"
#guard summary true 3 0 5 true 0 [(3,1,3,0,0),(4,2,6,0,0),(3,1,0,1,0)] == "success 3 1 0 1 0 0 0"
#guard summary true 3 0 5 true 0 [(2,1,6,0,0),(2,2,0,1,0)] == "plans_exhausted 1 0 1 0 0 0 0"
#guard summary true 2 0 5 true 0 [(3,1,0,3,0),(3,1,0,1,0)] == "success 2 1 0 1 0 0 0"
#guard summary true 2 0 5 true 0 [(3,1,1,0,0),(3,2,8,3,0)] == "unavailable 1 1 0 0 0 0 0"
#guard summary true 2 0 5 true 0 [(1,1,7,0,0)] == "no_authorized_plan 0 0 0 0 0 0 0"

theorem malformedChoice :
    summary false 2 0 5 true 0 [(2,1,9,0,0)] = "abstained 1 0 1 0 0 0 0" ∧
    summary true 2 0 5 true 0 [(2,1,9,0,0)] = "invalid_choice 1 0 1 0 0 0 0" ∧
    summary false 3 0 5 true 0 [(3,1,2,0,0),(4,2,9,0,0),(3,3,0,1,0)] = "success 3 1 0 3 0 0 0" ∧
    summary true 3 0 5 true 0 [(3,1,2,0,0),(4,2,9,0,0),(3,3,0,1,0)] =
      "invalid_choice 2 0 2 0 0 0 0" := by
  decide

theorem diagnosticPriority :
    summary false 2 0 5 true 5 [(3,1,0,1,0)] = "unavailable 0 0 0 0 0 0 0" ∧
    summary true 2 0 5 true 5 [(3,1,0,1,0)] = "success 1 1 0 1 0 0 0" := by
  decide

theorem definiteFailureStops (patched sqlDiagnostic transportWord : Bool) :
    errorClass patched true sqlDiagnostic transportWord = .unavailable := rfl

theorem concreteDiagnostic (transportWord : Bool) :
    errorClass true false true transportWord = .sqlError := rfl

/-! The negative cache is separate from accepted-state cycle detection.
These inputs represent a fixed rejection source, structure-check mode and
validator. A prescribed edit is checked against exact SQL, while the old
negative cache key only retained the normalized token stream. -/
structure Draft where
  tokenId : Nat
  textId : Nat
  deriving Repr, DecidableEq

def negativeHit (patched exactCheck : Bool) (rejected next : Draft) : Bool :=
  if patched && exactCheck then rejected.textId == next.textId
  else rejected.tokenId == next.tokenId

def exactAccepted (patched : Bool) (required : Nat) (rejected next : Draft) : Bool :=
  !negativeHit patched true rejected next && next.textId == required

/-- Both inputs have the same tokens. One contains extra spaces before
ROW_NUMBER(). Only the exact prescribed edit should be accepted. -/
theorem negativeCollision :
    exactAccepted false 2 ⟨4,1⟩ ⟨4,2⟩ = false ∧
    exactAccepted true 2 ⟨4,1⟩ ⟨4,2⟩ = true := by
  decide

theorem exactRetry (required : Nat) (rejected next : Draft)
    (h : rejected.textId ≠ required) (h' : next.textId = required) :
    exactAccepted true required rejected next = true := by
  simp [exactAccepted, negativeHit, h', h]

theorem preservesExplicit (l : Limits) (s : State) (reason : String)
    (hr : s.explicit = some reason) (hs : publish s = 0) :
    finish true l s = reason := by
  simp [finish, hr, hs]

theorem noEnginePermission (s : State) (e : Event)
    (hv : s.active = false) (hp : e.permitted = false) :
    accepted true s e = false := by
  cases h : e.result <;> simp [accepted, h, hv, hp]

theorem failedCharge (patched : Bool) (s : State) (e : Event)
    (hr : accepted patched s e = false) :
    let t := charge patched s e
    t.current = s.current ∧ t.seen = s.seen ∧ t.commits = s.commits ∧
      t.receipt = s.receipt ∧ t.retries = s.retries + 1 ∧ t.attempts = s.attempts + 1 := by
  simp [charge, hr]

theorem committedCharge (patched : Bool) (s : State) (e : Event)
    (ha : accepted patched s e = true) :
    let t := charge patched s e
    t.current = e.target ∧ t.commits = s.commits + 1 ∧ t.retries = 0 ∧
      t.attempts = s.attempts + 1 := by
  simp [charge, ha]

/-- Conjunction of three independent caps. An optional zero-encoded global
cap cannot disable the state cap or the accepted-state cap. -/
def Within (l : Limits) (s : State) : Prop :=
  (l.total ≠ 0 → s.attempts ≤ l.total) ∧ s.retries ≤ l.perState ∧ s.commits ≤ l.steps

theorem canCharge {l : Limits} {s : State} (he : enabled l s = true) :
    (l.total ≠ 0 → s.attempts < l.total) ∧ s.retries < l.perState ∧ s.commits < l.steps := by
  simp only [enabled, totalHit, stateHit, iterationHit, Bool.and_eq_true, Bool.not_eq_true',
             Bool.and_eq_false_imp, bne_iff_ne, decide_eq_false_iff_not] at he
  omega

theorem stepWithin {l : Limits} {s : State} (h : Within l s) (patched : Bool) (e : Event) :
    Within l (step patched l s e) := by
  by_cases he : enabled l s = true
  · have hq := canCharge he
    have hc : Within l (charge patched s e) := by
      unfold charge
      split <;> simp only [Within] <;> omega
    cases ho : e.result <;> simp only [step, he, if_true, ho] <;> first | exact hc | exact h
  · simp [step, he, h]

theorem runWithin (patched : Bool) (l : Limits) (hasStatic : Bool) (initial : Feedback)
    (events : List Event) : Within l (run patched l hasStatic initial events) := by
  have hf : ∀ (es : List Event) (s : State), Within l s → Within l (es.foldl (step patched l) s) := by
    intro es
    induction es with
    | nil => intro s h; exact h
    | cons e es ih =>
      intro s h
      exact ih _ (stepWithin h patched e)
  simp only [run]
  split
  · simp [Within,start]
  · exact hf events _ (by simp [Within,start])

end EngineeringRetry
