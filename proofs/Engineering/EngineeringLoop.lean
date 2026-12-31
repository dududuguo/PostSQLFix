import PostSQLFix.Kernel

/-!
Executable adapter for the repair loop in repair/repair_orchestrator.py.

SQL identifiers below denote interned query states after token normalization.
Diagnostic identities are canonicalized before the adapter runs, including
any checked scope transport. The observer supplies analyzer, frame and engine
outcomes. A proposal cannot choose those outcomes in the deployed loop.
The caller supplies a fixed schema and database snapshot for one session.

The frozen gate controls every nonempty static state. An initially empty
state has a separate one-shot repair path only for an observed SQL error.
Infrastructure errors and missing feedback never authorize that path.
Both rows and empty results are successful engine observations. Partial
progress stays internal until the exact current SQL passes execution.
-/
set_option autoImplicit false
namespace EngineeringLoop

abbrev Snapshot := PostSQLFix.State Nat Nat

structure Limits where
  perState : Nat
  total : Nat
  steps : Nat
  deriving Repr, DecidableEq

inductive Feedback where
  | sqlError | rows | empty | unavailable
  deriving Repr, DecidableEq

def Feedback.ok : Feedback → Bool
  | .rows | .empty => true
  | _ => false

inductive Check where
  | checked | malformed | analysisFailure | noPlan | abstain
  deriving Repr, DecidableEq

structure Observation where
  source : Nat
  target : Nat
  active : Finset Nat
  check : Check
  feedback : Feedback
  deriving DecidableEq

structure Session where
  state : Snapshot
  seen : Finset Nat
  attempts : Nat
  commits : Nat
  retries : Nat
  executionOnly : Bool
  halted : Bool
  receipt : Option Nat
  deriving DecidableEq

def start (v : Finset Nat) (initial : Feedback) : Session :=
  ⟨⟨0,v,∅⟩,{0},0,0,0,decide (v = ∅ ∧ initial = .sqlError),initial != .sqlError,none⟩

def enabled (b : Limits) (s : Session) : Bool :=
  !s.halted && s.receipt.isNone && (s.state.V != ∅ || s.executionOnly) &&
    s.attempts < b.total && s.commits < b.steps && s.retries < b.perState

/-- The singleton operator represents an externally checked nonempty plan.
The executable gate still checks progress, history, plan and computes the
exact next state. This view is local to one candidate observation. -/
def view (o : Observation) : PostSQLFix.Env Nat Nat Unit Unit where
  analyze q := if q = o.target ∧ o.check ≠ .analysisFailure then some o.active else none
  candidateOps _ := {()}
  enumerate _ _ _ := [{()}]
  planCheck _ _ _ := decide (o.check = .checked)

def staticDecision (s : Session) (o : Observation) : PostSQLFix.Decision Nat Nat Unit :=
  PostSQLFix.gate (view o) s.state
    (if o.check = .malformed ∨ o.check = .abstain then .invalid else .candidate o.target ())

/-- The extra engine-only branch never retires a static key. -/
def propose (s : Session) (o : Observation) : Option Snapshot :=
  if o.source ≠ s.state.q ∨ o.target ∈ s.seen then none
  else if o.active = ∅ ∧ o.feedback.ok = false then none
  else if s.state.V = ∅ then
    if s.executionOnly ∧ s.commits = 0 ∧ o.active = ∅ ∧ o.check = .checked then
      some ⟨o.target,∅,s.state.H⟩
    else none
  else
    match staticDecision s o with
    | .accept _ t => some t
    | .reject _ => none

def reject (s : Session) (o : Observation) : Session :=
  {s with attempts := s.attempts+1, retries := s.retries+1,
          halted := s.halted || decide (o.check = .abstain)}

def commit (s : Session) (t : Snapshot) : Session :=
  {s with state := t, seen := insert t.q s.seen,
          attempts := s.attempts+1, commits := s.commits+1, retries := 0,
          executionOnly := false, receipt := if t.V = ∅ then some t.q else none}

def step (b : Limits) (s : Session) (o : Observation) : Session :=
  if enabled b s then
    match propose s o with
    | some t => commit s t
    | none => reject s o
  else s

def play (b : Limits) (s : Session) (os : List Observation) : Session :=
  os.foldl (step b) s

def publish (s : Session) : Nat :=
  if s.state.V = ∅ ∧ s.receipt = some s.state.q then s.state.q else 0

/-! Wire adapter for independent differential tests. Masks are eight bits;
the Session semantics above work over arbitrary finite sets. An input with
nonzero initial mask models a confirmed failing SQL. At mask zero, only an
explicit execution failure enters the extra engine-backed branch. -/
abbrev Input := Nat × Nat × Nat × Nat × Nat

def decodeMask (n : Nat) : Finset Nat :=
  ((List.range 8).filter n.testBit).toFinset

def encodeMask (v : Finset Nat) : Nat :=
  (List.range 8).foldl (fun acc i => if i ∈ v then acc + 2^i else acc) 0

def decode : Input → Observation
  | (src,dst,v,tag,status) =>
    ⟨src, dst, decodeMask v,
     match tag with
     | 0 => .checked
     | 2 => .analysisFailure
     | 3 => .noPlan
     | 4 => .abstain
     | _ => .malformed,
     match status with
     | 0 => .sqlError
     | 1 => .rows
     | 2 => .empty
     | _ => .unavailable⟩

def run (k total steps initialV : Nat) (engineOnly : Bool) (replies : List Input) : Session :=
  play ⟨k,total,steps⟩
    (start (decodeMask initialV) (if initialV != 0 || engineOnly then .sqlError else .unavailable))
    (replies.map decode)

/-- Wire fields: current SQL, V, H, attempts, commits, current retry count,
published SQL. The original SQL always has id 0. -/
def summary (k total steps initialV : Nat) (engineOnly : Bool) (replies : List Input) : String :=
  if initialV ≥ 256 ∨ replies.any (fun r => r.2.2.1 ≥ 256) then "invalid_mask"
  else
    let s := run k total steps initialV engineOnly replies
    String.intercalate " " ([s.state.q, encodeMask s.state.V, encodeMask s.state.H,
      s.attempts, s.commits, s.retries, publish s].map toString)

#guard summary 5 10 1 3 false [(0,1,2,0,0),(1,2,0,0,1)] == "1 2 1 1 1 0 0"
#guard summary 5 10 2 3 false [(0,1,2,0,0),(1,2,0,0,1)] == "2 0 3 2 2 0 2"
#guard summary 5 10 2 0 false [(0,1,0,0,1)] == "0 0 0 0 0 0 0"
#guard summary 5 10 2 0 true [(0,1,0,0,3),(0,1,0,0,2)] == "1 0 0 2 1 0 1"
#guard summary 5 10 2 0 true [(0,1,1,0,1),(0,2,0,0,0)] == "0 0 0 2 0 2 0"
#guard summary 2 10 3 7 false [(0,1,6,0,0),(1,2,1,0,1),(1,3,0,0,3),(1,3,0,0,1)]
  == "1 6 1 3 1 2 0"
#guard summary 2 10 3 7 false [(0,1,6,0,0),(1,2,8,0,0),(2,3,0,0,2)]
  == "3 0 15 3 3 0 3"
#guard summary 5 2 5 3 false [(0,1,2,0,0),(1,0,0,0,1),(1,2,0,0,1)]
  == "1 2 1 2 1 1 0"
#guard summary 5 10 5 1 false [(0,1,0,4,1),(0,2,0,0,1)] == "0 1 0 1 0 1 0"
#guard summary 5 10 5 1 false [(0,1,0,1,1),(0,1,0,2,1),(0,1,0,3,1),(4,1,0,0,1),(0,1,0,0,1)]
  == "1 0 1 5 1 0 1"
#guard summary 5 10 5 256 false [] == "invalid_mask"

theorem staticExact {s : Session} {o : Observation} {L : Finset Unit} {t : Snapshot}
    (h : staticDecision s o = .accept L t) :
    o.check = .checked ∧ t.q = o.target ∧ t.V = o.active ∧
    t.H = s.state.H ∪ (s.state.V \ t.V) ∧ t.V.card < s.state.V.card ∧
    Disjoint t.V s.state.H := by
  cases hc : o.check <;> simp [staticDecision, PostSQLFix.gate, view, hc, List.find?] at h
  · split_ifs at h with hlt hd
    cases h
    exact ⟨rfl,rfl,rfl,rfl,Nat.lt_of_not_ge hlt,Finset.disjoint_iff_inter_eq_empty.mpr hd⟩
  · split_ifs at h

/-- The exact one-step contract is stated without the adapter's branching
order. A smaller nonempty set of fresh violations remains admissible.
The external frame witness and successful terminal observation are separate. -/
def Permitted (s : Session) (o : Observation) (t : Snapshot) : Prop :=
  o.source = s.state.q ∧ o.target ∉ s.seen ∧ o.check = .checked ∧
  t.q = o.target ∧ t.V = o.active ∧
  t.H = s.state.H ∪ (s.state.V \ t.V) ∧ Disjoint t.V s.state.H ∧
  (t.V = ∅ → o.feedback.ok = true) ∧
  (t.V.card < s.state.V.card ∨
    (s.executionOnly = true ∧ s.commits = 0 ∧ s.state.V = ∅ ∧ t.V = ∅))

/-- Every candidate admitted by the adapter has an exact source, a fresh
target, executable evidence when clean, and the ordinary gate effect or
the special initial execution-only effect. -/
theorem proposalSound {s : Session} {o : Observation} {t : Snapshot}
    (h : propose s o = some t) : Permitted s o t := by
  unfold propose at h
  split at h
  · contradiction
  rename_i fresh
  simp only [not_or, ne_eq, not_not] at fresh
  split at h
  · contradiction
  rename_i hengine
  split at h
  · rename_i hv
    split at h
    · rename_i hdr
      cases h
      obtain ⟨hex,hc,hw,hcheck⟩ := hdr
      exact ⟨fresh.1,fresh.2,hcheck,rfl,hw.symm,by simp [hv],by simp,
        fun _ => Bool.eq_true_of_not_eq_false (fun he => hengine ⟨hw,he⟩),
        Or.inr ⟨hex,hc,hv,rfl⟩⟩
    · contradiction
  · split at h
    · rename_i L t' hstatic
      cases h
      obtain ⟨hc,hq,hw,hh,hlt,hd⟩ := staticExact hstatic
      exact ⟨fresh.1,fresh.2,hc,hq,hw,hh,hd,
        fun hv => Bool.eq_true_of_not_eq_false (fun he => hengine ⟨hw.symm.trans hv,he⟩),
        Or.inl hlt⟩
    · contradiction

theorem proposalIff (s : Session) (o : Observation) (t : Snapshot) :
    propose s o = some t ↔ Permitted s o t := by
  refine ⟨proposalSound, ?_⟩
  rintro ⟨hsrc,hfresh,hcheck,hq,hv,hh,hd,hengine,hdelta⟩
  have hfailed : ¬(o.active = ∅ ∧ o.feedback.ok = false) := by
    rintro ⟨hw,hfail⟩
    have := hengine (hv.trans hw)
    simp [this] at hfail
  have shape : t = ⟨o.target,o.active,s.state.H ∪ (s.state.V \ o.active)⟩ := by
    cases t
    simp_all only
  unfold propose
  rw [if_neg (by simp [hsrc,hfresh]),if_neg hfailed]
  rcases hdelta with hlt | ⟨hinit,hzero,hempty,hclean⟩
  · have hactive : s.state.V ≠ ∅ := by
      intro he
      simp [he] at hlt
    have hp : ¬s.state.V.card ≤ o.active.card := by rw [←hv]; exact Nat.not_le.mpr hlt
    have hd' : o.active ∩ s.state.H = ∅ := by
      rw [←hv, ← Finset.disjoint_iff_inter_eq_empty]
      exact hd
    rw [if_neg hactive]
    simp [staticDecision,PostSQLFix.gate,view,hcheck,hp,hd',shape]
  · have hw := hv.symm.trans hclean
    simp [hinit,hzero,hempty,hw,hcheck,shape]

/-- The event budget is checked before any attempt. This characterizes the
actual advancing transition, including every counter and the saved receipt. -/
theorem commitIff (b : Limits) (s : Session) (o : Observation) (t : Snapshot) :
    step b s o = commit s t ↔ enabled b s = true ∧ Permitted s o t := by
  rw [← proposalIff]
  cases he : enabled b s with
  | false =>
    simp only [step,he]
    constructor
    · intro eq
      have h := congrArg Session.commits eq
      simp [commit] at h
    · simp
  | true =>
    cases hp : propose s o with
    | none =>
      simp only [step,he,hp]
      constructor
      · intro eq
        have h := congrArg Session.commits eq
        simp [commit,reject] at h
      · simp
    | some t' =>
      constructor
      · intro eq
        have h := congrArg Session.state eq
        simp [step,he,hp,commit] at h
        exact ⟨rfl,congrArg some h⟩
      · rintro ⟨_,ht⟩
        cases ht
        simp [step,he,hp]

/-- Remaining credits count static violations or the single initial
execution-only state. A nonempty static state never gains an extra credit. -/
def remaining (s : Session) : Nat := s.state.V.card + s.executionOnly.toNat

structure Valid (b : Limits) (credits : Nat) (s : Session) : Prop where
  globalCap : s.attempts ≤ b.total
  stateCap : s.retries ≤ b.perState
  stepCap : s.commits ≤ b.steps
  retired : Disjoint s.state.V s.state.H
  currentSeen : s.state.q ∈ s.seen
  originalSeen : 0 ∈ s.seen
  progress : s.commits + remaining s ≤ credits
  charged : s.attempts ≤ b.perState * s.commits + s.retries
  paidCommits : s.commits ≤ s.attempts
  retryActive : 0 < s.retries → 0 < remaining s

theorem initialValid (b : Limits) (v : Finset Nat) (f : Feedback) :
    Valid b (remaining (start v f)) (start v f) := by
  constructor <;> simp [start]

theorem stepValid {b : Limits} {n : Nat} {s : Session} (h : Valid b n s)
    (o : Observation) : Valid b n (step b s o) := by
  unfold step
  split
  · rename_i he
    simp only [enabled, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne,
      decide_eq_true_eq] at he
    obtain ⟨⟨⟨⟨_,hopen⟩,hglobal⟩,hsteps⟩,hstate⟩ := he
    have hp : 0 < remaining s := by
      unfold remaining
      rcases hopen with hv | hex
      · have := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hv)
        omega
      · simp [hex]
    have ha := h.charged
    have hc := h.paidCommits
    split
    · rename_i t ht
      obtain ⟨_,_,_,_,_,hh,hd,_,dec⟩ := proposalSound ht
      have hdec : t.V.card < remaining s := by
        rcases dec with hdec | ⟨he',_,_,hv⟩
        · unfold remaining
          omega
        · simp [remaining,he',hv]
      refine ⟨hglobal,Nat.zero_le _,hsteps,?_,?_,?_,?_,?_,?_,?_⟩
      · simp only [commit, hh, Finset.disjoint_union_right]
        exact ⟨hd,Finset.disjoint_sdiff⟩
      · simp [commit]
      · exact Finset.mem_insert_of_mem h.originalSeen
      · have hlim := h.progress
        simp only [commit,remaining,Bool.toNat_false,Nat.add_zero]
        omega
      · simp only [commit, Nat.mul_succ, Nat.add_zero]
        omega
      · exact Nat.succ_le_succ hc
      · simp [commit]
    · refine ⟨hglobal,hstate,h.stepCap,h.retired,h.currentSeen,h.originalSeen,?_,?_,?_,?_⟩
      · exact h.progress
      · simp only [reject]
        omega
      · exact Nat.le_succ_of_le hc
      · exact fun _ => hp
  · exact h

theorem playValid {b : Limits} {n : Nat} {s : Session} (h : Valid b n s)
    (os : List Observation) : Valid b n (play b s os) := by
  induction os generalizing s with
  | nil => exact h
  | cons o os ih => exact ih (stepValid h o)

theorem bounds (b : Limits) (v : Finset Nat) (f : Feedback) (os : List Observation) :
    let s := play b (start v f) os
    s.attempts ≤ b.total ∧ s.commits ≤ b.steps ∧
    s.attempts ≤ b.perState * remaining (start v f) ∧
    s.commits + remaining s ≤ remaining (start v f) ∧ Disjoint s.state.V s.state.H := by
  have h := playValid (initialValid b v f) os
  refine ⟨h.globalCap,h.stepCap,?_,h.progress,h.retired⟩
  have ha := h.charged
  have hc := h.progress
  by_cases hj : 0 < (play b (start v f) os).retries
  · have hr := h.retryActive hj
    have hmul := Nat.mul_le_mul_left b.perState
      (show (play b (start v f) os).commits + 1 ≤ remaining (start v f) by omega)
    rw [Nat.mul_succ] at hmul
    have := h.stateCap
    omega
  · have := Nat.mul_le_mul_left b.perState
      (show (play b (start v f) os).commits ≤ remaining (start v f) by omega)
    omega

/-- Rejecting an enabled proposal charges exactly one slot without granting
new permissions, changing the committed SQL, or minting an execution receipt. -/
theorem rejected {b : Limits} {s : Session} {o : Observation} (he : enabled b s = true)
    (hr : propose s o = none) :
    let u := step b s o
    u.state = s.state ∧ u.seen = s.seen ∧ u.receipt = s.receipt ∧
    u.executionOnly = s.executionOnly ∧ u.commits = s.commits ∧
    u.attempts = s.attempts + 1 ∧ u.retries = s.retries + 1 := by
  simp [step,he,hr,reject]

theorem disabled {b : Limits} {s : Session} (h : enabled b s = false)
    (os : List Observation) : play b s os = s := by
  induction os with
  | nil => rfl
  | cons o os ih => simp [play,step,h] at ih ⊢; exact ih

theorem cleanTerminal (b : Limits) (s : Session) (hv : s.state.V = ∅)
    (he : s.executionOnly = false) (os : List Observation) : play b s os = s := by
  apply disabled
  simp [enabled,hv,he]

theorem historyMonotone (b : Limits) (s : Session) (os : List Observation) :
    s.state.H ⊆ (play b s os).state.H := by
  induction os generalizing s with
  | nil => exact Finset.Subset.refl _
  | cons o os ih =>
    have h : s.state.H ⊆ (step b s o).state.H := by
      unfold step
      split
      · split
        · rename_i t ht
          obtain ⟨_,_,_,_,_,hh,_⟩ := proposalSound ht
          simp only [commit,hh]
          exact Finset.subset_union_left
        · exact Finset.Subset.refl _
      · exact Finset.Subset.refl _
    exact Finset.Subset.trans h (ih (step b s o))

theorem noRegression {b : Limits} {n : Nat} {s : Session} (h : Valid b n s)
    (os : List Observation) : Disjoint (play b s os).state.V s.state.H := by
  exact Disjoint.mono_right (historyMonotone b s os) (playValid h os).retired

theorem publishedOrOriginal (b : Limits) (v : Finset Nat) (f : Feedback)
    (os : List Observation) :
    let s := play b (start v f) os
    publish s = 0 ∨
      (publish s = s.state.q ∧ s.state.V = ∅ ∧
       ∃ o ∈ os, o.target = publish s ∧ o.active = ∅ ∧ o.check = .checked ∧
         o.feedback.ok = true) := by
  have cert : ∀ (xs : List Observation) (x : Session),
      x.receipt = none →
      let s := play b x xs
      s.receipt = none ∨
        (s.receipt = some s.state.q ∧ s.state.V = ∅ ∧
         ∃ o ∈ xs, o.target = s.state.q ∧ o.active = ∅ ∧ o.check = .checked ∧
           o.feedback.ok = true) := by
    intro xs
    induction xs with
    | nil => intro x hx; exact Or.inl hx
    | cons o xs ih =>
      intro x hx
      by_cases empty : (step b x o).receipt = none
      · rcases ih (step b x o) empty with hn | ⟨ha,hv,u,hu,he⟩
        · exact Or.inl hn
        · exact Or.inr ⟨ha,hv,u,List.mem_cons_of_mem _ hu,he⟩
      · have accepted : ∃ t, step b x o = commit x t ∧ propose x o = some t ∧ t.V = ∅ := by
          cases he : enabled b x with
          | false => simp [step,he,hx] at empty
          | true =>
            cases ht : propose x o with
            | none => simp [step,he,ht,reject,hx] at empty
            | some t =>
              exact ⟨t,by simp [step,he,ht],rfl,by simpa [step,he,ht,commit] using empty⟩
        obtain ⟨t,hstep,ht,hv⟩ := accepted
        obtain ⟨_,_,hc,hq,hw,_,_,hex,_⟩ := proposalSound ht
        change (play b (step b x o) xs).receipt = none ∨ _
        right
        change (play b (step b x o) xs).receipt = _ ∧ _
        have finished : play b x (o :: xs) = commit x t := by
          change play b (step b x o) xs = _
          rw [hstep, cleanTerminal b _ hv rfl]
        simp only [show play b (step b x o) xs = commit x t from finished,finished]
        exact ⟨by simp [commit,hv],hv,o,List.mem_cons_self,hq.symm,hw.symm.trans hv,hc,hex hv⟩
  rcases cert os (start v f) rfl with hn | ⟨hr,hv,ho⟩
  · left
    simp [publish,hn]
  · right
    simp only [publish,hr,hv, and_self,if_true]
    exact ⟨trivial,trivial,ho⟩

/-- For this engine-backed adapter a non-error input is never submitted to
the proposer, even if a static checker emits a false positive. -/
theorem bypass (b : Limits) (v : Finset Nat) (f : Feedback)
    (h : f ≠ .sqlError) (os : List Observation) :
    play b (start v f) os = start v f := by
  apply disabled
  simp [enabled,start,h]

/-- A retry after a transient failure does not inherit a negative cache
entry. Only committed SQL identifiers are added to `seen`. -/
theorem retrySameTarget {b : Limits} {s : Session} {o : Observation}
    (he : enabled b s = true) (hr : propose s o = none)
    (u : Observation) : propose (step b s o) u = propose s u := by
  simp [step,he,hr]
  rfl

/-- This is a property of the gate with distinct source and target ids.
Replaying the same proposal from its now-stale source can never commit. -/
theorem targetNotTwice {s : Session} {o : Observation} {t : Snapshot}
    (h : propose s o = some t) (u : Observation) (huid : u.target = o.target) :
    propose (commit s t) u = none := by
  obtain ⟨_,_,_,hq,_⟩ := proposalSound h
  simp [propose,commit,huid,hq]

theorem failedExecution {s : Session} {o : Observation}
    (hc : o.active = ∅) (he : o.feedback.ok = false) : propose s o = none := by
  simp [propose,hc,he]

#guard play ⟨5,10,5⟩ (start {0} .rows) [decode (0,1,0,0,1)] == start {0} .rows
#guard play ⟨5,10,5⟩ (start {0} .empty) [decode (0,1,0,0,1)] == start {0} .empty
#guard play ⟨5,10,5⟩ (start {0} .unavailable) [decode (0,1,0,0,1)] == start {0} .unavailable

end EngineeringLoop
