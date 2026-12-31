import Std

/-!
Operational scheduler for RepairOrchestrator.repair, _verified_auto_fix,
_install_commit and _finish. The verifier, parser, model and database
supply independent observations. Their implementations are outside this
module. In particular an accepted partial observation stands for a
successful monitor transition with actionable diagnoses remaining.

Each frame is indexed by the number of accepted SQL replacements. It
contains the diagnostics on that SQL plus the response scripts for its
proposers. Rejected candidates do not change the frame or official SQL.
Events are indexed by the committed state and its one-based attempt.

The wire denotes SQL observations by s (concrete error), e (EMPTY),
u (transport failure), o (opaque error), y (rows), - (not supplied).
Proposal codes are p (accepted partial), y/e (accepted terminal),
f (rejected), b (rejected with frame changes), u (transport rejection),
n (no SQL), g (give up), x (failed plan rendering), - (no proposal).
-/
set_option autoImplicit false
namespace EngineeringOrchestration

structure Limits where
  k : Nat := 3
  total : Nat := 0
  steps : Nat := 5
  deriving Repr, DecidableEq

structure Frame where
  diag : Char := 'a'
  observe : Char := 's'
  auto : Char := '-'
  pg : Char := '-'
  dialect : Char := '-'
  plans : String := ""
  retry : String := ""
  uniform : String := ""
  llm : String := ""
  choices : String := ""
  flags : String := ""
  deriving Repr, DecidableEq

structure Request where
  name : String
  db : String := "mysql"
  initial : Char := 's'
  executor : Bool := true
  client : Char := 'S'
  limits : Limits := {}
  frames : List Frame
  deriving Repr, DecidableEq

def Frame.actionable (f : Frame) := f.diag != '0' && f.diag != 'w'

def Frame.structureAllowed (f : Frame) :=
  f.flags.contains 'J' || f.flags.contains 'M' || ['j','t','g','m'].contains f.diag

def Request.frame (r : Request) (i : Nat) : Frame :=
  r.frames[i]?.getD {diag := '0',observe := 'y'}

def Request.observation (r : Request) (i : Nat) : Char :=
  if i == 0 && r.initial != '-' then r.initial
  else if r.executor && (i == 0 || !['p','r'].contains (r.frame i).diag) then (r.frame i).observe
  else '-'

inductive Kind where
  | auto | dialect | lookup | llm
  deriving Repr, DecidableEq

def Kind.code : Kind → Char
  | .auto => 'a'
  | .dialect => 'd'
  | .lookup => 'l'
  | .llm => 'm'

def accepts (proposal : Char) := ['p','y','e'].contains proposal

structure AuditEvent where
  kind : Kind
  proposal : Char
  state : Nat
  attempt : Nat
  skipStructure : Bool
  deriving Repr, DecidableEq

structure Audit where
  attempts : Nat := 0
  accepted : Nat := 0
  rejected : Nat := 0
  stateAttempts : Nat := 0
  events : List AuditEvent := []
  deriving Repr, DecidableEq

def Audit.totalHit (a : Audit) (b : Limits) := b.total != 0 && b.total ≤ a.attempts
def Audit.stateHit (a : Audit) (b : Limits) := decide (b.k ≤ a.stateAttempts)
def Audit.iterationHit (a : Audit) (b : Limits) := decide (b.steps ≤ a.accepted)

def Audit.canPropose (a : Audit) (b : Limits) :=
  !(a.totalHit b) && !(a.stateHit b) && !(a.iterationHit b)

/-- _record_attempt. True rejections, invalid choices and abstentions
are budgeted at the same place as accepted deterministic rewrites. -/
def charge (a : Audit) (k : Kind) (proposal : Char) (skip : Bool) : Audit :=
  let j := a.stateAttempts + 1
  let valid := accepts proposal
  { attempts := a.attempts + 1
    accepted := a.accepted + valid.toNat
    rejected := a.rejected + (!valid).toNat
    stateAttempts := if valid then 0 else j
    events := ⟨k,proposal,a.accepted,j,skip⟩ :: a.events }

structure Retry where
  count : Nat := 0
  plans : List Char := []
  optional : Bool := false
  drafts : List Char := []
  proposals : List Char := []
  choices : List Char := []
  deriving Repr, DecidableEq

inductive Phase where
  | entry | auto | feedback | postgres | dialect | diagnosis
  | propose (next : Retry)
  | done (stop : String)
  deriving Repr, DecidableEq

structure Machine where
  audit : Audit := {}
  phase : Phase := .entry
  deriving Repr, DecidableEq

inductive Instruction where
  | go (phase : Phase)
  | issue (kind : Kind) (proposal : Char) (failure : Phase) (skip : Bool)
  deriving Repr, DecidableEq

def stop (why : String) : Instruction := .go (.done why)

/-- Lines 143–191. First establish initial feedback, then identify the
one execution-only rewrite, when the dialect supplies one. -/
def entry (r : Request) : Instruction :=
  let f := r.frame 0
  let initial := r.observation 0
  if f.diag == 'x' then stop "depth_limit"
  else if f.diag == '0' && r.initial == '-' && !f.flags.contains 'J' then stop "skipped"
  else if initial == 'y' || initial == 'e' then stop "skipped"
  else if initial == 'u' then stop "unavailable"
  else if !f.actionable && initial != '-' then
    if initial != 's' then stop "unclassified_feedback"
    else if r.db != "postgres" || f.pg == '-' || !r.executor then stop "no_authorized_plan"
    else .go .auto
  else .go .auto

def initialRetry (r : Request) (f : Frame) : Retry :=
  { plans := if r.client == 'L' then [] else f.plans.toList
    proposals := f.llm.toList
    choices := f.choices.toList }

/-- A retry with local options is optional and only occurs on the second
model attempt. A mandatory lookup remains mandatory after malformed input.
Both are distinct from retrying a rejected full SQL proposal. -/
def prepare (r : Request) (f : Frame) (t : Retry) : Retry :=
  if t.count == 1 && t.plans.isEmpty && r.db == "mysql" && r.client == 'S' then
    let ps := if t.drafts.isEmpty then f.retry.toList else t.drafts
    {t with plans := ps, optional := !ps.isEmpty}
  else t

def Retry.text (t : Retry) : Retry := {t with plans := [], optional := false}

def afterOption (checked : Bool) (malformed : Bool) (t : Retry) : Phase :=
  if !t.plans.isEmpty then .propose t
  else if t.optional && (checked || !malformed) then .propose t.text
  else .done "plans_exhausted"

/-- Lines 325–377 and 424–473. Removing a selected plan before
verification prevents the same option from being offered repeatedly. -/
def optionStep (checked : Bool) (f : Frame) (t : Retry) : Instruction :=
  let choice := t.choices.headD 'n'
  let u := {t with count := t.count + 1, choices := t.choices.drop 1}
  if choice == 'n' then .issue .lookup 'n' (.propose u) false
  else if choice == '0' then
    .issue .lookup '0' (if t.optional then .propose u.text else .done "abstained") false
  else
    let index := choice.toNat - '1'.toNat
    if !choice.isDigit || index ≥ t.plans.length then
      .issue .lookup 'i' (.done "invalid_choice") false
    else
      let proposal := t.plans[index]?.getD 'x'
      let left := {u with plans := t.plans.eraseIdx index}
      if proposal == 'x' && !checked then stop "render_exception"
      else if proposal == 'g' then .issue .lookup 'g' (.done "abstained") false
      else if proposal == 'n' || proposal == 'x' then
        .issue .lookup proposal (afterOption checked true left) false
      else .issue .lookup proposal (afterOption checked false left) f.structureAllowed

def textStep (r : Request) (f : Frame) (t : Retry) : Instruction :=
  let proposal := t.proposals.headD 'n'
  let u := {t with count := t.count + 1,proposals := t.proposals.drop 1}
  if proposal == 'g' then .issue .llm proposal (.done "abstained") false
  else if proposal == 'n' then .issue .llm proposal (.propose u) false
  else
    let v := if proposal == 'b' && r.db == "mysql" then {u with drafts := f.uniform.toList} else u
    .issue .llm proposal (.propose v) f.structureAllowed

def propose (checked : Bool) (r : Request) (f : Frame) (t : Retry) : Instruction :=
  let u := prepare r f t
  if u.plans.isEmpty then textStep r f u else optionStep checked f u

/-- The automatic proposer edits a private draft. A null proposal does
not consume a try. Its verification is charged exactly as an LLM try. -/
def autoFix (a : Audit) (b : Limits) (proposal : Char) (failure : Phase) : Instruction :=
  if !a.canPropose b || proposal == '-' then .go failure
  else .issue .auto proposal failure false

def observedOK (x : Char) : Bool := ['-','y','e'].contains x

/-- Each non-issuing phase either exits or moves strictly forward. Only
issuing a proposal can cause an inner retry or a new outer iteration. -/
def dispatch (checked : Bool) (r : Request) (s : Machine) : Instruction :=
  let a := s.audit
  let f := r.frame a.accepted
  let feedback := r.observation a.accepted
  match s.phase with
  | .entry => entry r
  | .auto =>
    if !a.canPropose r.limits then stop ""
    else if f.diag != '0' && f.diag != 'r' then autoFix a r.limits f.auto .feedback
    else .go .feedback
  | .feedback =>
    if feedback == 'u' then stop "unavailable"
    else .go .postgres
  | .postgres =>
    if r.db == "postgres" && feedback != '-' then
      autoFix a r.limits f.pg .dialect
    else .go .dialect
  | .dialect =>
    if a.canPropose r.limits && f.dialect != '-' then .issue .dialect f.dialect .diagnosis true
    else .go .diagnosis
  | .diagnosis =>
    if f.flags.contains 'L' then stop ""
    else if observedOK feedback && !f.actionable then
      stop (if a.accepted == 0 then "skipped" else "success")
    else if r.db == "mysql" && f.diag == 'd' then stop "no_authorized_plan"
    else .go (.propose (initialRetry r f))
  | .propose t =>
    if !a.canPropose r.limits || t.count ≥ r.limits.k then stop ""
    else propose (checked && r.db == "mysql") r
      {f with flags := f.flags ++ ((r.frame 0).flags.toList.filter (· == 'M') |> String.ofList)} t
  | .done reason => stop reason

/-- _install_commit resets retry counters, discards the old choice list,
and installs the next validated frame. A terminal commit does not execute
the SQL again, even if a retry budget remains. -/
def onSuccess (proposal : Char) : Phase :=
  if proposal == 'p' then .auto else .done "success"

def execute (limits : Limits) (s : Machine) : Instruction → Machine
  | .go phase => {s with phase}
  | .issue kind proposal failure skip =>
    if s.audit.canPropose limits then
      ⟨charge s.audit kind proposal skip, if accepts proposal then onSuccess proposal else failure⟩
    else {s with phase := .done ""}

def tick (checked : Bool) (r : Request) (s : Machine) : Machine :=
  execute r.limits s (dispatch checked r s)

def play (checked : Bool) (r : Request) : Nat → Machine → Machine
  | 0, s => s
  | n+1, s =>
    match s.phase with
    | .done _ => s
    | _ => play checked r n (tick checked r s)

def run (checked : Bool) (r : Request) : Machine :=
  play checked r ((r.limits.k + 8) * (r.limits.steps + 1) + 1) {}

/-- The explicit reason and all three budget bits are independent.
An empty reason asks _finish to select the first applicable bound. -/
def finish (b : Limits) (s : Machine) : String :=
  match s.phase with
  | .done why =>
    if !why.isEmpty then why
    else if s.audit.totalHit b then "k_max"
    else if s.audit.stateHit b then "state_limit"
    else if s.audit.iterationHit b then "iteration_limit"
    else "stalled"
  | _ => "insufficient_model_fuel"

def nonempty (s : String) := if s.isEmpty then "-" else s

def Audit.trace (a : Audit) :=
  nonempty <| String.ofList <| a.events.reverse.map fun e =>
    if accepts e.proposal then e.kind.code.toUpper else e.kind.code

def Audit.hits (a : Audit) (b : Limits) : String :=
  s!"{(a.totalHit b).toNat}{(a.stateHit b).toNat}{(a.iterationHit b).toNat}"

def summary (checked : Bool) (r : Request) : String :=
  let s := run checked r
  let a := s.audit
  String.intercalate "," [finish r.limits s,toString a.attempts,toString a.accepted,
    toString a.stateAttempts,a.hits r.limits,a.trace]

def Frame.wire (f : Frame) : String :=
  String.intercalate ":" [toString f.diag,toString f.observe,toString f.auto,toString f.pg,
    toString f.dialect,nonempty f.plans,nonempty f.retry,nonempty f.uniform,
    nonempty f.llm,nonempty f.choices,nonempty f.flags]

def Request.wire (r : Request) : String :=
  String.intercalate "\t" [r.name,r.db,toString r.initial,toString r.executor.toNat,
    toString r.client,toString r.limits.k,toString r.limits.total,toString r.limits.steps,
    String.intercalate ";" (r.frames.map Frame.wire),summary false r,summary true r]

def one (name : String) (f : Frame) : Request := {name,frames := [f]}

def initialCases : List Request :=
  [{name := "no_context_issues",initial := '-',frames := [{diag := '0'}]},
   {name := "depth",frames := [{diag := 'x'}]},
   {name := "observed_rows",initial := '-',frames := [{observe := 'y',auto := 'y'}]},
   {name := "observed_empty",initial := '-',frames := [{observe := 'e',auto := 'y'}]},
   {name := "observed_failure",initial := '-',frames := [{observe := 's',llm := "y"}]},
   {name := "observed_timeout",initial := '-',frames := [{observe := 'u',auto := 'y'}]},
   {name := "known_empty",initial := 'e',frames := [{llm := "y"}]},
   {name := "known_timeout",initial := 'u',frames := [{llm := "y"}]},
   {name := "opaque_clean",initial := 'o',frames := [{diag := '0'}]},
   {name := "opaque_active",initial := 'o',frames := [{llm := "y"}]},
   {name := "no_plan",frames := [{diag := '0'}]},
   {name := "warning_no_plan",frames := [{diag := 'w'}]},
   {name := "warning_static",executor := false,initial := '-',frames := [{diag := 'w'}]},
   {name := "static_only",executor := false,initial := '-',frames := [{llm := "y"}]},
   {name := "diagnostic_only",frames := [{diag := 'd',llm := "y"}]},
   {name := "diagnostic_rejected",frames := [{diag := 'd',dialect := 'f',llm := "y"}]},
   {name := "diagnostic_rewritten",frames := [{diag := 'd',dialect := 'e'}]},
   {name := "looping",frames := [{flags := "L",llm := "y"}]},
   {name := "recursive",frames := [{diag := 'r',auto := 'y',dialect := 'e'}]}]

def pgCases : List Request :=
  [{name := "pg_no_hint",db := "postgres",frames := [{diag := '0'}]},
   {name := "pg_no_executor",db := "postgres",executor := false,frames := [{diag := '0',pg := 'y'}]},
   {name := "pg_hint",db := "postgres",frames := [{diag := '0',pg := 'y'}]},
   {name := "pg_hint_failed",db := "postgres",frames := [{diag := '0',pg := 'f',llm := "ff"}]},
   {name := "pg_hint_unavailable",db := "postgres",frames := [{diag := '0',pg := 'u',llm := "ff"}]},
   {name := "pg_partial",db := "postgres",frames := [{pg := 'p'},{pg := 'y'}]},
   {name := "pg_after_case",db := "postgres",frames := [{auto := 'f',pg := 'y'}]},
   {name := "pg_active",db := "postgres",frames := [{pg := 'f',llm := "y"}]},
   {name := "pg_all_proposers",db := "postgres",limits := ⟨4,0,4⟩,
     frames := [{auto := 'f',pg := 'f',dialect := 'f',llm := "y"}]},
   {name := "pg_no_retry_menu",db := "postgres",frames := [{llm := "by",uniform := "f",choices := "1"}]}]

def choiceCases : List Request :=
  [one "lookup_required" {plans := "y",choices := "1"},
   one "lookup_declined" {plans := "y",choices := "0"},
   one "lookup_malformed" {plans := "y",choices := "n1"},
   one "lookup_bad_type" {plans := "y",choices := "i"},
   one "lookup_invalid_index" {plans := "y",choices := "2"},
   one "lookup_bad_render" {plans := "x",choices := "1"},
   one "lookup_stale_fallback" {plans := "xy",choices := "11"},
   one "lookup_blank_render" {plans := "n",choices := "1"},
   one "lookup_blank_then_hit" {plans := "ny",choices := "11"},
   one "lookup_rejected" {plans := "f",choices := "1",llm := "y"},
   one "lookup_removed" {plans := "yf",choices := "21"},
   one "lookup_removed_index" {plans := "fy",choices := "12"},
   one "lookup_abstains" {plans := "g",choices := "1"},
   one "malformed_model" {llm := "nny"},
   one "model_declines" {llm := "g"},
   one "local_first_retry" {llm := "fy",retry := "e",choices := "1"},
   one "uniform_before_local" {llm := "by",retry := "f",uniform := "y",choices := "1"},
   one "uniform_not_for_blank" {llm := "ny",retry := "y",uniform := "f",choices := "1"},
   one "local_decline" {llm := "fy",retry := "e",choices := "0"},
   one "local_invalid" {llm := "fy",retry := "y",choices := "i"},
   one "local_malformed" {llm := "fy",retry := "y",choices := "n1"},
   one "local_empty_fallback" {llm := "fy",retry := "n",choices := "1"},
   one "local_render_fallback" {llm := "fy",retry := "x",choices := "1"},
   one "local_rejected_fallback" {llm := "fy",retry := "f",choices := "1"},
   one "local_second_option" {llm := "fg",retry := "fy",choices := "11"},
   one "local_no_late_promotion" {llm := "fby",uniform := "f",choices := "1"},
   {name := "client_without_lookup",client := 'L',frames := [{plans := "g",llm := "y"}]},
   {name := "client_without_menu",client := 'C',frames := [{retry := "g",llm := "fy"}]},
   {name := "client_plain_lookup",client := 'C',frames := [{plans := "y",choices := "1"}]}]

def structureCases : List Request :=
  [one "join" {diag := 'j',llm := "y"},
   one "replace" {diag := 't',llm := "y"},
   one "nested" {diag := 'g',llm := "y"},
   one "manual" {diag := 'm',llm := "y"},
   one "missing" {flags := "J",llm := "y"},
   one "mismatch" {flags := "M",llm := "y"},
   one "plain" {llm := "y"}]

def chains : List Request :=
  [{name := "auto_then_dialect",frames := [{auto := 'p'},{dialect := 'y'}]},
   {name := "auto_fallthrough",frames := [{auto := 'f',dialect := 'f',llm := "y"}]},
   {name := "dialect_then_auto",frames := [{dialect := 'p'},{auto := 'e'}]},
   {name := "lookup_then_retry",frames := [{plans := "fp",choices := "11"},{llm := "fy",retry := "e",choices := "1"}]},
   {name := "text_then_lookup",frames := [{llm := "fp"},{plans := "y",choices := "n1"}]},
   {name := "lookup_menu_reset",frames := [{plans := "pf",choices := "1"},{llm := "y"}]},
   {name := "retry_replenished",frames := [{llm := "nfp"},{llm := "nfy"}]},
   {name := "execution_unavailable",frames := [{llm := "p"},{observe := 'u',llm := "y"}]},
   {name := "partial_then_parse",frames := [{llm := "p"},{diag := 'p',observe := 'u',llm := "y"}]},
   {name := "partial_then_recursive",frames := [{llm := "p"},{diag := 'r',observe := 'u',auto := 'y',llm := "e"}]},
   {name := "partial_then_diagnostic",frames := [{llm := "p"},{diag := 'd'}]},
   {name := "partial_then_decline",frames := [{llm := "p"},{llm := "g"}]},
   {name := "new_join",frames := [{llm := "p"},{flags := "J",llm := "y"}]},
   {name := "diagnostics_reset",frames := [{flags := "J",llm := "p"},{llm := "y"}]},
   {name := "frozen_mismatch",frames := [{flags := "M",llm := "p"},{llm := "y"}]}]

def limits : List Limits :=
  [⟨3,0,5⟩,⟨1,1,1⟩,⟨1,0,3⟩,⟨2,0,3⟩,⟨3,1,4⟩,⟨3,0,1⟩,⟨3,2,2⟩,⟨3,5,3⟩]

def corpus : List Request :=
  initialCases ++ structureCases ++ pgCases ++
  (choiceCases ++ chains).flatMap fun r => limits.map fun l => {r with limits := l}

def dump : IO Unit :=
  for r in corpus do
    IO.println r.wire

/-! Safety and progress of the scheduler for arbitrary finite inputs. -/
def Accounted (b : Limits) (a : Audit) : Prop :=
  a.accepted + a.rejected = a.attempts ∧ a.events.length = a.attempts ∧
  a.accepted ≤ b.steps ∧ a.stateAttempts ≤ b.k ∧ (b.total = 0 ∨ a.attempts ≤ b.total)

theorem capacity {b : Limits} {a : Audit} (h : a.canPropose b = true) :
    a.accepted < b.steps ∧ a.stateAttempts < b.k ∧ (b.total = 0 ∨ a.attempts < b.total) := by
  simp [Audit.canPropose,Audit.totalHit,Audit.stateHit,Audit.iterationHit] at h
  omega

theorem chargeSafe {b : Limits} {a : Audit} (ha : Accounted b a)
    (hc : a.canPropose b = true) (k : Kind) (p : Char) (skip : Bool) :
    Accounted b (charge a k p skip) := by
  obtain ⟨_,_,_,_,_⟩ := ha
  obtain ⟨_,_,_⟩ := capacity hc
  cases hp : accepts p <;> simp [Accounted,charge,hp] <;> omega

theorem executeSafe {b : Limits} {s : Machine} (hs : Accounted b s.audit) (i : Instruction) :
    Accounted b (execute b s i).audit := by
  cases i with
  | go _ => exact hs
  | issue _ _ _ _ =>
    simp only [execute]
    split
    · exact chargeSafe hs (by assumption) _ _ _
    · exact hs

theorem playSafe (checked : Bool) (r : Request) (n : Nat) (s : Machine)
    (h : Accounted r.limits s.audit) : Accounted r.limits (play checked r n s).audit := by
  induction n generalizing s with
  | zero => exact h
  | succ n ih =>
    rw [play]
    split
    · exact h
    · exact ih _ (executeSafe h _)

theorem withinLimits (checked : Bool) (r : Request) :
    Accounted r.limits (run checked r).audit := by
  apply playSafe
  simp [Accounted]

theorem rejectedAttempt (b : Limits) (s : Machine) (p : Char)
    (k : Kind) (skip : Bool) (retry : Phase) (ha : s.audit.canPropose b = true)
    (hp : accepts p = false) :
    let next := execute b s (.issue k p retry skip)
    next.audit.accepted = s.audit.accepted ∧
    next.audit.stateAttempts = s.audit.stateAttempts + 1 ∧
    next.audit.attempts = s.audit.attempts + 1 ∧ next.phase = retry := by
  simp [execute,ha,hp,charge]

theorem acceptedAttempt (b : Limits) (s : Machine) (p : Char)
    (k : Kind) (skip : Bool) (retry : Phase) (ha : s.audit.canPropose b = true)
    (hp : accepts p = true) :
    let next := execute b s (.issue k p retry skip)
    next.audit.accepted = s.audit.accepted + 1 ∧ next.audit.stateAttempts = 0 ∧
    next.audit.attempts = s.audit.attempts + 1 ∧ next.phase = onSuccess p := by
  simp [execute,ha,hp,charge]

theorem noBudget (b : Limits) (s : Machine) (p : Char)
    (k : Kind) (skip : Bool) (retry : Phase) (ha : s.audit.canPropose b = false) :
    execute b s (.issue k p retry skip) = {s with phase := .done ""} := by
  simp [execute,ha]

theorem autoNoDraft (a : Audit) (b : Limits) (next : Phase) :
    autoFix a b '-' next = .go next := by
  simp [autoFix]

theorem autoUnavailable (a : Audit) (b : Limits) (next : Phase) (p : Char)
    (h : a.canPropose b = false) :
    autoFix a b p next = .go next := by
  simp [autoFix,h]

theorem foreignDispatch (r : Request) (s : Machine) (h : r.db ≠ "mysql") :
    dispatch true r s = dispatch false r s := by
  have e : (r.db == "mysql") = false := by simp [h]
  simp only [dispatch,e,Bool.and_false]

theorem foreignPlay (r : Request) (s : Machine) (h : r.db ≠ "mysql") (n : Nat) :
    play true r n s = play false r n s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [play,play]
    split
    · rfl
    · simp only [tick,foreignDispatch r s h,ih]

theorem foreignUnchanged (r : Request) (h : r.db ≠ "mysql") :
    run true r = run false r := foreignPlay r _ h _

theorem optionalFallback (t : Retry) (h : t.optional = true) (hp : t.plans = []) :
    afterOption true true t = .propose t.text ∧
    afterOption false true t = .done "plans_exhausted" ∧
    afterOption true false t = .propose t.text := by
  simp [afterOption,h,hp]

theorem mandatoryNeverFallsBack (t : Retry) (h : t.optional = false)
    (hp : t.plans = []) (checked malformed : Bool) :
    afterOption checked malformed t = .done "plans_exhausted" := by
  simp [afterOption,h,hp]

theorem explicitStop (a : Audit) (b : Limits) (reason : String) (h : reason.isEmpty = false) :
    finish b ⟨a,.done reason⟩ = reason := by
  simp [finish,h]

/-! A strictly decreasing measure for the micro-step evaluator. In
particular there is no silent timeout in run: every script reaches done.
Each reset of the per-state budget consumes a committed-state credit. -/
def Phase.rank : Phase → Nat
  | .entry => 7
  | .auto => 6
  | .feedback => 5
  | .postgres => 4
  | .dialect => 3
  | .diagnosis => 2
  | .propose _ => 1
  | .done _ => 0

def Ahead (n : Nat) : Instruction → Prop
  | .go p => p.rank < n
  | .issue _ _ failure _ => failure.rank ≤ n

theorem entryAhead (r : Request) : Ahead 7 (entry r) := by
  simp only [entry]
  repeat' first | split | exact (by decide : 0 < 7) | exact (by decide : 6 < 7)

theorem afterOptionAhead (checked malformed : Bool) (t : Retry) :
    (afterOption checked malformed t).rank ≤ 1 := by
  unfold afterOption
  split
  · exact Nat.le_refl 1
  · split
    · exact Nat.le_refl 1
    · exact Nat.zero_le _

theorem optionAhead (checked : Bool) (f : Frame) (t : Retry) :
    Ahead 1 (optionStep checked f t) := by
  simp only [optionStep]
  repeat' first | apply afterOptionAhead | split | simp only [Ahead,stop,Phase.rank] | decide

theorem textAhead (r : Request) (f : Frame) (t : Retry) :
    Ahead 1 (textStep r f t) := by
  simp only [textStep]
  repeat' first | split | simp only [Ahead,Phase.rank] | decide

theorem proposeAhead (checked : Bool) (r : Request) (f : Frame) (t : Retry) :
    Ahead 1 (propose checked r f t) := by
  simp only [propose]
  split
  · apply textAhead
  · apply optionAhead

theorem dispatchAhead (checked : Bool) (r : Request) (s : Machine) (h : 0 < s.phase.rank) :
    Ahead s.phase.rank (dispatch checked r s) := by
  obtain ⟨a,phase⟩ := s
  cases phase with
  | done _ => simp [Phase.rank] at h
  | entry => exact entryAhead r
  | propose _ =>
    simp only [dispatch,Phase.rank]
    split
    · exact (by decide : 0 < 1)
    · apply proposeAhead
  | _ =>
    simp only [dispatch,Phase.rank,autoFix]
    repeat' first | split | simp only [Ahead,stop,Phase.rank] | decide

def energy (b : Limits) (s : Machine) : Nat :=
  (b.steps - s.audit.accepted) * (b.k + 7) +
  (b.k - s.audit.stateAttempts) + s.phase.rank

theorem decrease (b : Limits) (s : Machine) (i : Instruction)
    (active : 0 < s.phase.rank) (ahead : Ahead s.phase.rank i) :
    energy b (execute b s i) < energy b s := by
  cases i with
  | go p =>
    simp only [Ahead] at ahead
    simp only [energy,execute]
    omega
  | issue k proposal retry skip =>
    simp only [Ahead] at ahead
    cases hc : s.audit.canPropose b with
    | false =>
      simp only [energy,execute,hc,Bool.false_eq_true,if_false,Phase.rank]
      exact Nat.add_lt_add_left active _
    | true =>
      obtain ⟨ha,hk,_⟩ := capacity hc
      cases hp : accepts proposal with
      | false =>
        simp [energy,execute,hc,charge,hp]
        omega
      | true =>
        have rate : (onSuccess proposal).rank ≤ 6 := by
          unfold onSuccess
          split <;> decide
        have decomp : b.steps - s.audit.accepted =
            b.steps - (s.audit.accepted + 1) + 1 := by omega
        simp only [execute,hc,if_true,hp,energy,charge,Bool.toNat_true,Nat.sub_zero]
        rw [decomp,Nat.succ_mul]
        omega

theorem completes (checked : Bool) (r : Request) (fuel : Nat) (s : Machine)
    (h : energy r.limits s ≤ fuel) : ∃ reason, (play checked r fuel s).phase = .done reason := by
  induction fuel generalizing s with
  | zero =>
    have hz : s.phase.rank = 0 := by unfold energy at h; omega
    simp only [play]
    cases hp : s.phase <;> simp [hp,Phase.rank] at hz ⊢
  | succ n ih =>
    by_cases hp : 0 < s.phase.rank
    · have drop := decrease r.limits s _ hp (dispatchAhead checked r s hp)
      have ht : energy r.limits (tick checked r s) ≤ n := by unfold tick; omega
      obtain ⟨reason,stopAt⟩ := ih _ ht
      refine ⟨reason,?_⟩
      rw [play]
      split
      · rename_i bad
        simp [bad,Phase.rank] at hp
      · exact stopAt
    · rw [play]
      cases he : s.phase <;> simp [he,Phase.rank] at hp ⊢

theorem runStops (checked : Bool) (r : Request) :
    ∃ reason, (run checked r).phase = .done reason := by
  apply completes
  simp only [energy,Nat.sub_zero,Phase.rank,Nat.mul_succ,Nat.add_mul,Nat.mul_comm r.limits.k]
  omega

/-- _finish also checks the SQL snapshot, even when stopping explicitly
or on a bound. The exception path increments the corresponding liveness
counter before the consistency check. -/
structure Closing where
  reason : String
  counted : Bool
  returned : Bool
  deriving Repr, DecidableEq

def close (b : Limits) (a : Audit) (explicit : String) (clean : Bool)
    (current : String) (last : Option String) : Closing :=
  let why := if explicit.isEmpty && clean then
               (if a.accepted == 0 then "skipped" else "success")
             else finish b ⟨a,.done explicit⟩
  ⟨why,["k_max","iteration_limit","state_limit"].contains why,last == some current⟩

theorem returnIff (b : Limits) (a : Audit) (explicit : String) (clean : Bool)
    (current : String) (last : Option String) :
    (close b a explicit clean current last).returned = true ↔ last = some current := by
  simp [close]

theorem closeExplicit (b : Limits) (a : Audit) (explicit : String) (clean : Bool)
    (current : String) (last : Option String) (h : explicit.isEmpty = false) :
    (close b a explicit clean current last).reason = explicit := by
  simp [close,h,explicitStop a b explicit h]

theorem finishBeforeBudget (b : Limits) (a : Audit) (current : String)
    (last : Option String) (h : a.accepted ≠ 0) :
    (close b a "" true current last).reason = "success" := by
  simp [close,h]

theorem stopIsFinal (checked : Bool) (r : Request) (n : Nat) (a : Audit) (why : String) :
    play checked r n ⟨a,.done why⟩ = ⟨a,.done why⟩ := by
  cases n <;> rfl

theorem terminalCommit (checked : Bool) (r : Request) (s : Machine) (k : Kind)
    (p : Char) (retry : Phase) (skip : Bool) (fuel : Nat)
    (budget : s.audit.canPropose r.limits = true) (h : p = 'y' ∨ p = 'e') :
    play checked r fuel (execute r.limits s (.issue k p retry skip)) =
      ⟨charge s.audit k p skip,.done "success"⟩ := by
  rcases h with rfl|rfl <;>
    simp [execute,budget,accepts,onSuccess,stopIsFinal]

def stale := one "stale" {plans := "x",choices := "1"}
def optionalStale := one "local" {llm := "fy",retry := "x",choices := "1"}
def optionalEmpty := one "empty" {llm := "fy",retry := "n",choices := "1"}
def twoStates : Request := {name := "two",frames := [{llm := "nfp"},{llm := "nfy"}]}

#guard corpus.length == 388
#guard (corpus.filter fun r => summary true r != summary false r).length == 26
#guard summary false stale == "render_exception,0,0,0,000,-"
#guard summary true stale == "plans_exhausted,1,0,1,000,l"
#guard summary true {stale with limits := ⟨1,1,1⟩} == "plans_exhausted,1,0,1,110,l"
#guard summary true (one "remove" {plans := "xy",choices := "11"}) == "success,2,1,0,000,lL"
#guard summary false optionalStale == "render_exception,1,0,1,000,m"
#guard summary false optionalEmpty == "plans_exhausted,2,0,2,000,ml"
#guard summary true optionalStale == "success,3,1,0,000,mlM"
#guard summary true optionalEmpty == "success,3,1,0,000,mlM"
#guard summary true {optionalStale with limits := ⟨3,2,4⟩} == "k_max,2,0,2,100,ml"
#guard summary true {optionalEmpty with limits := ⟨2,0,4⟩} == "state_limit,2,0,2,010,ml"
#guard summary true twoStates == "success,6,2,0,000,mmMmmM"
#guard summary true {twoStates with limits := ⟨3,0,1⟩} == "iteration_limit,3,1,0,001,mmM"
#guard summary true (one "both" {auto := 'f',dialect := 'f',llm := "y"}) == "success,3,1,0,000,adM"
#guard (close {} {} "" true "SELECT 1" none) == ⟨"skipped",false,false⟩
#guard (close {} {} "abstained" false "SELECT 1" (some "SELECT 2")) == ⟨"abstained",false,false⟩
#guard (close ⟨1,1,1⟩ {attempts := 1} "" false "SELECT 1" (some "SELECT 1")) == ⟨"k_max",true,true⟩

end EngineeringOrchestration
