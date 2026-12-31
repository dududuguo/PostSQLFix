import Std

/-!
Execution receipts at the boundary between repair/repair_orchestrator.py
and api/validator_api.py::verified_output.

Each SQL id interns exact text. In particular token-equivalent whitespace
variants have different ids. Executor ids denote object identity. A session
is scoped to one database snapshot. No SQL evaluation or authentication
of an arbitrary executor is modeled.

In the Python snapshot archived in engineering-before-cte.zip, repair()
cleared last_verified_execution, but __init__ did not create the attribute.
Standalone rejection and partial progress were therefore confused with
external callers lacking a receipt API altogether. After a successful
terminal execution the old pair stored only candidate and status.
-/
set_option autoImplicit false
namespace EngineeringPublication

inductive Feedback where
  | sql | rows | empty | timeout | raised | malformed
  deriving Repr, DecidableEq

def Feedback.ok : Feedback → Bool
  | .rows | .empty => true
  | _ => false

def Feedback.text : Feedback → String
  | .sql => "sql"
  | .rows => "rows"
  | .empty => "empty"
  | .timeout => "timeout"
  | .raised => "raised"
  | .malformed => "malformed"

structure Receipt where
  origin : Nat
  executor : Nat
  candidate : Nat
  status : Feedback
  deriving Repr, DecidableEq

/-- The legacy attribute bit records the distinction between None and
absence of the attribute. The checked path treats every real loop as a
receipt owner regardless of this legacy bit. -/
structure Session where
  origin : Nat
  executor : Nat
  current : Nat
  terminal : Bool
  proof : Option Receipt
  legacyAttribute : Bool
  deriving Repr, DecidableEq

def standalone (origin executor : Nat) : Session :=
  ⟨origin,executor,origin,false,none,false⟩

def beginRepair (origin executor : Nat) : Session :=
  ⟨origin,executor,origin,false,none,true⟩

/-- Calling repair() again clears the old receipt even for identical SQL. -/
def reset (_previous : Session) (origin executor : Nat) : Session :=
  beginRepair origin executor

inductive Step where
  | reject
  | progress (sql : Nat)
  | complete (sql : Nat) (feedback : Feedback)
  deriving Repr, DecidableEq

/-- The caller already applied the monitor. A failed final execution is
rejected before commit. Partial progress cannot produce an execution receipt. -/
def update (s : Session) (event : Step) : Session :=
  if s.terminal then s
  else match event with
    | .reject => s
    | .progress t => {s with current := t}
    | .complete t result =>
      if result.ok then
        {s with current := t, terminal := true, legacyAttribute := true,
                proof := some ⟨s.origin,s.executor,t,result⟩}
      else s

structure Request where
  source : Nat
  executor : Nat
  candidate : Nat
  initial : Feedback
  fallback : Feedback
  deriving Repr, DecidableEq

structure Output where
  sql : Nat
  status : Feedback
  calls : Nat
  deriving Repr, DecidableEq

def keep (r : Request) (calls := 0) : Output := ⟨r.source,r.initial,calls⟩

def useResult (r : Request) (f : Feedback) (calls : Nat) : Output :=
  if f.ok then ⟨r.candidate,f,calls⟩ else keep r calls

def matchesReceipt (checked : Bool) (s : Session) (r : Request) (p : Receipt) : Bool :=
  p.candidate == r.candidate &&
    (!checked ||
      (s.terminal && s.current == r.candidate &&
       p.origin == r.source && s.origin == r.source &&
       p.executor == r.executor && s.executor == r.executor))

/-- none means a genuine external object with no receipt protocol.
Such an object always executes the requested candidate once, after the
initial-input guard. A present loop never falls back in the checked path. -/
def publish (checked : Bool) (loop : Option Session) (r : Request) : Output :=
  if r.initial.ok || r.candidate == r.source || (checked && r.initial != .sql) then keep r
  else match loop with
    | none => useResult r r.fallback 1
    | some s =>
      if !checked && !s.legacyAttribute then useResult r r.fallback 1
      else match s.proof with
        | none => keep r
        | some p =>
          if matchesReceipt checked s r p then useResult r p.status 0 else keep r

/-- Independent publication criterion, for callers with a monitor. -/
def Authorized (s : Session) (r : Request) : Prop :=
  r.initial = .sql ∧ r.candidate ≠ r.source ∧ s.terminal = true ∧
  s.current = r.candidate ∧ s.origin = r.source ∧ s.executor = r.executor ∧
  ∃ f, s.proof = some ⟨r.source,r.executor,r.candidate,f⟩ ∧ (f = .rows ∨ f = .empty)

def original : Nat := 0
def target : Nat := 1
def alternate : Nat := 2
def earlier : Nat := 3
def engine : Nat := 0
def otherEngine : Nat := 1

def firstRun : Session :=
  update (beginRepair earlier engine) (.complete target .rows)

def reuse : Session := reset firstRun original engine

def paths : List (String × Option Session) :=
  let s := standalone original engine
  let l := beginRepair original engine
  [("external",none),
   ("standalone_rejected",some (update s .reject)),
   ("standalone_partial",some (update s (.progress target))),
   ("standalone_rows",some (update s (.complete target .rows))),
   ("standalone_empty",some (update s (.complete target .empty))),
   ("standalone_timeout",some (update s (.complete target .timeout))),
   ("loop_rows",some (update l (.complete target .rows))),
   ("loop_partial",some (update l (.progress target))),
   ("reuse_rejected",some (update reuse .reject)),
   ("reuse_partial",some (update reuse (.progress target))),
   ("reuse_rows",some (update reuse (.complete target .rows)))]

def request (sameSource sameExecutor : Bool) (choice : String) (initial fallback : Feedback) :
    Request :=
  let src := if sameSource then original else earlier
  let t := if choice == "original" then src else if choice == "variant" then alternate else target
  ⟨src,if sameExecutor then engine else otherEngine,t,initial,fallback⟩

def outcome (checked : Bool) (loop : Option Session) (r : Request) : String :=
  let out := publish checked loop r
  let published := (out.sql != r.source).toNat
  s!"{published},{out.status.text},{out.calls}"

/-- Path, initial status, matching source bit, matching executor bit,
candidate type, fallback observation, archive outcome, checked outcome.
Only verified_output executions count here. Earlier repair calls do not. -/
def dump : IO Unit :=
  for (path,loop) in paths do
    for initial in [Feedback.sql,.rows,.empty,.timeout] do
      for src in [true,false] do
        for db in [true,false] do
          for choice in ["exact","variant","original"] do
            for f in [Feedback.rows,.empty,.sql,.timeout,.raised,.malformed] do
              let r := request src db choice initial f
              IO.println (String.intercalate "\t"
                [path, initial.text, toString src.toNat, toString db.toNat, choice,
                 f.text,outcome false loop r,outcome true loop r])

theorem okIff (f : Feedback) :
    f.ok = true ↔ f = .rows ∨ f = .empty := by
  cases f <;> simp [Feedback.ok]

theorem keepSuccessfulBase (patched : Bool) (loop : Option Session) (r : Request)
    (h : r.initial.ok = true) : publish patched loop r = keep r := by
  simp [publish,h]

theorem keepInfrastructure (loop : Option Session) (r : Request)
    (h : r.initial ≠ .sql) : publish true loop r = keep r := by
  simp [publish,h]

theorem keepSameText (patched : Bool) (loop : Option Session) (r : Request)
    (h : r.candidate = r.source) : publish patched loop r = keep r := by
  simp [publish,h]

theorem noFallback (s : Session) (r : Request) :
    (publish true (some s) r).calls = 0 := by
  simp only [publish, Bool.not_true, Bool.false_and, Bool.false_eq_true, if_false]
  split
  · rfl
  · cases hs : s.proof <;> simp [keep,useResult]
    split
    · split <;> rfl
    · rfl

theorem absentReceipt (s : Session) (r : Request) (h : s.proof = none) :
    publish true (some s) r = keep r := by
  simp [publish,h]

theorem validOrigin (s : Session) (r : Request) (h : s.origin ≠ r.source) :
    publish true (some s) r = keep r := by
  cases hp : s.proof <;> simp [publish,hp,matchesReceipt,h]

theorem validExecutor (s : Session) (r : Request) (h : s.executor ≠ r.executor) :
    publish true (some s) r = keep r := by
  cases hp : s.proof <;> simp [publish,hp,matchesReceipt,h]

theorem noStaleReceipt (previous : Session) (src db : Nat) (r : Request) :
    publish true (some (reset previous src db)) r = keep r :=
  absentReceipt _ r rfl

theorem externalOnce (r : Request) (h : r.initial = .sql) (hne : r.candidate ≠ r.source) :
    publish true none r = useResult r r.fallback 1 := by
  simp [publish,h,hne,Feedback.ok]

theorem externalFailure (r : Request) (h : r.initial = .sql) (hne : r.candidate ≠ r.source)
    (hf : r.fallback.ok = false) : publish true none r = keep r 1 := by
  rw [externalOnce r h hne]
  simp [useResult,hf]

theorem partialNoReceipt (s : Session) (ht : s.terminal = false) (hp : s.proof = none)
    (candidate : Nat) (r : Request) :
    publish true (some (update s (.progress candidate))) r = keep r := by
  apply absentReceipt
  simp [update,ht,hp]

theorem failedExecution (s : Session) (t : Nat) (f : Feedback) (he : f.ok = false) :
    update s (.complete t f) = s := by
  simp [update,he]

theorem terminalUnchanged (s : Session) (ht : s.terminal = true) (e : Step) :
    update s e = s := by
  simp [update,ht]

theorem grantsIff (s : Session) (r : Request) :
    (publish true (some s) r).sql ≠ r.source ↔ Authorized s r := by
  by_cases h : r.initial = .sql
  · by_cases same : r.candidate = r.source
    · simp [Authorized,keepSameText true _ r same,keep,same]
    · cases hp : s.proof with
      | none => simp [Authorized,publish,h,same,hp,keep]
      | some p =>
        obtain ⟨src,db,sql,f⟩ := p
        simp [Authorized,publish,h,same,hp,Feedback.ok,matchesReceipt,useResult,keep]
        split
        · cases f <;> simp <;> grind
        · grind
  · simp [Authorized,keepInfrastructure _ r h,keep,h]

theorem exactCandidate (s : Session) (r : Request) (h : s.current ≠ r.candidate) :
    publish true (some s) r = keep r := by
  cases hp : s.proof <;> simp [publish,hp,matchesReceipt,h]

theorem minted (s : Session) (t : Nat) (f : Feedback)
    (ht : s.terminal = false) (hf : f.ok = true) :
    let u := update s (.complete t f)
    u.terminal = true ∧ u.current = t ∧ u.proof = some ⟨s.origin,s.executor,t,f⟩ := by
  simp [update,ht,hf]

theorem partialCannotPublishAfterReset (previous : Session) (src db t : Nat) (r : Request) :
    publish true (some (update (reset previous src db) (.progress t))) r = keep r :=
  partialNoReceipt _ rfl rfl _ _

theorem acceptedWithoutReceipt :
    let r := request true true "exact" .sql .rows
    let rejected := update (standalone original engine) .reject
    let partialStep := update (standalone original engine) (.progress target)
    publish false (some rejected) r = ⟨target,.rows,1⟩ ∧
    publish false (some partialStep) r = ⟨target,.rows,1⟩ ∧
    publish true (some rejected) r = keep r ∧
    publish true (some partialStep) r = keep r := by
  decide

theorem forgedContext :
    let terminal := update (beginRepair original engine) (.complete target .empty)
    let src := request false true "exact" .sql .rows
    let db := request true false "exact" .sql .rows
    publish false (some terminal) src = ⟨target,.empty,0⟩ ∧
    publish false (some terminal) db = ⟨target,.empty,0⟩ ∧
    publish true (some terminal) src = keep src ∧
    publish true (some terminal) db = keep db := by
  decide

/-- No predicate supplied only the archived receipt pair and the new request
can discriminate an authorized prior execution from a different origin. -/
def archivedPair (s : Session) : Option (Nat × Feedback) :=
  s.proof.map fun p => (p.candidate,p.status)

theorem insufficientReceipt :
    ¬ ∃ test : Option (Nat × Feedback) → Request → Bool, ∀ s r,
      test (archivedPair s) r = true ↔ Authorized s r := by
  rintro ⟨test,h⟩
  let good := update (beginRepair original engine) (.complete target .rows)
  let bad := update (beginRepair earlier engine) (.complete target .rows)
  let r := request true true "exact" .sql .rows
  have hg : Authorized good r := (grantsIff good r).mp (by change target ≠ original; decide)
  have same : archivedPair good = archivedPair bad := rfl
  have ok := (h good r).mpr hg
  rw [same] at ok
  have hb := (h bad r).mp ok
  have ne : bad.origin ≠ r.source := by change earlier ≠ original; decide
  exact ne hb.2.2.2.2.1

#guard paths.length == 11
#guard outcome true none (request true true "exact" .sql .empty) == "1,empty,1"
#guard outcome true none (request true true "exact" .sql .raised) == "0,sql,1"
#guard outcome true none (request true true "exact" .sql .malformed) == "0,sql,1"
#guard outcome true none (request true true "exact" .timeout .rows) == "0,timeout,0"
#guard outcome true none (request true true "exact" .empty .rows) == "0,empty,0"
#guard outcome true (some reuse) (request true true "exact" .sql .rows) == "0,sql,0"
#guard outcome true (some firstRun) (request false true "exact" .sql .timeout) == "1,rows,0"
#guard outcome true (some firstRun) (request false true "variant" .sql .rows) == "0,sql,0"
#guard outcome true (some firstRun) (request false false "exact" .sql .rows) == "0,sql,0"

/-! Compatibility for reachable receipt states. A checked publication
returns exactly what the legacy path would have returned. Only rejections
and the use of unnecessary fallback execution may change. -/

def HasAttribute (s : Session) : Prop := s.proof ≠ none → s.legacyAttribute = true

theorem updateHasAttribute {s : Session} (h : HasAttribute s) (e : Step) :
    HasAttribute (update s e) := by
  by_cases ht : s.terminal = true
  · rwa [terminalUnchanged s ht]
  cases e with
  | reject => simpa [update,ht] using h
  | progress t => simpa [HasAttribute,update,ht] using h
  | complete t f =>
    cases hf : f.ok
    · simpa [update,ht,hf] using h
    · simp [HasAttribute,update,ht,hf]

theorem freshHasAttribute (origin executor : Nat) :
    HasAttribute (standalone origin executor) ∧ HasAttribute (beginRepair origin executor) := by
  simp [HasAttribute,standalone,beginRepair]

theorem compatiblePublication (s : Session) (r : Request) (h : HasAttribute s)
    (hp : (publish true (some s) r).sql ≠ r.source) :
    publish true (some s) r = publish false (some s) r := by
  obtain ⟨hi,hn,ht,hc,ho,he,f,hf,_⟩ := (grantsIff s r).mp hp
  have attr := h (by simp [hf])
  simp [publish,hi,hn,ht,hc,ho,he,hf,attr,matchesReceipt,Feedback.ok]

end EngineeringPublication
