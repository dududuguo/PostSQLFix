import Std

/-!
Executable branch model of repair/repair_orchestrator.py, starting from
the two functions _verify_repair_candidate and _check_repair_transition.

SQL and diagnostics are reduced to equivalence classes that the dispatcher
actually compares. Parsing, frame validation, execution and lift witnesses
are leaf observations. No leaf tells the dispatcher the overall outcome.
The ordinary assess path deduplicates the active keys and carries H. The
deliberately inconsistent noFixed leaf exercises the defensive downstream
test that a correct monitor cannot normally reach.

The TSV driver compares a pre-fix and a revised execution on an independent
scenario. The trace records calls in source order. In particular, rejection
cache insertion, executor invocation and receipt installation are distinct.
The session starts with no pending acceptance receipt. A returned receipt
flag describes a write on this call, not a claim about a prior receipt.
-/
set_option autoImplicit false
namespace EngineeringVerification

inductive Fault where
  | binding | nested | dialect | other | warning | depth | parse | oldTable | newTable
  deriving DecidableEq, Repr

def active (xs : List Fault) : List Fault := (xs.filter (· != .warning)).eraseDups

inductive Monitor where
  | cold | unseeded | initial | later
  deriving DecidableEq, Repr

inductive StateKey where
  | fresh | repeated | prior | changedExport
  deriving DecidableEq, Repr

inductive Cached where
  | absent | otherSource | exact | tokenVariant
  deriving DecidableEq, Repr

inductive Engine where
  | absent | rows | empty | failed
  deriving DecidableEq, Repr

structure Input where
  monitor : Monitor := .initial
  old : List Fault := [.binding]
  proposed : List Fault := []
  history : List Fault := []
  staleSql : Bool := false
  staleDiag : Bool := false
  failedHere : Bool := false
  exactPlan : Bool := false
  stateKey : StateKey := .fresh
  cache : Cached := .absent
  mysql : Bool := true
  prescribed : Bool := false
  originRaises : Bool := false
  analysisRaises : Bool := false
  initialCompound : Bool := false
  flat : Bool := false
  carried : Bool := false
  localEdit : Bool := true
  rewriteDiffers : Bool := false
  witness : Option Nat := some 0
  rewrittenWitness : Option Nat := some 0
  stageConflict : Bool := false
  inconsistentAssessment : Bool := false
  frameRaises : Bool := false
  frameChanged : Bool := false
  engine : Engine := .rows
  deriving Repr

inductive Stop where
  | indexException | recursionException
  | staleSql | staleDiag | terminal | unauthorized | repeated | cached
  | depth | parse | noMatch | outside | ambiguous
  | regress | noProgress | engineViolation | newTable | noFixed | frame
  | noExec | execFail | partialCommit | engineCommit | clean
  deriving DecidableEq, Repr

def Stop.label : Stop → String
  | .indexException => "IndexError" | .recursionException => "RecursionError"
  | .staleSql => "staleSql" | .staleDiag => "staleDiag"
  | .terminal => "terminal" | .unauthorized => "unauthorized"
  | .repeated => "repeat" | .cached => "cached"
  | .depth => "depth" | .parse => "parse" | .noMatch => "noMatch"
  | .outside => "outside" | .ambiguous => "ambiguous"
  | .regress => "regress" | .noProgress => "noProgress" | .engineViolation => "engineViolation"
  | .newTable => "newTable" | .noFixed => "noFixed" | .frame => "frame"
  | .noExec => "noExec" | .execFail => "execFail" | .partialCommit => "partial"
  | .engineCommit => "engine" | .clean => "clean"

structure Result where
  stop : Stop
  trace : List String
  deriving DecidableEq, Repr

def Result.committed (r : Result) := r.trace.contains "commit"
def Result.receipt (r : Result) := r.trace.contains "receipt"

def event (condition : Bool) (name : String) : List String :=
  if condition then [name] else []

/-- A normal failure from _check_repair_transition is cached by the wrapper.
Its two exceptions are an execution_error response and a raised recursion error. -/
def reject (stop : Stop) (trace : List String) : Result := ⟨stop, trace ++ ["cache"]⟩

/-- check_frame, execution eligibility, observe, commit and receipt writes. -/
def finish (i : Input) (executionOnly clean : Bool) (trace : List String) : Result :=
  let t := trace ++ ["frame"]
  if i.frameRaises then ⟨.depth,t⟩
  else if i.frameChanged then reject .frame t
  else if executionOnly && i.engine == .absent then reject .noExec t
  else
    let execute := i.engine != .absent && clean
    let calls := t ++ event execute "execute"
    if execute && i.engine == .failed then ⟨.execFail,calls⟩
    else
      let status := if !clean then Stop.partialCommit
                    else if executionOnly then Stop.engineCommit else Stop.clean
      ⟨status, calls ++ ["commit"] ++ event execute "receipt" ++ ["accept"]⟩

/-- stage (candidate_lift_bindings) precedes assess. In the presence of an
actual correspondence the former also checks history on its new key set. -/
def staged (i : Input) (pairs : Nat) (trace : List String) : Result :=
  let old := active i.old
  let current := active i.proposed
  let revived := current.any i.history.contains
  let t := trace ++ ["stage"]
  if i.stageConflict || (pairs > 0 && revived) then reject .ambiguous t
  else
    let calls := t ++ ["assess"]
    if revived then reject .regress calls
    else if !old.isEmpty && current.length >= old.length && !i.inconsistentAssessment then
      reject .noProgress calls
    else if old.isEmpty && !current.isEmpty then reject .engineViolation calls
    else if current.contains .newTable && !old.contains .newTable then reject .newTable calls
    else
      let reported := if i.inconsistentAssessment then old else current
      let fixed := old.filter (fun k => !(reported.contains k))
      if fixed.isEmpty && !old.isEmpty then reject .noFixed calls
      else finish i old.isEmpty reported.isEmpty calls

/-- Selecting an eligible nested-aggregate branch suppresses the elif
carried-binding check, even when the candidate still contains nesting.
The rewrite is sent only for an eligible lift with no old binding. -/
def lift (patched : Bool) (i : Input) (trace : List String) : Result :=
  let old := active i.old
  let bound := old.contains .binding
  let nested := old.contains .nested
  let forceLift := !(patched && i.mysql) && (bound || i.initialCompound)
  let calls := trace ++ ["carried"] ++ event (nested && !forceLift) "flat"
  if nested && (forceLift || i.flat) then
    if (active i.proposed).contains .nested then staged i 0 calls
    else
      let fix := !bound && old.contains .dialect
      let t := calls ++ event fix "rewrite" ++ ["match"]
      -- check_and_fix may return the original text. A witness for a
      -- rewritten dialect cannot justify the unchanged-text branch.
      match (if fix && i.rewriteDiffers then i.rewrittenWitness else i.witness) with
      | none => reject .noMatch t
      | some n => staged i n t
  else if i.carried then
    let t := calls ++ ["local"]
    if i.localEdit then staged i 0 t else reject .outside t
  else staged i 0 calls

/-- _check_repair_transition. The depth sentinel is an ordinary returned
failure, unlike RecursionError raised while analyzing the candidate. -/
def check (patched : Bool) (i : Input) (trace : List String) : Result :=
  let t := trace ++ ["analyze"]
  if i.analysisRaises then ⟨.depth,t⟩
  else if (i.old ++ i.proposed).contains .depth then reject .depth t
  else if i.proposed.contains .parse then reject .parse t
  else lift patched i t

/-- Token-equivalent candidates can disagree on the spelling of an
unaliased MySQL expression exported through a derived source. -/
def repeated (patched : Bool) (i : Input) : Bool :=
  match i.stateKey with
  | .fresh => false
  | .repeated | .prior => true
  | .changedExport => !(patched && i.mysql)

def cached (patched : Bool) (i : Input) : Bool :=
  match i.cache with
  | .exact => true
  | .tokenVariant => !(i.prescribed || (patched && i.mysql))
  | _ => false

def verifyCurrent (patched : Bool) (i : Input) (trace : List String) : Result :=
  if i.staleSql then ⟨.staleSql,trace⟩
  else if i.staleDiag then ⟨.staleDiag,trace⟩
  else if (active i.old).isEmpty && (i.monitor == .later || !i.failedHere) then
    ⟨.terminal,trace⟩
  else if (active i.old).isEmpty && ((patched && i.mysql) || !i.exactPlan) then
    ⟨.unauthorized,trace⟩
  else if repeated patched i then ⟨.repeated,trace⟩
  else
    let t := trace ++ event (i.cache == .absent || i.cache == .otherSource) "clear"
    if cached patched i then ⟨.cached,t⟩ else check patched i t

/-- _verify_repair_candidate. Unseeded monitors must match the original
SQL before rebuilding their initial analysis without caller grants. -/
def verify (patched : Bool) (i : Input) : Result :=
  match i.monitor with
  | .cold =>
    if i.originRaises then ⟨if patched then .depth else .recursionException,["origin"]⟩
    else verifyCurrent patched {i with staleSql := false} ["origin","seed"]
  | .unseeded =>
    if !patched then ⟨.indexException,[]⟩
    else if i.staleSql then ⟨.staleSql,[]⟩
    else if i.originRaises then ⟨.depth,["origin"]⟩
    else verifyCurrent patched i ["origin","seed"]
  | _ => verifyCurrent patched i []

abbrev Flags := List String

def on (fs : Flags) (s : String) := fs.contains s

def one (c : Bool) (k : Fault) : List Fault := if c then [k] else []

def input (fs : Flags) : Input :=
  let f := on fs
  let old := one (!(f "engine" || f "noBinding")) .binding ++
    one (f "nested") .nested ++ one (f "dialect") .dialect ++ one (f "partial") .other ++
    one (f "sameTable") .oldTable ++ one (f "oldDepth") .depth
  let issues := one (f "newDepth") .depth ++ one (f "parse") .parse ++
    one (f "remainingNested") .nested ++ one (f "matched") .binding ++
    one (f "partial") .other ++ one (f "warning") .warning ++
    one (f "sameTable") .oldTable ++ one (f "newTable") .newTable ++
    one (f "engineViolation" || f "regress") .other
  { monitor := if f "cold" then .cold else if f "unseeded" then .unseeded
               else if f "later" then .later else .initial
    old := old
    proposed := if f "noProgress" then old else issues
    history := one (f "regress") .other
    staleSql := f "staleSql"
    staleDiag := f "staleDiag"
    failedHere := f "engine" && !(f "noEvidence")
    exactPlan := f "engine" && !(f "badPlan")
    stateKey := if f "repeat" then .repeated else if f "prior" then .prior
                else if f "renamedOutput" || f "tableCase" then .changedExport else .fresh
    cache := if f "otherSource" then .otherSource else if !(f "cache") then .absent
             else if f "variant" then .tokenVariant else .exact
    mysql := !(f "sqlite")
    prescribed := f "prescribed"
    originRaises := f "originRaises"
    analysisRaises := f "analysisRaises"
    initialCompound := f "compound"
    flat := f "flat"
    carried := f "watched"
    localEdit := !(f "outside")
    rewriteDiffers := f "rewrite"
    witness := if f "noMatch" then none else if f "matched" then some 1 else some 0
    rewrittenWitness := if f "noMatch" then none else if f "matched" then some 1 else some 0
    stageConflict := f "ambiguous"
    inconsistentAssessment := f "noFixed"
    frameRaises := f "frameRaises"
    frameChanged := f "frameFail"
    engine := if f "noExec" then .absent else if f "execFail" then .failed
              else if f "empty" then .empty else .rows }

def cases : List (String × Flags) := [
  ("static",[]),
  ("case-sensitive-token",["tableCase"]),
  ("bootstrap",["cold"]),
  ("initial-overflow",["cold","originRaises"]),
  ("unseeded-init",["unseeded"]),
  ("unseeded-other",["unseeded","staleSql"]),
  ("unseeded-overflow",["unseeded","originRaises"]),
  ("old-sql",["staleSql","staleDiag"]),
  ("old-errors",["staleDiag","repeat"]),
  ("terminal",["engine","later"]),
  ("no-evidence",["engine","noEvidence","badPlan"]),
  ("wrong-engine-plan",["engine","badPlan","repeat"]),
  ("repeated",["repeat","cache"]),
  ("prior",["prior"]),
  ("export-key",["renamedOutput"]),
  ("sqlite-key",["renamedOutput","sqlite"]),
  ("cached",["cache"]),
  ("reset",["cache","otherSource"]),
  ("cached-whitespace",["cache","variant"]),
  ("sqlite-cached-whitespace",["cache","variant","sqlite"]),
  ("exact-rewrite",["cache","variant","prescribed"]),
  ("candidate-overflow",["analysisRaises"]),
  ("source-depth",["oldDepth","parse"]),
  ("proposed-depth",["newDepth","parse"]),
  ("parse",["parse","nested"]),
  ("lift-missing",["nested","flat","noMatch"]),
  ("lift-carry",["nested","flat","matched"]),
  ("nonflat-with-binding",["nested","noMatch","frameFail"]),
  ("lift-still-nested",["nested","flat","remainingNested","watched","outside"]),
  ("lift-flat",["noBinding","nested","flat"]),
  ("lift-ineligible",["noBinding","nested"]),
  ("lift-prior",["noBinding","nested","compound"]),
  ("lift-rewrite",["noBinding","nested","dialect","flat","rewrite"]),
  ("lift-rewrite-same",["noBinding","nested","dialect","flat"]),
  ("carried-local",["watched"]),
  ("carried-outside",["watched","outside","ambiguous"]),
  ("ambiguous",["ambiguous","regress"]),
  ("history",["regress"]),
  ("descent",["noProgress","frameFail"]),
  ("engine-new",["engine","engineViolation"]),
  ("unknown-table",["dialect","newTable","frameFail"]),
  ("known-table",["sameTable"]),
  ("defensive-no-fixed",["noFixed"]),
  ("frame",["frameFail","execFail"]),
  ("frame-overflow",["frameRaises"]),
  ("engine-missing",["engine","noExec"]),
  ("engine-failed",["engine","execFail"]),
  ("engine-empty",["engine","empty"]),
  ("engine-rows",["engine"]),
  ("no-executor",["noExec"]),
  ("attempt-failed",["execFail"]),
  ("empty",["empty"]),
  ("part",["partial","execFail"]),
  ("filtered-warning",["warning"]),
  ("lift-frame",["nested","flat","matched","frameFail"]),
  ("lift-ambiguous",["nested","flat","matched","ambiguous"]),
  ("lift-plain-with-dialect",["nested","flat","dialect","matched","rewrite"]),
  ("initialized-reject",["cold","staleDiag"]),
  ("execution-stale",["engine","staleDiag","later"]),
  ("cached-no-recheck",["cache","analysisRaises"]),
  ("no-progress-history",["regress","frameFail"]),
  ("unseeded-noprogress",["unseeded","noProgress"])
]

def showWords (words : List String) : String :=
  if words.isEmpty then "-" else String.intercalate "," words

theorem receiptRequiresExecution (i : Input) (executionOnly clean : Bool) :
    (finish i executionOnly clean []).receipt = true ↔
      i.frameRaises = false ∧ i.frameChanged = false ∧ clean = true ∧
      (i.engine = .rows ∨ i.engine = .empty) := by
  cases h : i.engine <;> cases x : i.frameRaises <;> cases y : i.frameChanged <;>
    cases executionOnly <;> cases clean <;>
    simp [finish,h,x,y,event,Result.receipt,reject]

theorem staleBeforeTerminal (patched : Bool) (i : Input) (t : List String)
    (h : i.staleDiag = true) (current : i.staleSql = false) :
    verifyCurrent patched i t = ⟨.staleDiag,t⟩ := by
  simp [verifyCurrent,h,current]

theorem coldRecovery :
    (verify false (input ["cold","originRaises"])).stop = .recursionException ∧
    (verify true (input ["cold","originRaises"])).stop = .depth ∧
    (verify false (input ["unseeded"])).stop = .indexException ∧
    (verify true (input ["unseeded"])).trace.take 2 = ["origin","seed"] := by decide +kernel

theorem distinctExports :
    (verify false (input ["renamedOutput"])).stop = .repeated ∧
    (verify true (input ["renamedOutput"])).stop = .clean ∧
    (verify false (input ["cache","variant"])).stop = .cached ∧
    (verify true (input ["cache","variant"])).stop = .clean := by decide +kernel

theorem priority :
    (verify true (input ["engine","later","badPlan"])).stop = .terminal ∧
    (verify true (input ["engine","badPlan","repeat"])).stop = .unauthorized ∧
    (verify true (input ["repeat","cache"])).stop = .repeated ∧
    (verify true (input ["cache","analysisRaises"])).stop = .cached ∧
    (verify true (input ["newDepth","parse"])).stop = .depth := by decide +kernel

def dialectExample : Input :=
  {old := [.nested,.dialect], flat := true, witness := none, rewrittenWitness := some 0}

#guard (verify true dialectExample).stop == .noMatch
#guard (verify true {dialectExample with rewriteDiffers := true}).stop == .clean
#guard (verify true (input ["partial","execFail"])).committed
#guard !(verify true (input ["partial","execFail"])).receipt
#guard !(verify true (input ["noExec"])).receipt
#guard (verify true (input ["execFail"])).trace.getLast? == some "execute"
#guard (verify false (input ["engine","empty"])).receipt
#guard (verify true (input ["engine","empty"])).stop == .unauthorized
#guard (verify true (input ["tableCase"])).stop == .clean
#guard (verify true (input ["nested","flat","noMatch"])).trace.getLast? == some "cache"
#guard (verify true (input ["nested","flat","matched"])).stop == .partialCommit
#guard (verify true (input ["nested","noMatch","frameFail"])).stop == .frame
#guard (verify true (input ["watched","outside"])).stop == .outside
#guard (verify true (input ["noFixed"])).stop == .noFixed

def dump : IO Unit :=
  for (label,flags) in cases do
    let i := input flags
    let a := verify false i
    let b := verify true i
    IO.println s!"{label}\t{showWords flags}\t{a.stop.label}\t{b.stop.label}\t{showWords a.trace}\t{showWords b.trace}"

end EngineeringVerification
