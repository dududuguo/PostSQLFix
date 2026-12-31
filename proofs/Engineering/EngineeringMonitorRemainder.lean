import Proofs

/-!
Remaining monitor branches. The paper's trace is a single repair session.
An API call on a closed session must not silently reopen the same cursor
with empty history or a fresh budget. The TSV driver compares actual
repair() calls on the same context with a prefix of the frozen gate.

The proofs below reason about committed SQL states only. A rejected draft
may repeat a previous proposal. The checker can also receive a PostgreSQL
hint when there is no static obligation. This extra entry path is accounted
for separately from the paper kernel. It never certifies a MySQL edit.
-/
set_option autoImplicit false
namespace EngineeringMonitorRemainder
open PostSQLFix

variable {Q Key Op Hint Obl : Type}
variable [DecidableEq Key] [DecidableEq Op]
variable {E : Env Q Key Op Hint} {S : Spec Q Key Op Obl}

/-- Source-order SQL ids, omitting all rejected drafts. -/
def commits : List (Event Q Key Op Hint) → List Q
  | [] => []
  | e :: es =>
    match e.decision with
    | .reject _ => commits es
    | .accept _ t => t.q :: commits es

omit [DecidableEq Op] in
/-- A fixed analyzer gives every committed SQL the same rank whenever
it is visited. Every later accepted SQL has strictly smaller rank. -/
theorem suffixRank {k : Nat} {a b : Cursor Q Key} {log : List (Event Q Key Op Hint)}
    (tr : Trace E S k a log b) :
    ∀ q ∈ commits log, ∃ w, E.analyze q = some w ∧ w.card < a.state.V.card := by
  induction tr with
  | nil => simp [commits]
  | cons first rest ih =>
    cases first with
    | reject => exact ih
    | accept t h w L hen ha hp hd hn auth plan =>
      intro q mem
      simp only [commits,List.mem_cons] at mem
      rcases mem with rfl | tail
      · exact ⟨w,ha,hp⟩
      · obtain ⟨v,an,hv⟩ := ih _ tail
        exact ⟨v,an,Nat.lt_trans hv hp⟩

/-- The accepted-state duplicate detector in check_liveness cannot fire
on a valid paper prefix. This requires a fixed analysis environment. -/
theorem noAcceptedLoop {k : Nat} {a b : Cursor Q Key} {log : List (Event Q Key Op Hint)}
    (wf : WF E a.state) (tr : Trace E S k a log b) :
    (a.state.q :: commits log).Nodup := by
  induction tr with
  | nil => simp [commits]
  | @cons c d f e es first rest ih =>
    have no : c.state.q ∉ commits (e :: es) := by
      intro mem
      obtain ⟨w,ha,hlt⟩ := suffixRank (Trace.cons first rest) _ mem
      rw [wf.1] at ha
      cases ha
      exact (Nat.lt_irrefl _ hlt)
    have tail := ih ((Proofs.Final.stepPreserves_holds E S _ _ _ _ wf first).1)
    apply List.nodup_cons.mpr
    refine ⟨no,?_⟩
    cases first with
    | reject => exact (List.nodup_cons.mp tail).2
    | accept => exact tail

/-- No P2-free jump from a runtime result to semantic conformance.
P2 is needed here precisely to convert the execution to a trace. -/
theorem runNoLoop (sound : P2 E S) (k : Nat) (q : Q) (v : Finset Key)
    (p : Proposer Q Key Op Hint) (ha : E.analyze q = some v) :
    ∃ z, run E k q p = some z ∧ (q :: commits z.log).Nodup ∧
      Terminal k z.last z.tag ∧ z.log.length ≤ v.card * k ∧
      z.last.state.H = seen v z.log \ z.last.state.V := by
  obtain ⟨z,hr,exec,_,ht,_,bound⟩ := Proofs.Final.runtime2_holds E k q v p ha
  have r := Proofs.Final.runtime1_holds E S sound
  have wf : WF E (init q v).state := ⟨ha,by simp [init]⟩
  have tr := (r.2.1 k _ _ _ wf exec).1
  exact ⟨z,hr,noAcceptedLoop wf tr,ht,bound,(r.2.2.1 k q v _ _ ha tr).1⟩

omit [DecidableEq Op] in
/-- In the static branch no transition can depart from a clean cursor. -/
theorem cleanIsTerminal {k : Nat} {a b : Cursor Q Key} {e : Event Q Key Op Hint}
    (step : Step E S k a e b) : a.state.V ≠ ∅ := by
  cases step with
  | reject _ _ hen => exact hen.1
  | accept _ _ _ _ hen => exact hen.1

/-- The no-fixed-key fallback after progress is unreachable even if the
candidate introduced some fresh keys. The same holds after a checked lift. -/
theorem strictlySmallerRetires {v w : Finset Key} (hlt : w.card < v.card) :
    (v \ w).Nonempty := by
  by_contra no
  have sub : v ⊆ w := by
    intro k hk
    by_contra h
    exact no ⟨k,Finset.mem_sdiff.mpr ⟨hk,h⟩⟩
  exact Nat.not_le.mpr hlt (Finset.card_le_card sub)

theorem transportedRetirement {s t : Transport.Snapshot} {w : Finset Nat}
    {ps : List (Nat × Nat)} (hc : Transport.commit s w ps = some t) :
    ∃ k, k ∈ Transport.active s ∧ k ∉ Transport.active t ∧ k ∈ t.history := by
  have retired : Transport.ExactRetirement := Proofs.Final.transport_targets.2.2.2.2.1
  obtain ⟨_,hlt,_,hh,_⟩ := retired s w ps t hc
  obtain ⟨k,hk⟩ := strictlySmallerRetires hlt
  exact ⟨k,(Finset.mem_sdiff.mp hk).1,(Finset.mem_sdiff.mp hk).2,
    hh.symm ▸ Finset.mem_union_right _ hk⟩

/-- The retry loop can spend additional slots on deterministic proposals
before the first model call. The model retry count never exceeds j. -/
theorem retryTestsRedundant (k automatic model : Nat) (within : automatic + model < k) :
    model < k ∧ (automatic + (model+1) < k → model+1 < k) := by omega

/-! Cases with a real SQL counterpart in compare_monitor_remainder_lean.py.
The fixed input refers to three missing members of t(a,b). The intermediate
query repairs xx, and a smaller candidate reuses xx in place of yy while
repairing zz. The latter must fail when H is carried across an API call. -/
inductive Query where
  | seed | partialFix | regression | clean
  deriving DecidableEq, Repr

def violations : Query → Finset Nat
  | .seed => {0,1,2}
  | .partialFix => {1,2}
  | .regression => {0}
  | .clean => ∅

def environment : Env Query Nat Unit Unit where
  analyze q := some (violations q)
  candidateOps _ := {()}
  enumerate _ _ _ := [{()}]
  planCheck q t _ := decide ((q = .seed ∧ (t = .partialFix ∨ t = .clean)) ∨
    (q = .partialFix ∧ (t = .regression ∨ t = .clean)))

abbrev Point := Cursor Query Nat
def atQuery (q : Query) := init q (violations q)
def advanceTo (p : Point) (q : Query) : Point :=
  (advance environment p (.candidate q ())).2
def half := advanceTo (atQuery .seed) .partialFix

theorem erasedHistoryAdmitsRegression :
    half.state.H = {0} ∧
    gate environment half.state (.candidate .regression ()) = .reject .regression ∧
    (advanceTo (atQuery half.state.q) .regression).state.q = .regression ∧
    (advanceTo (atQuery half.state.q) .regression).state.V.card < half.state.V.card := by
  decide

/-- Guard on the identity of a context when invoking repair. A clean fresh
context can already carry normalized SQL, but no unverified repair log. -/
structure Call where
  used : Bool := false
  sameOwner : Bool := false
  unchanged : Bool := false
  iterations : Nat := 0
  hasLog : Bool := false
  deriving Repr

inductive Entry where
  | start | retain | deny
  deriving DecidableEq, Repr

def dispatch (c : Call) : Entry :=
  if c.used then
    if c.sameOwner && c.unchanged then .retain else .deny
  else if c.iterations = 0 && !c.hasLog then .start else .deny

theorem cannotRestart (c : Call) (used : c.used = true) : dispatch c ≠ .start := by
  simp [dispatch,used]
  split <;> simp

theorem sameContext (c : Call) :
    dispatch c = .retain ↔ c.used ∧ c.sameOwner ∧ c.unchanged := by
  cases h : c.used <;> simp [dispatch,h]
  split <;> simp_all

theorem requireFresh (c : Call) :
    dispatch c = .start ↔ c.used = false ∧ c.iterations = 0 ∧ c.hasLog = false := by
  cases h : c.used <;> simp [dispatch,h]
  split <;> simp_all

/-- A closed session is the only source of a receipt. No action opens
a new budget at a previously accepted cursor. -/
structure Audit where
  cursor : Point
  charged : Nat
  committed : Nat
  receipt : Bool
  deriving DecidableEq

def again (c : Call) (a : Audit) : Option Audit :=
  match dispatch c with
  | .start => some ⟨atQuery .seed,0,0,false⟩
  | .retain => some a
  | .deny => none

theorem preserveSession (c : Call) (a b : Audit) (used : c.used)
    (returned : again c a = some b) :
    b = a ∧ b.cursor.state.H = a.cursor.state.H ∧ b.cursor.j = a.cursor.j ∧
      b.charged = a.charged ∧ b.committed = a.committed ∧ b.receipt = a.receipt := by
  unfold again at returned
  split at returned
  · exact False.elim (cannotRestart _ used (by assumption))
  · cases returned
    simp
  · contradiction

/-- Confirmation in another dialect is external to the MySQL proof.
A PostgreSQL 0→0 repair needs both a hint-derived plan and a real executor.
The exact text match below is an observation of the plan checker. -/
def allowEngine (mysql hasPlan hasExecutor exact initial failed : Bool) : Bool :=
  !mysql && hasPlan && hasExecutor && exact && initial && failed

theorem noMySQLBypass (plan db exact initial failed : Bool) :
    allowEngine true plan db exact initial failed = false := by
  simp [allowEngine]

theorem noUnobservedBypass (mysql plan exact initial failed : Bool) :
    allowEngine mysql plan false exact initial failed = false := by
  simp [allowEngine]

theorem cleanTransportStops (s : Transport.Snapshot) (empty : Transport.active s = ∅)
    (w : Finset Nat) (pairs : List (Nat × Nat)) :
    Transport.commit s w pairs = none := by
  cases hc : Transport.commit s w pairs with
  | none => rfl
  | some t =>
    have retired : Transport.ExactRetirement := Proofs.Final.transport_targets.2.2.2.2.1
    have no := (retired s w pairs t hc).2.1
    simp [empty] at no

/-! The original branch-map event numbers are tied to the archived Python
bytecode. These fixtures are defined in terms of control decisions, so
they survive line-number changes. No fixture fabricates a monitor step. -/
inductive First where
  | partialFix | clean | repeat | abstain
  deriving DecidableEq, Repr

def First.label : First → String
  | .partialFix => "partial"
  | .clean => "clean"
  | .repeat => "repeat"
  | .abstain => "abstain"

def First.reply : First → Reply Query Unit
  | .partialFix => .candidate .partialFix ()
  | .clean => .candidate .clean ()
  | .repeat => .candidate .seed ()
  | .abstain => .invalid

def once (p : Point) (r : Reply Query Unit) : Audit :=
  let (e,c) := advance environment p r
  let accepted := countAccept [e]
  ⟨c,1,accepted,decide (accepted = 1 ∧ c.state.V = ∅)⟩

def firstCall (f : First) := once (atQuery .seed) f.reply

/-- Legacy repair reset H, j and receipts on every invocation. -/
def lostSession (a : Audit) : Audit :=
  let p := atQuery a.cursor.state.q
  if p.state.V = ∅ then ⟨p,0,0,false⟩
  else once p (.candidate (if p.state.q = .partialFix then .regression else .clean) ())

def mask (xs : Finset Nat) : Nat :=
  (List.range 3).foldl (fun n k => if k ∈ xs then n + 2^k else n) 0

def stamp (a : Audit) : String :=
  let c := a.cursor
  let id := match c.state.q with
    | .seed => 0 | .partialFix => 1 | .regression => 2 | .clean => 3
  String.intercalate "," ([id,mask c.state.V,mask c.state.H,c.j,
    a.charged,a.committed,a.receipt.toNat].map toString)

def repeated (f : First) (mode : String) : String :=
  let a := firstCall f
  let c : Call := {used := true, sameOwner := mode != "foreign",
                   unchanged := mode == "same" || mode == "foreign",
                   iterations := a.committed, hasLog := a.committed != 0}
  let checked := ((again c a).map stamp).getD "deny"
  s!"repeat\t{f.label}\t{mode}\t{stamp a}\t{stamp (lostSession a)}\t{checked}"

/-- Engine-only plan. The first automatic attempt either executes the
witnessed PostgreSQL cast or fails at execution. On a retry, only the
same witnessed SQL can return a receipt. -/
def hintWire (firstOK same : Bool) : String :=
  let next := !firstOK && allowEngine false true true same true true
  let attempts := if firstOK then 1 else 2
  let checks := 1 + next.toNat
  let success := firstOK || next
  s!"hint\t{firstOK.toNat}\t{same.toNat}\t{attempts}\t{checks}\t{success.toNat}"

def beginWire (i : Nat) (history : Bool) : String :=
  let c : Call := {iterations := i,hasLog := history}
  let ok := decide (dispatch c = .start)
  s!"begin\t{i}\t{history.toNat}\t{ok.toNat}"

/-- A missing qualifier and a missing column can have different diagnostic
labels for the same reference. Authority is local to a source and a slot. -/
structure Reference where
  block : Nat
  qualifier : String
  column : String
  deriving DecidableEq, Repr

def allowed (targets : List Reference) (r : Reference) : Bool :=
  targets.contains r

def refSQL (r : Reference) : String := r.qualifier ++ "." ++ r.column

/-- A single editable reference in a predicate. Both literal fragments,
including other comparisons, are fixed. A repeated occurrence in a string
literal does not give the proposer permission to change that literal. -/
structure Predicate where
  before : String
  slot : Reference
  afterText : String
  deriving DecidableEq, Repr

def Predicate.sql (p : Predicate) : String :=
  "SELECT t.a FROM t WHERE " ++ p.before ++ refSQL p.slot ++ p.afterText

def verifies (target : Reference) (p q : Predicate) : Bool :=
  allowed [target] p.slot && p.before == q.before && p.afterText == q.afterText &&
  p.slot.block == q.slot.block && q.slot.qualifier == "t" &&
  ["a","b"].contains q.slot.column

theorem preservesContext {target : Reference} {p q : Predicate} (h : verifies target p q) :
    p.slot = target ∧ p.before = q.before ∧ p.afterText = q.afterText ∧
    p.slot.block = q.slot.block := by
  simp [verifies,allowed] at h
  obtain ⟨⟨⟨⟨⟨he,hl⟩,hr⟩,hb⟩,_⟩,_⟩ := h
  exact ⟨he,hl,hr,hb⟩

def auditWire (label shown : String) (p q : Predicate) : String :=
  let old := (shown != refSQL p.slot && shown != p.slot.column).toNat
  let ok := verifies p.slot p q
  s!"audit\t{label}\t{p.sql}\t{q.sql}\t{ok.toNat}\t{old}\t0"

def wrong : Reference := ⟨0,"wrong","a"⟩
def bad : Reference := ⟨0,"t","bad"⟩
def b : Reference := ⟨0,"t","b"⟩
def lit : Predicate := ⟨"t.a='t.bad' AND ",bad,"=1"⟩

theorem sameBlockOnly (a b : Reference) (h : a.block ≠ b.block) :
    allowed [a] b = false := by
  have hne : b ≠ a := fun he => h (congrArg Reference.block he.symm)
  simp [allowed,hne]


def dump : IO Unit := do
  for f in [First.partialFix,.clean,.repeat,.abstain] do
    for m in ["same","foreign","changed"] do
      IO.println (repeated f m)
  for i in [0,1] do
    for h in [false,true] do
      IO.println (beginWire i h)
  for firstOK in [false,true] do
    for same in [false,true] do
      IO.println (hintWire firstOK same)
  IO.println (auditWire "qualifier" "wrong" ⟨"",wrong,"=1"⟩ ⟨"",⟨0,"t","a"⟩,"=1"⟩)
  for (label,left,right) in [("column","","=1"), ("right","t.a=",""),
      ("range","t.a BETWEEN 2 AND ",""), ("membership","t.a IN (",",2)"),
      ("addition","t.a=","+1"), ("expression","t.a+1=",""),
      ("function","t.a=COALESCE(",",0)"), ("literal",lit.before,lit.afterText)] do
    let p : Predicate := ⟨left,bad,right⟩
    IO.println (auditWire label "t.bad" p {p with slot := b})
  IO.println (auditWire "changedLiteral" "t.bad" lit ⟨"t.a='t.b' AND ",b,"=1"⟩)
  IO.println (auditWire "missingConjunct" "t.bad" lit ⟨"",b,"=1"⟩)
  IO.println (auditWire "changedBoundary" "t.bad" ⟨"t.a BETWEEN 2 AND ",bad,""⟩
    ⟨"t.a BETWEEN 1 AND ",b,""⟩)

#guard verifies bad lit {lit with slot := b}
#guard !verifies bad lit {lit with slot := b, before := ""}
#guard !verifies bad lit {lit with slot := {b with block := 1}}

#guard stamp (firstCall .partialFix) == "1,6,1,0,1,1,0"
#guard stamp (lostSession (firstCall .partialFix)) == "2,1,6,0,1,1,0"
#guard stamp (firstCall .clean) == "3,0,7,0,1,1,1"
#guard stamp (firstCall .abstain) == "0,7,0,1,1,0,0"
#guard stamp (firstCall .repeat) == "0,7,0,1,1,0,0"
#guard dispatch {used := true, sameOwner := true, unchanged := true} == .retain
#guard dispatch {used := true, unchanged := true} == .deny
#guard dispatch {iterations := 1} == .deny
#guard dispatch {hasLog := true} == .deny
#guard dispatch {} == .start
#guard !allowEngine true true true true true true
#guard !allowEngine false true true false true true
#guard allowEngine false true true true true true

end EngineeringMonitorRemainder
