import Std

/-!
The executable MySQL/SQLite alignment loop in repair/alignment.py,
api/validator_api.py::align_if_empty, and beaver/run.py::align_candidate.

The model starts at the ordered predicate and candidate boundary. Scope,
literal compatibility, and source span construction are checked upstream.
Each candidate denotes a nonoverlapping replacement at one predicate.
A natural number encodes the edited SQL, with zero denoting the unchanged
input. The test adapter assigns one base-three digit per predicate. A
validation mask indexes *whole* queries after all edits selected so far.

Probe and static responses are supplied by the observer, not the proposer.
Some synthetic error injections are adversarial and need not correspond to
a consistent database. They test the executor protocol and error paths.
-/
set_option autoImplicit false
namespace EngineeringAlignmentLoop

inductive Reply where
  | rows | empty | sql | timeout | raised | malformed | badFlag | conflict | slow
  deriving Repr, DecidableEq

def Reply.wire : Reply → String
  | .rows => "r"
  | .empty => "e"
  | .sql => "s"
  | .timeout => "t"
  | .raised => "x"
  | .malformed => "m"
  | .badFlag => "b"
  | .conflict => "c"
  | .slow => "u"

inductive Probe where
  | hit | miss | sqlError | timeout | failed
  deriving Repr, DecidableEq

/-- The old _has_rows used bool(rows) when the status was falsey and
trusted EMPTY even if rows existed. SQL errors reject a particular
candidate, while a failed transport supplies no usable data observation. -/
def observe (checked : Bool) : Reply → Probe
  | .rows => .hit
  | .empty => .miss
  | .sql => .sqlError
  | .timeout => .timeout
  | .raised => .failed
  | .malformed | .conflict => if checked then .failed else .miss
  | .badFlag => if checked then .failed else .hit
  | .slow => if checked then .timeout else .sqlError

inductive Status where
  | skipped | staticErrors | unchanged | timeout | failed | applied
  deriving Repr, DecidableEq

def Status.wire : Status → String
  | .skipped => "skipped"
  | .staticErrors => "static_errors"
  | .unchanged => "unchanged"
  | .timeout => "timeout"
  | .failed => "failed"
  | .applied => "applied"

structure Slot where
  original : Reply
  choices : List (Nat × Reply)
  deriving Repr, DecidableEq

structure Draft where
  sql : Nat
  checkedQueries : List Nat
  deriving Repr, DecidableEq

inductive Stage where
  | ready (draft : Draft)
  | rollback (reason : Status) (checkedQueries : List Nat)
  deriving Repr, DecidableEq

def start : Draft := ⟨0,[0]⟩

/-- Only a supported proposal reaches re-analysis. A rejected draft
contributes to the validation trace but never to later edit offsets. -/
def choose (checked : Bool) (rejectMask : Nat) (d : Draft) :
    List (Nat × Reply) → Stage
  | [] => .rollback .unchanged d.checkedQueries
  | (delta,response) :: rest =>
    match observe checked response with
    | .hit =>
      let proposed := d.sql + delta
      let log := d.checkedQueries ++ [proposed]
      if rejectMask.testBit proposed then
        choose checked rejectMask {d with checkedQueries := log} rest
      else .ready ⟨proposed,log⟩
    | .miss | .sqlError => choose checked rejectMask d rest
    | .timeout => .rollback .timeout d.checkedQueries
    | .failed => .rollback .failed d.checkedQueries

def advance (checked : Bool) (rejectMask : Nat) (d : Draft) (slot : Slot) : Stage :=
  match observe checked slot.original with
  | .hit => .ready d
  | .miss => choose checked rejectMask d slot.choices
  | .sqlError => .rollback .unchanged d.checkedQueries
  | .timeout => .rollback .timeout d.checkedQueries
  | .failed => .rollback .failed d.checkedQueries

def walk (checked : Bool) (rejectMask : Nat) (d : Draft) : List Slot → Stage
  | [] => .ready d
  | slot :: rest =>
    match advance checked rejectMask d slot with
    | .ready next => walk checked rejectMask next rest
    | .rollback reason log => .rollback reason log

structure Result where
  sql : Nat
  status : Status
  checkedQueries : List Nat
  calls : Nat
  resultFeedback : Reply
  deriving Repr, DecidableEq

def keep (reason : Status) (log : List Nat) (calls := 0) : Result :=
  ⟨0,reason,log,calls,.empty⟩

/-- The final check refers to the jointly edited query, never to a
single predicate probe. No edits implies no additional full execution. -/
def finish (checked : Bool) (finalReply : Reply) : Stage → Result
  | .rollback reason log => keep reason log
  | .ready d =>
    if d.sql = 0 then keep .unchanged d.checkedQueries
    else match observe checked finalReply with
      | .hit => ⟨d.sql,.applied,d.checkedQueries,1,.rows⟩
      | .miss | .sqlError => keep .unchanged d.checkedQueries 1
      | .timeout => keep .timeout d.checkedQueries 1
      | .failed => keep .failed d.checkedQueries 1

structure Request where
  beaver : Bool
  initial : Reply
  valid : Bool
  slots : List Slot
  rejectMask : Nat
  joint : Reply
  recheck : Reply
  deriving Repr, DecidableEq

/-- Ordered composition for API and BEAVER. Archived BEAVER called
execute again after a successful API return, assigning the second status
without restoring the original SQL. A memo hit is still an execute call. -/
def align (checked : Bool) (r : Request) : Result :=
  if r.initial ≠ .empty then ⟨0,.skipped,[],0,r.initial⟩
  else if !r.valid then keep .staticErrors [0]
  else
    let result := finish checked r.joint (walk checked r.rejectMask start r.slots)
    if !checked && r.beaver && result.sql != 0 then
      {result with calls := result.calls + 1, resultFeedback := r.recheck}
    else result

/-! Fixed SQL fixture: SELECT f.z FROM t AS f WHERE f.z=1 AND f.z=2.
The catalog t(a,b,z) orders the two alternative columns as a then b.
Column numbers z=0, a=1, b=2 give SQL id 3*first+second.
Probes: z=1,a=1,b=1,z=2,a=2,b=2. Validation trace includes the entry
check 0 and all rejected intermediate SQL ids. -/

def two (x a b y c d : Reply) : List Slot := [⟨x,[(3,a),(6,b)]⟩,⟨y,[(1,c),(2,d)]⟩]

def ordinary := two .empty .rows .empty .empty .empty .rows

def sample : Request := ⟨false,.empty,true,ordinary,0,.rows,.rows⟩

def Result.wire (r : Result) : String :=
  let trace := if r.checkedQueries.isEmpty then "-" else String.join (r.checkedQueries.map toString)
  s!"{r.sql},{r.status.wire},{trace},{r.calls}"

def Request.probes (r : Request) : String :=
  String.join (r.slots.flatMap fun s =>
    s.original.wire :: (s.choices.map fun pair => pair.2.wire))

def Request.line (r : Request) : String :=
  String.intercalate "\t" [if r.beaver then "beaver" else "api",r.initial.wire,
    toString r.valid.toNat,r.probes,toString r.rejectMask,r.joint.wire,r.recheck.wire,
    (align false r).wire,(align true r).wire]

def entryCases : List Request :=
  [Reply.rows,.empty,.sql,.slow].flatMap fun initial =>
    [false,true].map fun valid => {sample with initial := initial, valid := valid}

def finalCases : List Request :=
  [Reply.rows,.empty,.sql,.timeout,.raised,.malformed,.badFlag,.conflict,.slow].flatMap fun joint =>
    [Reply.rows,.empty,.sql].map fun recheck => {sample with joint := joint,recheck := recheck}

def injected : List Request :=
  [Reply.sql,.timeout,.raised,.malformed,.badFlag,.conflict,.slow].flatMap fun x =>
    [two x .rows .empty .empty .empty .rows,
     two .empty x .rows .empty .rows .empty,
     two .empty .empty x .rows .empty .rows,
     two .empty .rows .empty x .empty .rows,
     two .empty .rows .empty .empty x .rows,
     two .empty .rows .empty .empty .empty x].map fun slots => {sample with slots := slots}

def bit (n i : Nat) := if n.testBit i then Reply.rows else .empty

def grid : List Request :=
  (List.range 64).flatMap fun n =>
    let slots := two (bit n 0) (bit n 1) (bit n 2) (bit n 3) (bit n 4) (bit n 5)
    [0,8,32,48,72,128].map fun rejectMask =>
      let stage := walk true rejectMask start slots
      let result := match stage with
        | .ready d => if d.sql == 4 || d.sql == 8 then Reply.empty else .rows
        | .rollback .. => .rows
      {sample with slots := slots, rejectMask := rejectMask, joint := result}

def corpus : List Request :=
  let rows := (entryCases ++ injected ++ finalCases ++ grid).eraseDups
  rows ++ rows.map fun r => {r with beaver := true}

def dump : IO Unit :=
  for r in corpus do
    IO.println r.line

/-! Independent admissibility of a successful trace, indexed by the whole
query before each predicate. Failed candidate checks never advance that
query. The final statement below quantifies over arbitrary finite lists. -/

def Skippable (mask before : Nat) (c : Nat × Reply) : Prop :=
  c.2 = .empty ∨ c.2 = .sql ∨
    (c.2 = .rows ∧ mask.testBit (before + c.1) = true)

def First (mask before after : Nat) (choices : List (Nat × Reply)) : Prop :=
  ∃ prior delta rest, choices = prior ++ (delta,Reply.rows) :: rest ∧
    (∀ c ∈ prior, Skippable mask before c) ∧
    after = before + delta ∧ mask.testBit after = false

def Legal (mask before after : Nat) (slot : Slot) : Prop :=
  (slot.original = .rows ∧ before = after) ∨
  (slot.original = .empty ∧ First mask before after slot.choices)

inductive Trace (mask : Nat) : Nat → List Slot → Nat → Prop where
  | nil (i) : Trace mask i [] i
  | cons {i j k s rest} : Legal mask i j s → Trace mask j rest k →
      Trace mask i (s :: rest) k

def Reanalyzed (mask : Nat) (d : Draft) : Prop :=
  mask.testBit d.sql = false ∧ d.checkedQueries.getLast? = some d.sql

theorem skipHead {mask before after : Nat} {c : Nat × Reply} {cs : List (Nat × Reply)}
    (hs : Skippable mask before c) (h : First mask before after cs) :
    First mask before after (c :: cs) := by
  obtain ⟨prior,d,rest,eq,ok,out,test⟩ := h
  refine ⟨c :: prior,d,rest,?_,?_,out,test⟩
  · rw [eq]; rfl
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | ht
    · exact hs
    · exact ok x ht

theorem choiceFirst {mask : Nat} {d next : Draft} {cs : List (Nat × Reply)}
    (h : choose true mask d cs = .ready next) :
    First mask d.sql next.sql cs ∧ Reanalyzed mask next := by
  induction cs generalizing d with
  | nil => simp [choose] at h
  | cons c cs ih =>
    obtain ⟨delta,reply⟩ := c
    cases reply <;> simp only [choose,observe,reduceCtorEq] at h
    · split at h
      · rename_i blocked
        obtain ⟨hc,hv⟩ := ih h
        exact ⟨skipHead (Or.inr (Or.inr ⟨rfl,blocked⟩)) hc,hv⟩
      · rename_i pass
        cases h
        have good : mask.testBit (d.sql+delta) = false := Bool.eq_false_iff.mpr pass
        refine ⟨⟨[],delta,cs,rfl,by simp,rfl,good⟩,good,?_⟩
        simp
    · obtain ⟨hc,hv⟩ := ih h
      exact ⟨skipHead (Or.inl rfl) hc,hv⟩
    · obtain ⟨hc,hv⟩ := ih h
      exact ⟨skipHead (Or.inr (Or.inl rfl)) hc,hv⟩
    all_goals contradiction

theorem legalStep {mask : Nat} {d next : Draft} {s : Slot}
    (h : advance true mask d s = .ready next) :
    Legal mask d.sql next.sql s ∧ (next = d ∨ Reanalyzed mask next) := by
  obtain ⟨o,cs⟩ := s
  cases o <;> simp only [advance,observe,reduceCtorEq] at h
  · cases h
    exact ⟨Or.inl ⟨rfl,rfl⟩,Or.inl rfl⟩
  · obtain ⟨hf,hv⟩ := choiceFirst h
    exact ⟨Or.inr ⟨rfl,hf⟩,Or.inr hv⟩
  all_goals contradiction

theorem legalTrace {mask : Nat} {d next : Draft} {slots : List Slot}
    (h : walk true mask d slots = .ready next) :
    Trace mask d.sql slots next.sql ∧ (next = d ∨ Reanalyzed mask next) := by
  induction slots generalizing d with
  | nil =>
    cases h
    exact ⟨.nil _,Or.inl rfl⟩
  | cons slot rest ih =>
    cases hs : advance true mask d slot with
    | rollback reason log => simp [walk,hs] at h
    | ready u =>
      simp only [walk,hs] at h
      obtain ⟨head,hu⟩ := legalStep hs
      obtain ⟨tail,ht⟩ := ih h
      refine ⟨.cons head tail,?_⟩
      rcases ht with equal | valid
      · rwa [equal]
      · exact Or.inr valid

theorem bypass (r : Request) (h : r.initial ≠ .empty) :
    align true r = ⟨0,.skipped,[],0,r.initial⟩ := by
  simp [align,h]

theorem invalidBase (r : Request) (he : r.initial = .empty) (h : r.valid = false) :
    align true r = keep .staticErrors [0] := by
  simp [align,he,h]

theorem abortAll (r : Request) (he : r.initial = .empty) (hv : r.valid = true)
    (why : Status) (log : List Nat)
    (h : walk true r.rejectMask start r.slots = .rollback why log) :
    align true r = keep why log := by
  simp [align,he,hv,h,finish]

theorem jointFailure (r : Request) (h : r.joint ≠ .rows) :
    (align true r).sql = 0 := by
  unfold align
  split
  · rfl
  split
  · rfl
  cases ht : walk true r.rejectMask start r.slots with
  | rollback why log => rfl
  | ready d =>
    cases hj : r.joint <;> simp_all [finish,observe,keep] <;> split <;> rfl

theorem noDuplicateExecution (r : Request) : (align true r).calls ≤ 1 := by
  unfold align
  split
  · exact Nat.zero_le _
  split
  · decide
  cases ht : walk true r.rejectMask start r.slots with
  | rollback why log => exact Nat.zero_le _
  | ready d =>
    cases hj : r.joint <;> simp [finish,observe,keep] <;> split <;> simp

theorem published (r : Request) (h : (align true r).sql ≠ 0) :
    let out := align true r
    r.initial = .empty ∧ r.valid = true ∧ r.joint = .rows ∧
    out.status = .applied ∧ out.calls = 1 ∧ out.resultFeedback = .rows ∧
    r.rejectMask.testBit out.sql = false ∧
    out.checkedQueries.getLast? = some out.sql ∧
    Trace r.rejectMask 0 r.slots out.sql := by
  have he : r.initial = .empty := by
    apply Classical.byContradiction
    intro ne
    exact h (by rw [bypass _ ne])
  have hv : r.valid = true := by
    apply Classical.byContradiction
    intro ne
    exact h (by rw [invalidBase _ he (Bool.eq_false_iff.mpr ne)]; rfl)
  have hj : r.joint = .rows := by
    apply Classical.byContradiction
    intro ne
    exact h (jointFailure r ne)
  cases hs : walk true r.rejectMask start r.slots with
  | rollback why log =>
    exact False.elim (h (by rw [abortAll _ he hv _ _ hs]; rfl))
  | ready d =>
    have nz : d.sql ≠ 0 := by
      intro e
      exact h (by simp [align,he,hv,hs,finish,e,keep])
    obtain ⟨path,done⟩ := legalTrace hs
    have final : Reanalyzed r.rejectMask d := done.resolve_left (fun eq => nz (by rw [eq]; rfl))
    have hex : align true r = ⟨d.sql,.applied,d.checkedQueries,1,.rows⟩ := by
      simp [align,he,hv,hj,hs,finish,observe,nz]
    rw [hex]
    exact ⟨he,hv,hj,rfl,rfl,rfl,final.1,final.2,path⟩

/-! Concrete multi-replacement witnesses. The two different slots both
start from f.z. Each successful second proposal must preserve the first
accepted change, never a rejected one. -/
def rejectFirst := {sample with
  slots := two .empty .rows .rows .empty .rows .empty
  rejectMask := 8} -- proposal 3 (a,z) fails, try 6 (b,z), then 7 (b,a)

def rejectSecond := {sample with
  slots := two .empty .rows .empty .empty .rows .rows
  rejectMask := 16} -- proposal 4 (a,a) fails, try 5 (a,b)

def noSecond := {sample with
  slots := two .empty .rows .empty .empty .empty .empty}

theorem accumulatedValidation :
    align true rejectFirst = ⟨7,.applied,[0,3,6,7],1,.rows⟩ ∧
    align true rejectSecond = ⟨5,.applied,[0,3,4,5],1,.rows⟩ ∧
    align true noSecond = keep .unchanged [0,3] ∧
    align true {sample with joint := .empty} = keep .unchanged [0,3,5] 1 := by
  decide

theorem malformedReceipt :
    align false {sample with joint := .badFlag} = ⟨5,.applied,[0,3,5],1,.rows⟩ ∧
    align true {sample with joint := .badFlag} = keep .failed [0,3,5] 1 := by
  decide

theorem failedSecondProbe :
    let r := {sample with slots := two .empty .rows .empty .empty .slow .rows}
    align false r = ⟨5,.applied,[0,3,5],1,.rows⟩ ∧
    align true r = keep .timeout [0,3] := by
  decide

theorem duplicateObservation :
    let r := {sample with beaver := true, recheck := .sql}
    align false r = ⟨5,.applied,[0,3,5],2,.sql⟩ ∧
    align true r = ⟨5,.applied,[0,3,5],1,.rows⟩ := by
  decide

/-- The revised BEAVER wrapper never consumes a second observation.
Its result under a fixed input is independent of that unused field. -/
theorem recheckIrrelevant (r : Request) (f : Reply) :
    align true {r with recheck := f} = align true r := rfl

theorem apiBeaverSame (r : Request) :
    align true {r with beaver := false} = align true {r with beaver := true} := rfl

#guard (align true sample).wire == "5,applied,035,1"
#guard (align true rejectFirst).wire == "7,applied,0367,1"
#guard (align true rejectSecond).wire == "5,applied,0345,1"
#guard (align true noSecond).wire == "0,unchanged,03,0"
#guard (align true {sample with initial := .rows}).wire == "0,skipped,-,0"
#guard (align true {sample with valid := false}).wire == "0,static_errors,0,0"
#guard (align true {sample with rejectMask := 32}).wire == "0,unchanged,035,0"
#guard (align true {sample with joint := .sql}).wire == "0,unchanged,035,1"
#guard (align true {sample with joint := .timeout}).wire == "0,timeout,035,1"
#guard (align true {sample with joint := .conflict}).wire == "0,failed,035,1"
#guard (align true {sample with joint := .raised}).wire == "0,failed,035,1"
#guard (align true {sample with slots := []}).wire == "0,unchanged,0,0"
#guard corpus.length == 918

/-! Completeness relative to the fixed candidate order, compatibility
decisions and observation script. This is not a search over alternative
combinations after a joint result is empty. -/
theorem choiceExists {mask after : Nat} {d : Draft} {cs : List (Nat × Reply)}
    (h : First mask d.sql after cs) :
    ∃ next, choose true mask d cs = .ready next ∧ next.sql = after := by
  obtain ⟨prior,delta,rest,rfl,allowed,hafter,htest⟩ := h
  induction prior generalizing d with
  | nil =>
    subst after
    refine ⟨⟨d.sql+delta,d.checkedQueries ++ [d.sql+delta]⟩,?_,rfl⟩
    simp [choose,observe,htest]
  | cons head prior ih =>
    obtain ⟨n,f⟩ := head
    have h₀ := allowed (n,f) List.mem_cons_self
    have ht : ∀ c ∈ prior, Skippable mask d.sql c :=
      fun c hc => allowed c (List.mem_cons_of_mem _ hc)
    change f = .empty ∨ f = .sql ∨ (f = .rows ∧ mask.testBit (d.sql+n) = true) at h₀
    rcases h₀ with rfl | rfl | ⟨rfl,blocked⟩
    · simpa only [List.cons_append,choose,observe] using ih (d := d) ht hafter
    · simpa only [List.cons_append,choose,observe] using ih (d := d) ht hafter
    · let d' := {d with checkedQueries := d.checkedQueries ++ [d.sql+n]}
      simpa only [List.cons_append,choose,observe,blocked,if_true,d'] using ih (d := d') ht hafter

theorem stepExists {mask after : Nat} {d : Draft} {s : Slot}
    (h : Legal mask d.sql after s) :
    ∃ next, advance true mask d s = .ready next ∧ next.sql = after := by
  rcases h with ⟨o,eq⟩ | ⟨o,first⟩
  · exact ⟨d,by simp [advance,observe,o],eq⟩
  · simpa only [advance,observe,o] using choiceExists (d := d) first

theorem traceExists {mask before after : Nat} {slots : List Slot}
    (h : Trace mask before slots after) (d : Draft) (hd : d.sql = before) :
    ∃ next, walk true mask d slots = .ready next ∧ next.sql = after := by
  induction h generalizing d with
  | nil => exact ⟨d,rfl,hd⟩
  | cons legal _ ih =>
    rw [← hd] at legal
    obtain ⟨middle,hs,eq⟩ := stepExists (d := d) legal
    obtain ⟨next,hw,ha⟩ := ih middle eq
    exact ⟨next,by simp only [walk,hs,hw],ha⟩

theorem publicationExact (r : Request) (id : Nat) (nz : id ≠ 0) :
    (align true r).sql = id ↔
      r.initial = .empty ∧ r.valid = true ∧ r.joint = .rows ∧ Trace r.rejectMask 0 r.slots id := by
  constructor
  · intro eq
    obtain ⟨he,hv,hj,_,_,_,_,_,path⟩ := published r (by rw [eq]; exact nz)
    exact ⟨he,hv,hj,eq ▸ path⟩
  · rintro ⟨he,hv,hj,path⟩
    obtain ⟨d,hw,hd⟩ := traceExists path start rfl
    simp [align,he,hv,hj,hw,finish,hd,nz,observe]

/-! Standalone correct_sql_using_schema (checked_empty omitted). Unlike
the API, this function must establish emptiness by executing the original
query locally. None represents an uncaught executor exception on the
archived path. The API already holds an observation and passes it down. -/
def direct (checked : Bool) (r : Request) : Option Nat :=
  if checked && (!r.valid || observe true r.initial != .miss) then some 0
  else
    let d := if checked then start else ⟨0,[]⟩
    let out := finish checked r.joint (walk checked r.rejectMask d r.slots)
    if !checked && (out.status == .timeout || out.status == .failed) then none
    else some out.sql

/-- For the same initial observation, standalone and API calls deliver
the same SQL. They need not make the same number of original-query calls. -/
theorem directAgreement (r : Request) :
    direct true r = some (align true r).sql := by
  cases hi : r.initial <;> cases hv : r.valid <;>
    simp [direct,align,hi,hv,observe,keep]

theorem directExact (r : Request) (id : Nat) (nz : id ≠ 0) :
    direct true r = some id ↔
      r.initial = .empty ∧ r.valid = true ∧ r.joint = .rows ∧ Trace r.rejectMask 0 r.slots id := by
  rw [directAgreement,Option.some.injEq,publicationExact r id nz]

/-- SQLite witness: t(a,b,z) = [(0,0,1),(0,2,3)], WHERE f.z=1 OR f.z=2.
The original result is [1]. Replacing only the second f.z with f.b
adds 3 to the result. An already nonempty disjunction must be preserved. -/
def disjunction : Request := {sample with
  initial := .rows
  slots := two .rows .empty .empty .empty .empty .rows}

theorem standaloneBypass :
    direct false disjunction = some 2 ∧ direct true disjunction = some 0 ∧
    direct false {sample with joint := .timeout} = none ∧
    direct true {sample with joint := .timeout} = some 0 := by
  decide

#guard direct true sample == some 5
#guard direct true {sample with initial := .conflict} == some 0
#guard direct true {sample with valid := false} == some 0
#guard direct true {sample with slots := two .empty .rows .empty .empty .raised .rows} == some 0

end EngineeringAlignmentLoop
