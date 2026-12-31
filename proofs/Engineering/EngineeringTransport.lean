import Transport

/-!
Engineering transport of scoped diagnostic keys.

The input to the Python monitor is the set of raw actionable keys after
filtering warnings and deduplicating repeated reports. Only an independently
matched lift supplies pairs. The SQL checker and the execution service
supply frameOK and execOK. SQL ids record exact versioned sources and
candidate targets. Candidate ids in this corpus have distinct state keys
unless explicitly replayed. The zero-to-zero execution-only exception, retry
counters and reason-cache are outside this static transport adapter.

The legacy path compares an incoming report to the current diagnostics only
after alias normalization. The checked path additionally compares the raw
snapshot. Both paths install only the monitor's own staged map. The frozen
path wraps PostSQLFix.Transport.commit with the same external guards as the
checked path. It does not interpret SQL tokens or invent lift witnesses.
-/

set_option autoImplicit false
namespace EngineeringTransport

abbrev Snapshot := PostSQLFix.Transport.Snapshot
abbrev Names := PostSQLFix.Transport.Map
abbrev Keys := Finset Nat
abbrev Matches := List (Nat × Nat)

structure Session where
  current : Nat
  seen : Keys
  committed : Snapshot

structure Attempt where
  source : Nat
  target : Nat
  reported : Keys
  candidate : Keys
  frameOK : Bool
  execOK : Bool
  witnesses : Matches

inductive Mode where
  | legacy | checked | frozen
  deriving Repr, DecidableEq

def openSession (initial : Keys) : Session :=
  ⟨0,{0},⟨initial,fun _ => none,∅⟩⟩

def lookup (m : Names) (k : Nat) : Nat := (m k).getD k
def active (m : Names) (raw : Keys) : Keys := raw.image (lookup m)

/-- Python setdefault followed by the conflict check. Existing locks cannot
be replaced by another key. No chain of aliases is chased. -/
def lock (m : Names) (x k : Nat) : Option Names :=
  if (m x).getD k = k then some (fun y => if y = x then some k else m y)
  else none

def stageOne (s : Snapshot) (w : Keys) (m : Names) (pair : Nat × Nat) : Option Names := do
  let (a,b) := pair
  if a ∉ s.raw || b ∉ w then none
  else
    let k := lookup s.names a
    let next ← lock m a k
    if b ∈ s.history then none else lock next b k

/-- candidate_lift_bindings: work on a temporary alias map and check the
stability of the entire previously committed source, not just the witnesses. -/
def staged (s : Snapshot) (w : Keys) (ps : Matches) : Option Names := do
  let fresh ← ps.foldlM (stageOne s w) s.names
  if ∀ x ∈ s.raw, lookup fresh x = lookup s.names x then some fresh else none

/-- assess and record_step. Python compares the old snapshot using its old
map. The candidate uses the staged map. The candidate is never installed
inside this function. The history test happens either in staging or in
assess, depending on whether a lift is present. -/
def monitor (s : Snapshot) (w : Keys) (ps : Matches) : Option Snapshot := do
  let next ← staged s w ps
  let before := active s.names s.raw
  let after := active next w
  if ¬ Disjoint after s.history then none
  else if after.card ≥ before.card then none
  else some ⟨w,next,s.history ∪ (before \ after)⟩

def freshSource (mode : Mode) (s : Session) (a : Attempt) : Bool :=
  s.current == a.source &&
    match mode with
    | .legacy =>
      active s.committed.names a.reported == active s.committed.names s.committed.raw
    | .checked | .frozen => a.reported == s.committed.raw

/-- Simulate _verify_repair_candidate. Staleness and SQL replay are tested
before analysis. A failed frame or terminal execution discards a valid
temporary state. Partial edits carry no SQL execution requirement. -/
def verify (mode : Mode) (s : Session) (a : Attempt) : Option Snapshot := do
  if !freshSource mode s a || a.target == s.current || a.target ∈ s.seen then none
  else
    let next ← match mode with
      | .frozen => PostSQLFix.Transport.commit s.committed a.candidate a.witnesses
      | _ => monitor s.committed a.candidate a.witnesses
    if !a.frameOK then none
    else if active next.names next.raw = ∅ ∧ !a.execOK then none
    else some next

def advance (mode : Mode) (s : Session) (a : Attempt) : Bool × Session :=
  match verify mode s a with
  | none => (false,s)
  | some next => (true,⟨a.target,insert a.target s.seen,next⟩)

def run (mode : Mode) (s : Session) (events : List Attempt) : Session :=
  events.foldl (fun current a => (advance mode current a).2) s

theorem lockExact (m : Names) (x k : Nat) :
    lock m x k = PostSQLFix.Transport.lock m x k := by
  cases h : m x with
  | none => simp [lock,PostSQLFix.Transport.lock,h]
  | some y =>
    by_cases he : y = k
    · subst y
      simp only [lock,h,Option.getD_some,if_true,PostSQLFix.Transport.lock,Option.some.injEq]
      funext z
      by_cases hz : z = x
      · simp [hz,h]
      · simp [hz]
    · simp [lock,h,PostSQLFix.Transport.lock,he]

theorem stageExact (s : Snapshot) (w : Keys) (ps : Matches) (m : Names) :
    ps.foldlM (stageOne s w) m = PostSQLFix.Transport.stage s w m ps := by
  induction ps generalizing m with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨a,b⟩ := p
    simp only [List.foldlM_cons,stageOne,PostSQLFix.Transport.stage,lockExact]
    by_cases ha : a ∈ s.raw
    · by_cases hb : b ∈ w
      · by_cases hr : b ∈ s.history
        · simp [ha,hb,hr]
        · simp [ha,hb,hr,lookup,PostSQLFix.Transport.key,ih]
          cases PostSQLFix.Transport.lock m a ((s.names a).getD a) <;> rfl
      · simp [hb]
    · simp [ha]

theorem preparationExact (s : Snapshot) (w : Keys) (ps : Matches) :
    staged s w ps = PostSQLFix.Transport.prepare s w ps := by
  simp only [staged,PostSQLFix.Transport.prepare,stageExact]
  rfl

theorem monitorExact (s : Snapshot) (w : Keys) (ps : Matches) :
    monitor s w ps = PostSQLFix.Transport.commit s w ps := by
  unfold monitor PostSQLFix.Transport.commit
  rw [preparationExact]
  cases PostSQLFix.Transport.prepare s w ps with
  | none => rfl
  | some m =>
    have he : lookup = PostSQLFix.Transport.key := rfl
    simp only [Option.bind_eq_bind,Option.bind_some,active,he,
      PostSQLFix.Transport.active,PostSQLFix.Transport.keys]
    split_ifs <;> first | rfl | grind

theorem decisionExact (s : Session) (a : Attempt) :
    verify .checked s a = verify .frozen s a := by
  simp only [verify,monitorExact]
  rfl

theorem stepExact (s : Session) (a : Attempt) :
    advance .checked s a = advance .frozen s a := by
  simp only [advance,decisionExact]

theorem runExact (s : Session) (events : List Attempt) :
    run .checked s events = run .frozen s events := by
  simp only [run,stepExact]

theorem rejectAtomic (mode : Mode) (s : Session) (a : Attempt)
    (hr : (advance mode s a).1 = false) : (advance mode s a).2 = s := by
  unfold advance at *
  split at hr <;> simp_all

theorem staleReport (s : Session) (a : Attempt) (hr : a.reported ≠ s.committed.raw) :
    advance .checked s a = (false,s) := by
  simp [advance,verify,freshSource,hr]

/-! Six-bit fixtures. All statements above concern arbitrary finite key sets.
Raw keys are numbered 0 through 5. An absent lock has digit 0 and an
explicit lock to k has digit k+1 at bit offset 3*raw. In particular, this
preserves the distinction between no lock and an explicit identity lock. -/
def slots := List.range 6

def decode (mask : Nat) : Keys := (slots.filter mask.testBit).toFinset
def encode (ks : Keys) : Nat :=
  slots.foldl (fun acc i => if i ∈ ks then acc + 2^i else acc) 0

def aliasCode (m : Names) : Nat :=
  slots.foldl (fun acc i =>
    match m i with
    | none => acc
    | some key => acc + (key+1) * 2^(3*i)) 0

def trial (source target reported candidate : Nat) (ps : Matches := [])
    (frameOK := true) (execOK := true) : Attempt :=
  ⟨source,target,decode reported,decode candidate,frameOK,execOK,ps⟩

def first : Attempt := trial 0 1 15 28 [(0,4)]
def second : Attempt := trial 1 2 28 40 [(4,5)]
def third : Attempt := trial 2 3 40 8
def stale : Attempt := trial 1 2 13 8

structure Case where
  label : String
  initial : Nat
  events : List Attempt

def edgeCases : List Case :=
  [⟨"stale_renamed",15,[first,stale,trial 1 3 28 8]⟩,
   ⟨"stale_union",15,[first,trial 1 2 29 8]⟩,
   ⟨"stale_second_rename",15,[first,second,trial 2 3 24 8]⟩,
   ⟨"stale_orig_after_two",15,[first,second,trial 2 3 9 8]⟩,
   ⟨"stale_source",15,[first,trial 0 2 28 8,second]⟩,
   ⟨"stale_diagnostic",15,[first,trial 1 2 12 8,second]⟩,
   ⟨"cycle",15,[first,trial 1 0 28 8,second]⟩,
   ⟨"repeat",15,[first,trial 1 1 28 8,second]⟩,
   ⟨"frame_rollback",15,[{first with frameOK := false},first,second]⟩,
   ⟨"failed_execution",15,[first,second,third,trial 3 4 8 0 [] true false,trial 3 4 8 0]⟩,
   ⟨"partial_no_execution",15,[{first with execOK := false},second,third]⟩,
   ⟨"competing_destinations",15,[trial 0 1 15 28 [(0,4),(1,4)],first]⟩,
   ⟨"lock_preserved",15,[first,trial 1 2 28 9 [(2,0)],second]⟩,
   ⟨"terminal",15,[trial 0 1 15 0,trial 1 2 0 0]⟩,
   ⟨"retired_original",31,[trial 0 1 31 60 [(0,5)],trial 1 2 60 12,trial 2 3 12 1]⟩,
   ⟨"retired_alias",31,[trial 0 1 31 60 [(0,5)],trial 1 2 60 12,trial 2 3 12 32]⟩,
   ⟨"novel_nonregression",31,[trial 0 1 31 38,trial 1 2 38 34]⟩,
   ⟨"unwitnessed_name",15,[first,trial 1 2 28 40 [(0,5)]]⟩,
   ⟨"two_moves",15,[first,second,third,trial 3 4 8 0]⟩,
   ⟨"active_destination",15,[trial 0 1 15 2 [(0,1)]]⟩]

def series : List (List Attempt × Nat) :=
  [([],15),([first],28),([first,second],40),([first,second,third],8)]

def plans : List Matches :=
  [[],[(0,4)],[(4,5)],[(2,4)],[(0,4),(2,4)],[(2,4),(0,4)],[(4,5),(4,5)]]

def sweep : List Case :=
  series.flatMap fun (prior,raw) =>
    (List.range 64).flatMap fun w =>
      plans.zipIdx.map fun (ps,index) =>
        let src := prior.length
        ⟨s!"sweep_{src}_{w}_{index}",15,prior ++ [trial src (src+1) raw w ps]⟩

def corpus := edgeCases ++ sweep

def witnessText (ps : Matches) : String :=
  if ps.isEmpty then "-"
  else String.intercalate "+" (ps.map fun (a,b) => s!"{a}:{b}")

def attemptText (a : Attempt) : String :=
  String.intercalate "," (([a.source,a.target,encode a.reported,encode a.candidate,
                            a.frameOK.toNat,a.execOK.toNat].map toString) ++ [witnessText a.witnesses])

def stateText (accepted : Bool) (s : Session) : String :=
  let snap := s.committed
  String.intercalate "," ([accepted.toNat,s.current,encode snap.raw,
                            encode (active snap.names snap.raw),encode snap.history,
                            aliasCode snap.names].map toString)

def trace (mode : Mode) (s : Session) : List Attempt → List String
  | [] => []
  | a :: rest =>
    let (ok,next) := advance mode s a
    stateText ok next :: trace mode next rest

def result (mode : Mode) (c : Case) :=
  String.intercalate ";" (trace mode (openSession (decode c.initial)) c.events)

/-- TSV columns: label, initial raw mask, attempts, legacy, checked, frozen.
Attempts and results are semicolon-separated. An attempt consists of
source SQL, target SQL, reported raw mask, candidate raw mask, frameOK,
execOK, witnesses. A result consists of accepted, current SQL, raw mask,
active mask, history mask, alias code. -/
def dump : IO Unit :=
  for c in corpus do
    IO.println (String.intercalate "\t" [c.label,toString c.initial,
      String.intercalate ";" (c.events.map attemptText),result .legacy c,
      result .checked c,result .frozen c])

#guard corpus.length == 1812
#guard result .checked ⟨"first",15,[first]⟩ == "1,1,28,13,2,4097"
#guard result .checked ⟨"moves",15,[first,second]⟩ == "1,1,28,13,2,4097;1,2,40,9,6,36865"
#guard result .checked ⟨"stale",15,[first,stale]⟩ == "1,1,28,13,2,4097;0,1,28,13,2,4097"
#guard result .legacy ⟨"stale",15,[first,stale]⟩ == "1,1,28,13,2,4097;1,2,8,8,7,4097"

theorem staleSource (mode : Mode) (s : Session) (a : Attempt)
    (hs : a.source ≠ s.current) : advance mode s a = (false,s) := by
  simp [advance,verify,freshSource,Ne.symm hs]

theorem replayRejected (mode : Mode) (s : Session) (a : Attempt)
    (ht : a.target ∈ s.seen) : advance mode s a = (false,s) := by
  simp [advance,verify,ht]

theorem failedFrame (mode : Mode) (s : Session) (a : Attempt)
    (hf : a.frameOK = false) : advance mode s a = (false,s) := by
  cases mode <;> simp [advance,verify,hf]

/-- A failed execution of a statically clean SQL must discard both the
staged alias map and the tentative history update. -/
theorem failedTerminal (mode : Mode) (s : Session) (a : Attempt)
    (hc : a.candidate = ∅) (he : a.execOK = false) :
    advance mode s a = (false,s) := by
  have h : verify mode s a = none := by
    unfold verify
    split
    · rfl
    · cases mode <;> simp only [monitorExact,hc]
      all_goals
        unfold PostSQLFix.Transport.commit
        cases PostSQLFix.Transport.prepare s.committed ∅ a.witnesses
        · rfl
        · by_cases hp : (PostSQLFix.Transport.active s.committed).Nonempty
          · simp [PostSQLFix.Transport.keys,active,he,hp]
          · simp [PostSQLFix.Transport.keys,he,hp]
  simp [advance,h]

def moved := (advance .checked (openSession (decode 15)) first).2

theorem staleAliasWitness :
    active moved.committed.names stale.reported =
      active moved.committed.names moved.committed.raw ∧
    stale.reported ≠ moved.committed.raw ∧
    (advance .legacy moved stale).1 = true ∧
    (advance .checked moved stale).1 = false := by
  decide +kernel

/-- No comparison of canonical reports alone can implement exact raw
freshness after the same binding changes scope. This does not erase the
canonical identity used for historical regression checking. -/
theorem noCanonicalFreshness :
    ¬ ∃ fresh : Keys → Bool, ∀ r,
      (fresh (active moved.committed.names r) = true ↔ r = moved.committed.raw) := by
  rintro ⟨fresh,h⟩
  have hs := h stale.reported
  rw [staleAliasWitness.1] at hs
  exact staleAliasWitness.2.1 (hs.mp ((h _).mpr rfl))

end EngineeringTransport
