import Proofs
import Lean.Data.Json

/-!
Replay of the per-attempt observations from beaver/trace_core.py. The alphabet
is the set of canonical diagnostic IDs in one session. A plan in this projection
records exactly the retired keys. A refused proposal is an opaque rejection:
we check its lack of effect, not whether it deserved refusal. SQL contracts,
the derivation of raw keys and the actual engine verdict are separate checks.
-/
set_option autoImplicit false
namespace EngineeringObserved
open PostSQLFix

abbrev Keys := Finset Nat
abbrev C := Cursor Keys Nat
abbrev Evt := Event Keys Nat Nat Unit

def model : Env Keys Nat Nat Unit where
  analyze v := some v
  candidateOps v := v
  enumerate v w _ := [v \ w]
  planCheck v w l := decide (l = v \ w)

def contract : Spec Keys Nat Nat Nat where
  obligation _ _ := True
  holds v x := x ∉ v
  key _ x := x
  planRel v w l := l.Nonempty ∧ ∀ x, x ∈ l ↔ x ∈ v ∧ x ∉ w

theorem exact : P2 model contract := by
  intro v w l h
  have hl : l = v \ w := of_decide_eq_true h.2.2
  refine ⟨h.1, ?_⟩
  simp [hl]

theorem occurrence : T2 model contract :=
  (Proofs.Final.runtime1_holds model contract exact).2.2.2.1

structure Observation where
  state : Nat
  attempt : Nat
  accepted : Bool
  active : List Nat
  retired : List Nat
  cursor : Nat
  deriving Lean.FromJson

structure Session where
  id : String
  k : Nat
  initial : List Nat
  steps : List Observation
  published : Bool
  stop : String
  stateHit : Bool
  deriving Lean.FromJson

def Observation.next (o : Observation) : C :=
  let v := o.active.toFinset
  ⟨⟨v, v, o.retired.toFinset⟩, o.cursor⟩

def Observation.event (o : Observation) (c : C) : Evt :=
  if o.accepted then
    ⟨.candidate o.next.state.V (), .accept (c.state.V \ o.next.state.V) o.next.state⟩
  else ⟨.invalid, .reject .malformed⟩

def decode (c : C) (i : Nat) : List Observation → Option (List Evt × C)
  | [] => some ([], c)
  | o :: os => do
    guard (o.state == i && o.attempt == c.j + 1)
    guard (decide (o.active.Nodup ∧ o.retired.Nodup))
    let e := o.event c
    guard (decide (recordedNext c e = o.next))
    let (events, last) ← decode o.next (i + o.accepted.toNat) os
    return (e :: events, last)

def finalTag (s : Session) (es : List Evt) (c : C) : Bool :=
  let clean := c.state.V == ∅ && countAccept es > 0
  let full := c.state.V != ∅ && c.j == s.k
  -- A finite menu can run out on exactly the Kth rejection. The reason
  -- records the first stop; the independent budget flag records both.
  let menu := s.stop == "plans_exhausted" || s.stop == "abstained"
  s.published == clean && (s.stop == "success") == clean &&
    (s.stateHit == full && (s.stop == "state_limit" || (full && menu)) == full)

def verify (s : Session) : Option (List Evt × C) := do
  guard (s.k > 0 && decide s.initial.Nodup)
  let v := s.initial.toFinset
  let start := init v v
  let (es, c) ← decode start 0 s.steps
  guard (decide (replayFrom model s.k start es = some c))
  guard (finalTag s es c)
  return (es, c)

theorem decoded_length (c : C) (i : Nat) (os : List Observation) (es : List Evt) (d : C)
    (h : decode c i os = some (es,d)) : os.length = es.length := by
  induction os generalizing c i es with
  | nil =>
    simp [decode] at h
    simp [h.1]
  | cons o os ih =>
    simp only [decode, guard, Option.bind_eq_bind, Option.pure_def] at h
    cases htail : decode o.next (i + o.accepted.toNat) os with
    | none => simp [htail] at h
    | some p =>
      obtain ⟨tail,last⟩ := p
      have eq : o.event c :: tail = es ∧ last = d := by
        simp [htail] at h
        grind
      rw [eq.2] at htail
      rw [← eq.1]
      simp [ih _ _ _ htail]

theorem verified (s : Session) (es : List Evt) (c : C)
    (h : verify s = some (es,c)) :
    let v := s.initial.toFinset
    Trace model contract s.k (init v v) es c ∧
    c.state.H = seen v es \ c.state.V ∧ Disjoint c.state.H c.state.V ∧
    s.steps.length + fuel s.k c ≤ s.k * v.card ∧
    countAccept es + c.state.V.card ≤ v.card ∧
    (s.published = true → c.state.V = ∅ ∧ countAccept es > 0) := by
  let v := s.initial.toFinset
  have result : decode (init v v) 0 s.steps = some (es,c) ∧
      replayFrom model s.k (init v v) es = some c ∧ finalTag s es c = true := by
    unfold verify at h
    cases hx : decode (init v v) 0 s.steps with
    | none =>
      simp [v] at hx
      simp [hx, guard] at h
    | some p =>
      obtain ⟨ys,d⟩ := p
      simp [v] at hx
      simp [hx, guard] at h
      simp [v]
      grind
  have run := Proofs.execution_of_replayFrom model result.2.1
  have wf : WF model (init v v).state := ⟨rfl, by simp [init]⟩
  have rt := Proofs.Final.runtime1_holds model contract exact
  have tr := (rt.2.1 _ _ _ _ wf run).1
  have history := rt.2.2.1 _ _ _ _ _ rfl tr
  have bounds := Proofs.Final.traceBound_holds model contract _ _ _ _ tr
  refine ⟨tr, history.1, history.2, ?_, bounds.2, ?_⟩
  · rw [decoded_length _ _ _ _ _ result.1]
    simpa [init,fuel] using bounds.1
  · have ht := result.2.2
    intro hp
    simp [finalTag, hp] at ht
    exact ht.1.1

def sample : Session :=
  ⟨"prefix", 2, [0,1,2], [⟨0,1,false,[0,1,2],[],1⟩,
    ⟨0,2,true,[1,3],[0,2],0⟩, ⟨1,1,true,[3],[0,1,2],0⟩], false, "abstained", false⟩
def tie : Session := ⟨"tie",1,[0],[⟨0,1,false,[0],[],1⟩],false,"plans_exhausted",true⟩
#guard (verify tie).isSome
#guard (verify {tie with stateHit := false}).isNone
#guard (verify {tie with stop := "no_authorized_plan"}).isNone
#guard (verify {tie with k := 2, stop := "state_limit", stateHit := false}).isNone
#guard (verify sample).isSome
#guard (verify {sample with
  steps := sample.steps ++ [⟨2,1,true,[],[0,1,2,3],0⟩]
  published := true
  stop := "success"}).isSome
#guard (verify {sample with published := true}).isNone
#guard (verify {sample with k := 1}).isNone
#guard (verify {sample with steps := [⟨0,1,false,[0,1],[],1⟩]}).isNone
#guard (verify {sample with steps := [⟨0,1,false,[0,1,2],[],0⟩]}).isNone
#guard (verify {sample with steps := [⟨0,1,true,[1,3],[0],0⟩]}).isNone
#guard (verify {sample with steps := [⟨0,1,true,[1,3],[0,2],0⟩,
  ⟨1,1,true,[0],[0,1,2,3],0⟩]}).isNone
#guard (verify {sample with steps := [⟨0,1,true,[0,1,2],[],0⟩]}).isNone

end EngineeringObserved

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "Pass a JSONL trace projection")
  let mut total := 0
  let mut accepted := 0
  let mut published := 0
  let mut ids : Std.HashSet String := {}
  for line in ← IO.FS.lines file do
    let .ok s := (Lean.Json.parse line >>= Lean.fromJson? (α := EngineeringObserved.Session))
      | throw (IO.userError "Malformed observation")
    if s.k != 5 || ids.contains s.id then throw (IO.userError s!"Budget or ID mismatch at {s.id}")
    ids := ids.insert s.id
    let some (log,_) := EngineeringObserved.verify s
      | throw (IO.userError s!"Rejected trace: {s.id}")
    total := total + log.length
    accepted := accepted + PostSQLFix.countAccept log
    published := published + s.published.toNat
  if ids.isEmpty then throw (IO.userError "Empty study")
  IO.println s!"Lean replay: {ids.size} sessions, {total} attempts, {accepted} commits, {published} published"
