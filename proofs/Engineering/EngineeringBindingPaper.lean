import Proofs

/-! Executable differential tests against the paper's actual environment.
The singleton traces below call the frozen run, advance and replay functions.
Batch cases separately use the proved simultaneous checker. The wire format
contains SQL, the exact sets V and H, and the retry counter after every reply.
A supplied SQL string is never used to infer a Lean acceptance decision. -/
set_option autoImplicit false
namespace EngineeringBindingPaper
open PostSQLFix PostSQLFix.Binding PostSQLFix.Contracts

abbrev Session := Result Query Key Edit Bool
abbrev Log := List (Event Query Key Edit Bool)

/-- The paper's consistency and termination results apply to every complete
trace exported by this adapter. They require no trusted LLM assumptions. -/
theorem paperRun (k : Nat) (q : Query) (p : Proposer Query Key Edit Bool) (z : Session)
    (ok : run environment k q p = some z) :
    Trace environment specification k (init q (violations q)) z.log z.last ∧
    replay environment k q z = true ∧
    Terminal k z.last z.tag ∧ z.log.length ≤ (violations q).card * k ∧
    (z.tag = .clean → ∀ s, Bound (atSite z.last.state.q s)) := by
  obtain ⟨z',hz,ex,_,terminal,_,limit⟩ :=
    PostSQLFix.Proofs.Final.runtime2_holds environment k q (violations q) p rfl
  have eq := Option.some.inj (hz.symm.trans ok)
  subst z'
  have wf : WF environment (init q (violations q)).state := ⟨rfl, by simp [init]⟩
  have safety := PostSQLFix.Proofs.Final.runtime1_holds environment specification
    PostSQLFix.Binding.Proofs.p2
  refine ⟨(safety.2.1 k _ _ _ wf ex).1, ?_, terminal, limit, ?_⟩
  · exact PostSQLFix.Proofs.Final.k2a_holds environment k q p z ok
  · exact PostSQLFix.Proofs.Final.binding_acceptance.2.2 k q p z ok

theorem batchFrame (q t : Query) (es : List Edit) (ok : Batch.accepts q t es = true) :
    SlotPlan slots q t es.toFinset ∧ t.threshold = q.threshold ∧
    (violations t).card < (violations q).card := by
  have slot := ((Batch.Proofs.exactChecker q t es).mp ok).2
  have fixed := slot.2 .threshold (by
    rintro ⟨op,_,v,i,e,_,_⟩
    cases e)
  have same : t.threshold = q.threshold := by
    simpa [slots,Binding.read] using fixed
  simp only [Batch.accepts,Bool.and_eq_true,decide_eq_true_eq] at ok
  refine ⟨slot,same,?_⟩
  rw [← ok.2]
  exact (Batch.Proofs.netEffect q es ok.1).2.2.2

def refSQL (r : Ref) : String :=
  (match r.qualifier with
   | none => ""
   | some .floor => "f."
   | some .building => "b.") ++ r.column

def sql (q : Query) : String :=
  s!"SELECT {refSQL q.first}, {refSQL q.second} FROM floors AS f " ++
    s!"JOIN buildings AS b ON f.building_id=b.id WHERE {refSQL q.filterCol}>{q.threshold}"

def basis : List Ref :=
  [original.first,⟨none,"id"⟩,⟨some .building,"floor_no"⟩,⟨some .building,"building_id"⟩]

def names (v : Finset Key) : String :=
  let found := basis.filter fun r => decide (.unbound r ∈ v)
  if found.length != v.card then "unknown-key"
  else if found.isEmpty then "-"
  else String.intercalate "," (found.map refSQL)

def stamp (accepted : Bool) (active history : Finset Key) (j : Nat) : String :=
  String.intercalate ":" [if accepted then "A" else "R",names active,names history,toString j]

def scriptOf (xs : List Query) : Proposer Query Key Edit Bool :=
  fun c log => .candidate (xs[log.length]?.getD c.state.q) (log.length % 2 == 0)

def serialWire (k : Nat) (q : Query) (xs : List Query) : String := Id.run do
  let some z := run environment k q (scriptOf xs) | return "initial analysis failed"
  if !replay environment k q z then return "paper replay failed"
  let mut c := init q (violations q)
  let mut proposals := []
  let mut stamps := []
  for event in z.log do
    let .candidate t _ := event.reply | return "unexpected malformed reply"
    let (e,d) := advance environment c event.reply
    if e != event then return "kernel mismatch"
    stamps := stamps ++ [stamp (d.j == 0) d.state.V d.state.H d.j]
    proposals := proposals ++ [sql t]
    c := d
  if c != z.last then return "final cursor mismatch"
  let tag := if z.tag == .clean then "clean" else "exhausted"
  let row := String.intercalate ";" stamps
  return String.intercalate "\t" ([tag,toString k,sql q,names (violations q),row,row] ++ proposals)

def batchWire (q t : Query) (es : List Edit) (oldAllows : Bool) : String :=
  let v := violations q
  let w := violations t
  let ok := Batch.accepts q t es
  let result := fun allowed =>
    if allowed then stamp true w (v \ w) 0 else stamp false v ∅ 1
  String.intercalate "\t" ["batch","1",sql q,names v,result oldAllows,result ok,sql t]

def triple : Query := ⟨original.first,⟨some .building,"floor_no"⟩,⟨some .building,"building_id"⟩,1⟩
def x : Edit := ⟨triple.first,.building⟩
def y : Edit := ⟨triple.second,.floor⟩
def z : Edit := ⟨triple.filterCol,.floor⟩
def orders := [[x,y,z],[x,z,y],[y,x,z],[y,z,x],[z,x,y],[z,y,x]]

def gradual (q : Query) (edits : List Edit) (j : Nat) : List Query :=
  match edits with
  | [] => []
  | e :: tail =>
    let t := applyEdit q e
    List.replicate j {t with threshold := 99} ++ [t] ++ gradual t tail j

def sessions : List String :=
  let repeated : Query := ⟨original.first,original.first,original.first,1⟩
  let all := Batch.applyAll triple [x,y,z]
  let u := Batch.applyAll Batch.q0 [Batch.a,Batch.b]
  let split := {u with filterCol := target Batch.conflict}
  [serialWire 2 original [overreach,repaired],
   serialWire 1 original [overreach,repaired],
   serialWire 2 repeated [{repeated with first := repaired.first},applyEdit repeated x],
   serialWire 3 Batch.q0 [applyEdit Batch.q0 Batch.b, Batch.good],
   serialWire 3 Batch.q0 [applyEdit Batch.q0 Batch.a, Batch.good],
   batchWire Batch.q0 Batch.good [Batch.a,Batch.b,Batch.a] true,
   batchWire Batch.q0 split [Batch.a,Batch.b,Batch.conflict] false,
   batchWire Batch.q0 {u with threshold := 2} [Batch.a,Batch.b] false,
   batchWire original {repaired with first := original.second} [x] true,
   batchWire triple {all with second := original.second} [x,y,z] true,
   batchWire repeated ⟨original.second,original.second,original.second,1⟩ [x] true] ++
  orders.flatMap fun edits =>
    [batchWire triple all edits true] ++
    [1,2,3,5].flatMap fun k => [0,1,2,4].map fun j =>
      serialWire k triple (gradual triple edits j)

#guard Batch.accepts Batch.q0 Batch.good [Batch.a,Batch.b]
#guard !Batch.accepts original {repaired with first := original.second} [x]
#guard (run environment 2 original (scriptOf [overreach,repaired])).any
  (fun s => s.tag == .clean && s.log.length == 2)
#guard (run environment 1 original (scriptOf [overreach,repaired])).any
  (fun s => s.tag == .exhausted && s.last.j == 1)

def dump : IO Unit := do
  for row in sessions do IO.println row

end EngineeringBindingPaper
