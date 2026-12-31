import Proofs

/-! A deployment can stop on a global cap, a cap on commits, or a
voluntary refusal before it reaches a kernel terminal cursor. Only a
prefix of the frozen execution is used in that case. The paper's
per-state K and its terminal predicate retain their original meaning. -/
set_option autoImplicit false
namespace EngineeringPrefix
open PostSQLFix

variable {Q Key Op Hint Obl : Type}
variable [DecidableEq Key] [DecidableEq Op]
variable (E : Env Q Key Op Hint) (S : Spec Q Key Op Obl)

theorem prefixExecution {K : Nat} {c d : Cursor Q Key} {es : List (Event Q Key Op Hint)}
    (h : Execution E K c es d) (n : Nat) :
    ∃ u, Execution E K c (es.take n) u := by
  induction h generalizing n with
  | nil c => exact ⟨c,by simp [Execution.nil]⟩
  | @cons c d f e es hen comp _ ih =>
    cases n with
    | zero => exact ⟨c,Execution.nil c⟩
    | succ n =>
      obtain ⟨u,hu⟩ := ih n
      exact ⟨u,Execution.cons hen comp hu⟩

theorem safeCut [DecidableEq Q] [DecidableEq Hint] (sound : P2 E S)
    (K : Nat) (q : Q) (v : Finset Key) (p : Proposer Q Key Op Hint) (z : Result Q Key Op Hint)
    (initOK : E.analyze q = some v) (whole : run E K q p = some z) (n : Nat) :
    let es := z.log.take n
    ∃ u, replayFrom E K (init q v) es = some u ∧
      Trace E S K (init q v) es u ∧ WF E u.state ∧
      u.state.H = seen v es \ u.state.V ∧
      es.length + fuel K u ≤ K * v.card ∧
      countAccept es + u.state.V.card ≤ v.card := by
  have rt := PostSQLFix.Proofs.Final.runtime1_holds E S sound
  obtain ⟨u,exec⟩ := prefixExecution E (rt.1 K q v p z initOK whole) n
  have wf : WF E (init q v).state := ⟨initOK, by simp [init]⟩
  obtain ⟨tr,finalWF,_⟩ := rt.2.1 K _ _ _ wf exec
  have bounds := PostSQLFix.Proofs.Final.traceBound_holds E S _ _ _ _ tr
  refine ⟨u,PostSQLFix.Proofs.replayFrom_of_execution E exec,tr,finalWF,?_,?_,bounds.2⟩
  · exact (rt.2.2.1 K q v _ _ initOK tr).1
  · simpa [fuel,init] using bounds.1

open PostSQLFix.Binding PostSQLFix.Contracts

def start := Batch.q0
def half := applyEdit start Batch.a

def response (symbol : Char) : Reply Query Bool :=
  match symbol with
  | 'a' => .candidate half false
  | 'b' => .candidate Batch.good false
  | 'x' => .candidate {half with threshold := 2} false
  | 'r' => .candidate start false
  | _ => .invalid

def scripted (xs : List Char) : Proposer Query Binding.Key Edit Bool :=
  fun _ log => response (xs[log.length]?.getD 'm')

def mask (v : Finset Binding.Key) : Nat :=
  let m := (decide (.unbound start.first ∈ v)).toNat +
    2 * (decide (.unbound start.second ∈ v)).toNat
  if v ⊆ {Binding.Key.unbound start.first, Binding.Key.unbound start.second} then m else 99

def wire (k cap limit : Nat) (text : String) : String := Id.run do
  let xs := text.toList
  let some z := run environment k start (scripted xs) | return "analysis failed"
  let initial := init start (violations start)
  let mut c := initial
  let mut stamps := []
  let mut reason := ""
  let mut commits := 0
  for (e,i) in z.log.zipIdx do
    if cap != 0 && i ≥ cap || commits ≥ limit then break
    c := recordedNext c e
    let ok := c.j == 0
    commits := commits + ok.toNat
    stamps := stamps ++ [s!"{ok.toNat}:{mask c.state.V}:{mask c.state.H}:{c.j}"]
    if xs[i]? == some 'g' then
      reason := "abstained"
      break
  let prefixLog := z.log.take stamps.length
  if replayFrom environment k initial prefixLog != some c then return "bad prefix"
  if reason == "" then
    reason := if c.state.V == ∅ then "success"
      else if cap != 0 && stamps.length ≥ cap then "k_max"
      else if c.j == k then "state_limit" else "iteration_limit"
  let terminal := c.state.V == ∅ || c.j == k
  return String.intercalate "\t" [toString k,toString cap,toString limit,text,reason,
    toString terminal.toNat,String.intercalate ";" stamps]

def dump : IO Unit := do
  for k in [1,2,5] do
    for cap in [0,1,2,4,5,8] do
      for limit in [1,2] do
        for plan in ["ab","xab","ag","armmb","axxxx","g","mmmm","xmaab"] do
          IO.println (wire k cap limit plan)

#guard wire 5 5 2 "axxxx" == "5\t5\t2\taxxxx\tk_max\t0\t1:2:1:0;0:2:1:1;0:2:1:2;0:2:1:3;0:2:1:4"
#guard wire 5 0 1 "ab" == "5\t0\t1\tab\titeration_limit\t0\t1:2:1:0"
#guard wire 5 0 2 "ab" == "5\t0\t2\tab\tsuccess\t1\t1:2:1:0;1:0:3:0"
#guard wire 5 0 2 "g" == "5\t0\t2\tg\tabstained\t0\t0:3:0:1"

end EngineeringPrefix
