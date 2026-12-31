import FrontierLab.Work.TraceCheck
import Proofs.Transport.Targets

/-!
  The input is the ordered observation log of CPython. SQL strings are
  interned by exact equality. Keys here are *already transported* violation
  identities. This checker tests the state machine, not the raw-key extractor.
-/
set_option autoImplicit false
namespace Cohort
open FrontierLab Recovery PostSQLFix.Transport

structure Event where
  state : Nat
  attempt : Nat
  cursor : Nat
  accepted : Bool
  active : List Nat
  retired : List Nat
  src : Nat
  dst : Nat
  deriving Lean.FromJson

structure Log where
  initial : List Nat
  attempts : Nat
  commits : Nat
  cursor : Nat
  published : Bool
  returned : Nat
  executed : Bool
  events : List Event
  deriving Lean.FromJson

structure Point where
  state : Nat
  cursor : Nat
  sql : Nat
  seen : List Nat
  snapshot : Snapshot

def startPoint (ks : List Nat) : Point :=
  ⟨0,0,0,[0],⟨ks.toFinset, emptyMap, ∅⟩⟩

def step (p : Point) (e : Event) : Option Point := do
  guard (p.state == e.state && p.sql == e.src && e.attempt == p.cursor + 1)
  guard (decide (active p.snapshot ≠ ∅))
  guard (e.active.Nodup ∧ e.retired.Nodup)
  let q ← if e.accepted then do
      guard (e.dst ∉ p.seen)
      let t ← commit p.snapshot e.active.toFinset []
      pure (Point.mk (p.state+1) 0 e.dst (e.dst::p.seen) t)
    else pure {p with cursor:=e.attempt}
  guard (q.cursor == e.cursor)
  guard (active q.snapshot = e.active.toFinset ∧ q.snapshot.history = e.retired.toFinset)
  return q

def audit (l : Log) : Option Point := l.events.foldlM step (startPoint l.initial)
def claims (l : Log) : List TraceCheck.Claim :=
  l.events.map fun e => (e.state,e.attempt)
def cap (l : Log) : Limits := ⟨5,l.initial.length*5,l.initial.length*5⟩
def budget (l : Log) := TraceCheck.inspect (cap l) (Meter.bills [] []) (claims l)

def ok (l : Log) : Bool :=
  l.attempts == l.events.length && decide l.initial.Nodup && (budget l).isSome &&
    match audit l with
    | none => false
    | some p =>
        let publish := p.state > 0 ∧ active p.snapshot = ∅
        p.state == l.commits && p.cursor == l.cursor && l.published == decide publish &&
        l.published == l.executed && l.returned == (if l.published then p.sql else 0)

theorem billed {l : Log} (h : ok l = true) :
    TraceCheck.ordered (Meter.bills [] []) (claims l) ∧
    Meter.Fits (cap l) [] (TraceCheck.sources (claims l)) := by
  have hb : (budget l).isSome = true := by
    simp only [ok,Bool.and_eq_true] at h
    exact h.1.2
  obtain ⟨b,hb⟩ := Option.isSome_iff_exists.mp hb
  obtain ⟨hp,hn⟩ := (TraceCheck.Proof.projection _ _ _ _).mp hb
  refine ⟨hn, (Meter.Proof.feasible_intended _ _ _ ?_).mp ?_⟩
  · simp [Meter.Fits]
  · exact Option.isSome_iff_exists.mpr ⟨b,hp⟩

theorem reachable {p q : Point} {xs : List Event}
    (h : xs.foldlM step p = some q) : Reach p.snapshot q.snapshot := by
  induction xs generalizing p with
  | nil =>
    simp at h
    subst q
    exact .refl _
  | cons x xs ih =>
    rw [List.foldlM_cons] at h
    obtain ⟨m,hm,hrest⟩ := Option.bind_eq_some_iff.mp h
    have hs : Reach p.snapshot m.snapshot := by
      cases hx : x.accepted
      · simp [step,hx,Option.bind_eq_some_iff] at hm
        have ii : Reach p.snapshot p.snapshot := .refl _
        grind
      · cases hc : commit p.snapshot x.active.toFinset [] with
        | none => simp [step,hx,hc] at hm
        | some s =>
          have one : Reach p.snapshot s := .step (.refl _) hc
          simp [step,hx,hc,Option.bind_eq_some_iff] at hm
          grind
    have tail := ih hrest
    have trans : ∀ a b c, Reach a b → Reach b c → Reach a c := by
      intro a b c ab bc
      induction bc with
      | refl => exact ab
      | step _ cc induct => exact .step induct cc
    exact trans _ _ _ hs tail

theorem history {l : Log} (h : ok l = true) :
    ∃ p, audit l = some p ∧ Reach (startPoint l.initial).snapshot p.snapshot := by
  cases hx : audit l with
  | none => simp [ok,hx] at h
  | some p => exact ⟨p,rfl,reachable hx⟩

#print axioms billed
#print axioms reachable
#print axioms history
end Cohort

open Cohort

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "supply a log file")
  let data ← IO.FS.readFile path
  let logs ← IO.ofExcept (Lean.fromJson? (α := Array Log) (← IO.ofExcept (Lean.Json.parse data)))
  let mut events := 0
  let mut success := 0
  let mut bad := 0
  for l in logs do
    unless ok l do throw (IO.userError s!"bad ledger near event {events}")
    if l.published then success := success + 1
    let mut prior := #[]
    for e in l.events do
      let rest := l.events.drop (prior.size+1)
      for mutant in [{e with attempt := e.attempt+1}, {e with src := e.src+1},
                     {e with cursor := e.cursor+1}, {e with retired := 999999::e.retired},
                     {e with accepted := !e.accepted}] do
        if ok {l with events:=prior.toList ++ mutant::rest} then
          throw (IO.userError s!"accepted a forged event at {events}")
        bad := bad + 1
      prior := prior.push e
      events := events + 1
    for mutant in [{l with published:= !l.published},{l with returned:=l.returned+1},
                   {l with executed:= !l.executed},{l with attempts:=l.attempts+1}] do
      if ok mutant then throw (IO.userError "accepted a forged publication")
      bad := bad + 1
  IO.println s!"PASS {logs.size} sessions, {events} events, {success} publications, {bad} negative controls"
