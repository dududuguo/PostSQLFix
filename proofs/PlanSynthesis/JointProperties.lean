import TypeLiftAdapter
import DerivedPlans
import Mathlib.Data.List.Sublists
set_option autoImplicit false
namespace PostSQLFix.Joint
open AC

inductive Family | typing | binding | grouping | nesting
  deriving DecidableEq, Repr
open Family

/-- Policy for the four existing adapters. A recipe may skip stages.
    Each step re-reads the SQL that the preceding step produced. -/
def agenda : List Family := [typing,binding,grouping,nesting]

variable {Q : Type}
abbrev Step (Q : Type) := Q → Family → Option Q

def play (step : Step Q) (q : Q) : List Family → Option Q
  | [] => some q
  | f::fs => (step q f).bind fun p => play step p fs

/-- Specification in terms of local, authorized SQL transitions. -/
def Follows (law : Q → Family → Q → Prop) (q : Q) : List Family → Q → Prop
  | [], t => t = q
  | f::fs, t => ∃ r, law q f r ∧ Follows law r fs t

variable (step : Step Q) (law : Q → Family → Q → Prop)
  (faithful : ∀ q f r, step q f = some r ↔ law q f r)

include faithful in
theorem play_exact (q t : Q) (fs : List Family) :
    play step q fs = some t ↔ Follows law q fs t := by
  induction fs generalizing q with
  | nil => simp [play,Follows,eq_comm]
  | cons f fs ih =>
    rw [play, Option.bind_eq_some_iff,Follows]
    simp only [faithful,ih]

def options (q : Q) (clean : Q → Bool) :=
  agenda.sublists.filterMap fun fs => do
    guard (fs.length ≥ 2)
    let t ← play step q fs
    guard (clean t)
    return (fs,t)

include faithful in
theorem options_exact (q t : Q) (fs : List Family) (clean : Q → Bool) :
    (fs,t) ∈ options step q clean ↔ fs.Sublist agenda ∧
    2 ≤ fs.length ∧ Follows law q fs t ∧ clean t = true := by
  simp only [options,List.mem_filterMap,List.mem_sublists]
  have aux (xs : List Family) :
      (do guard (xs.length ≥ 2)
          let y ← play step q xs
          guard (clean y)
          pure (xs,y) : Option (List Family × Q)) = some (fs,t) ↔
        xs = fs ∧ 2 ≤ fs.length ∧ play step q fs = some t ∧ clean t = true := by
    by_cases h : 2 ≤ xs.length
    · cases e : play step q xs with
      | none =>
        by_cases z : xs = fs
        · subst fs; simp [e]
        · simp [z]
      | some r =>
        cases v : clean r <;> by_cases z : xs = fs
        all_goals try subst fs
        all_goals simp [*,ge_iff_le,guard]
        all_goals grind
    · by_cases z : xs = fs
      · subst fs; simp [*,ge_iff_le,guard]
      · simp [*,ge_iff_le,guard]
  simp only [aux,play_exact step law faithful]
  grind

theorem distinct_bounded {fs : List Family} {q t : Q} {clean : Q → Bool}
    (h : (fs,t) ∈ options step q clean) : fs.Nodup ∧ fs.length ≤ 4 := by
  have sub := ((options_exact step (fun x f y => step x f = some y)
    (fun _ _ _ => Iff.rfl) q t fs clean).mp h).1
  exact ⟨(show agenda.Nodup by decide).sublist sub,sub.length_le⟩

/- Count an isolated action as a possible first commit even without a
   successful receipt. Unknown evidence must never prove a cut impossible.
   For terminal-only contracts, a dirty intermediate has no edit right. -/
structure Preview where
  remaining : Nat
  terminalOnly : Bool
  deriving DecidableEq, Repr

def possible (old : Nat) (d : Preview) :=
  decide (d.remaining < old) && (d.remaining == 0 || !d.terminalOnly)

def blocked (old : Nat) (single : List Preview) :=
  !(single.any (possible old))

theorem blocked_exact (old : Nat) (single : List Preview) :
    blocked old single = true ↔
    ∀ d ∈ single, old ≤ d.remaining ∨ (0 < d.remaining ∧ d.terminalOnly = true) := by
  simp [blocked,possible]
  grind

variable {A V : Type} [DecidableEq V]
variable (j : Job Q A) (e : Services Q A V) (p : Point Q V) (old : List V)

def room := p.retries < j.k ∧ p.spent < j.limit
def retry : Point Q V := {p with retries := p.retries+1, spent := p.spent+1}

/-- Each covered single action simply consumes a retry if offered. This
    compares directly to the existing monitor, including the remaining queue. -/
theorem no_first (a : A) (tail : List A) (single : List Preview) (d : Preview)
    (atSite : d ∈ single) (stop : blocked old.length single = true)
    (budget : room j p) (reports : List V) (known : e.analyze (j.target a) = some reports)
    (count : d.remaining = reports.eraseDups.length)
    (localOnly : d.terminalOnly = true → 0 < d.remaining → e.edit p.here a = false) :
    AC.replay j e p old (a::tail) = AC.replay j e (retry p) old tail := by
  have h := (blocked_exact ..).mp stop d atSite
  have a1 := budget.1
  have a2 := budget.2
  rw [AC.replay]
  rcases h with h|⟨h,k⟩
  · rw [count] at h
    simp [known,not_le.mpr a1,not_le.mpr a2,h,retry]
  · simp [known,not_le.mpr a1,not_le.mpr a2,localOnly k h,retry]

def endpoint (t : Q) : Point Q V :=
  ⟨t,p.retired ++ old,p.commits+1,0,p.spent+1⟩

/-- One clean offer, independently of how many private SQL versions its
    proof contains. Only the public source's active identities are retired. -/
theorem one_commit (a : A) (clean : e.analyze (j.target a) = some [])
    (fault : old ≠ []) (budget : room j p)
    (src : e.current p a = true) (frame : e.edit p.here a = true)
    (ids : e.links p.here a = true) (changed : j.text (j.target a) ≠ j.original) :
    AC.replay j e p old [a] = some (j.text (j.target a)) ↔
      e.executed (endpoint p old (j.target a)) (j.text (j.target a)) = true := by
  have a1 := budget.1
  have a2 := budget.2
  rw [AC.replay]
  cases old with
  | nil => contradiction
  | cons v vs =>
    simp [not_le.mpr a1,not_le.mpr a2,src,clean,frame,ids,changed,endpoint,AC.replay]

/-- One bad owner hides a grouping failure. Solving only the owner is
    progress in the binding property, but does not lower the total count. -/
def exposes : Step (Bool × Bool)
  | (false,false), .binding => some (true,false)
  | (true,false), .grouping => some (true,true)
  | _, _ => none

theorem hidden_key :
    options exposes (false,false) (fun x => x.1 && x.2) = [([binding,grouping],(true,true))] ∧
    blocked 1 [⟨1,false⟩] = true ∧
    play exposes (false,false) [grouping,binding] = none := by decide

theorem serial_counterexample :
    blocked 2 [⟨1,false⟩] = false ∧ blocked 2 [⟨1,true⟩] = true ∧
    blocked 2 [⟨0,true⟩] = false := by decide

#check play_exact
#print axioms play_exact
#check options_exact
#print axioms options_exact
#check distinct_bounded
#print axioms distinct_bounded
#check blocked_exact
#print axioms blocked_exact
#check no_first
#print axioms no_first
#check one_commit
#print axioms one_commit
#check hidden_key
#print axioms hidden_key
#check serial_counterexample
#print axioms serial_counterexample

/- A missing qualifier conceals the input key. A dialect template can
   expose a nested aggregate. Neither later edit can run first. -/
def order : Family → Nat
  | .typing => 0 | .binding => 1 | .grouping => 2 | .nesting => 3

def visible (hidden : Bool) (left : Finset Family) (f : Family) :=
  !hidden || match f with
  | .grouping => decide (binding ∉ left)
  | .nesting => decide (typing ∉ left)
  | _ => true

def staged (rights : Finset Family) (hidden : Bool) : Step (Finset Family) :=
  fun q f => if f ∈ rights ∧ f ∈ q ∧ visible hidden q f then some (q.erase f) else none

def full := agenda.toFinset

theorem all_four :
    options (staged full true) full (fun q => decide (q = ∅)) = [(agenda,∅)] ∧
    play (staged full true) full [grouping,binding,typing,nesting] = none ∧
    options (staged (full.erase binding) true) full (fun q => decide (q = ∅)) = [] := by
  decide

/-- Terminal minimality and an impossible first step are different:
    there is no singleton solution here, yet a proper prefix can progress. -/
theorem minimal_but_serial :
    options (staged full false) {binding,grouping} (fun q => decide (q = ∅))
      = [([binding,grouping],∅)] ∧
    play (staged full false) {binding,grouping} [binding] = some {grouping} ∧
    blocked 2 [⟨1,false⟩] = false := by decide

private def bits (n : Nat) := (agenda.filter (fun f => n.testBit (order f))).toFinset
private def vectors : IO Unit := do
  for i in [:16] do
    for j in [:16] do
      for mode in [false,true] do
        let step := staged (bits j) mode
        let paths := options step (bits i) (fun q => decide (q = ∅))
        let labels := paths.map fun x => String.join (x.1.map fun f => toString (order f))
        IO.println s!"joint {i} {j} {mode} {String.intercalate "," labels}."
  for n in [:6] do
    for a in [:6] do
      for b in [:6] do
        for k in [:4] do
          let d := [Preview.mk a (k.testBit 0), Preview.mk b (k.testBit 1)]
          IO.println s!"cuts {n} {a} {b} {k} {blocked n d}"

#check all_four
#print axioms all_four
#check minimal_but_serial
#print axioms minimal_but_serial
#eval vectors

end PostSQLFix.Joint
