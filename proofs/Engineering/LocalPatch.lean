import Proofs

/- A local proposal on one committed snapshot. Keys include block and role.
The adapter resolves real SQL scopes, catalog names and source offsets.
The draft supplies evidence, never replacement SQL outside an approved slot. -/
set_option autoImplicit false
namespace LocalPatch
open PostSQLFix

abbrev Site := Nat × String × String
structure Query where
  ref : Site → String
  keys : Nat → List String
  protectedText : String

inductive Edit where
  | bind (site : Site) (dest : String)
  | group (block : Nat) (column : String)
  deriving DecidableEq

def unique {α : Type} (xs : List α) : Option α :=
  match xs with
  | [x] => some x
  | _ => none

theorem uniqueIff {α : Type} (xs : List α) (x : α) :
    unique xs = some x ↔ xs = [x] := by
  match xs with
  | [] => simp [unique]
  | [_] => simp [unique]
  | _::_::_ => simp [unique]

def bind (k : Site) (owners : List String) (writable visible : Bool) : Option Edit :=
  if writable && visible then (unique owners).map (Edit.bind k) else none

theorem bindWitness (k : Site) (xs : List String) (w v : Bool) (d : String) :
    bind k xs w v = some (.bind k d) ↔ w = true ∧ v = true ∧ xs = [d] := by
  cases w <;> cases v <;> simp [bind, Option.map_eq_some_iff, uniqueIff]

def group (i : Nat) (col : String) (old draft : List String) (stable grant : Bool) : Option Edit :=
  if stable && grant && !old.isEmpty && !old.contains col &&
     draft.contains col && draft.erase col == old then some (.group i col) else none

-- A role is its source, alias, and join kind in source order. The ON text
-- is protected, not evidence for the insertion. It is never transplanted.
structure JoinFrame where
  roles : List (String × String × String)
  predicates : List String

def isolateGroup (src draft : JoinFrame) (i : Nat) (col : String)
    (xs ys : List String) (grant : Bool) : Option (Edit × JoinFrame) :=
  (group i col xs ys (src.roles == draft.roles) grant).map (fun e => (e,src))

theorem sourceIsolation (s d : JoinFrame) (i : Nat) (c : String)
    (xs ys : List String) (g : Bool) (e : Edit) (t : JoinFrame)
    (h : isolateGroup s d i c xs ys g = some (e,t)) :
    s.roles = d.roles ∧ t = s ∧ t.predicates = s.predicates := by
  unfold isolateGroup group at h
  split at h
  · rename_i ok
    have same : s.roles = d.roles := by
      simp only [Bool.and_eq_true, beq_iff_eq] at ok
      exact ok.1.1.1.1.1
    simp at h
    exact ⟨same,h.2.symm,congrArg JoinFrame.predicates h.2.symm⟩
  · contradiction

theorem groupWitness (i : Nat) (col : String) (old draft : List String) (s g : Bool) (p : Edit)
    (h : group i col old draft s g = some p) :
    s = true ∧ g = true ∧ col ∉ old ∧ col ∈ draft ∧ draft.erase col = old ∧ p = .group i col := by
  unfold group at h
  split at h
  · rename_i ok
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
      decide_eq_false_iff_not, decide_eq_true_eq, beq_iff_eq] at ok
    exact ⟨ok.1.1.1.1.1,ok.1.1.1.1.2,ok.1.1.2,ok.1.2,ok.2,(Option.some.inj h).symm⟩
  · contradiction

def rebuild (q : Query) : Edit → Query
  | .bind k d => { q with ref := fun x => if x = k then d else q.ref x }
  | .group i d => { q with keys := fun x => if x = i then q.keys x ++ [d] else q.keys x }

theorem protectedFrame (q : Query) (p : Edit) :
    (rebuild q p).protectedText = q.protectedText := by cases p <;> rfl

theorem consistentBinding (q : Query) (k : Site) (d : String) :
    (rebuild q (.bind k d)).ref k = d ∧
    (∀ x, x ≠ k → (rebuild q (.bind k d)).ref x = q.ref x) ∧
    (rebuild q (.bind k d)).keys = q.keys := by
  refine ⟨by simp [rebuild], ?_, rfl⟩
  intro x hx
  simp [rebuild, hx]

theorem groupFrame (q : Query) (i : Nat) (d : String) :
    (rebuild q (.group i d)).keys i = q.keys i ++ [d] ∧
    (∀ x, x ≠ i → (rebuild q (.group i d)).keys x = q.keys x) ∧
    (rebuild q (.group i d)).ref = q.ref := by simp [rebuild]

-- A queued edit cannot cross commits. Its source is the exact SQL, not a normalized hash.
def pending (source current : String) (budget : Nat) (ps : List Edit) :=
  if source = current ∧ 0 < budget then unique ps else none

theorem fresh (s t : String) (n : Nat) (ps : List Edit) (p : Edit) :
    pending s t n ps = some p ↔ (s = t ∧ 0 < n) ∧ ps = [p] := by
  unfold pending
  split <;> simp_all [uniqueIff]

variable {K Op Hint : Type} [DecidableEq K] [DecidableEq Op]
variable (E : Env Query K Op Hint)

theorem rejected (c : Cursor Query K) (p : Edit) (h : Hint) (why)
    (denied : gate E c.state (.candidate (rebuild c.state.q p) h) = .reject why) :
    (advance E c (.candidate (rebuild c.state.q p) h)).2 = ⟨c.state,c.j+1⟩ := by
  simp [advance,recordedNext,denied]

theorem accepted (s t : State Query K) (p : Edit) (h : Hint) (L : Finset Op)
    (ok : gate E s (.candidate (rebuild s.q p) h) = .accept L t) :
    t.q = rebuild s.q p ∧ t.V.card < s.V.card ∧ Disjoint t.V s.H ∧
    t.H = s.H ∪ (s.V \ t.V) ∧ Pass E s.q t.q L := by
  obtain ⟨_,_,_,eq,_,lt,hd,_,pass,rfl⟩ := PostSQLFix.Proofs.gate_eq_accept E ok
  cases eq
  exact ⟨rfl,lt,hd,rfl,pass⟩

#guard bind (1,"x","bad") ["a","b"] true true == none
#guard bind (1,"x","bad") ["a"] true false == none
#guard group 0 "k" ["a","b"] ["b","a","k"] true true == none
#guard group 0 "k" ["a"] ["k","a","k"] true true == none
#guard group 0 "k" ["a"] ["k","a"] true true == some (.group 0 "k")
#guard pending "old" "new" 1 [.group 0 "k"] == none
#guard pending "q" "q" 0 [.group 0 "k"] == none
#guard pending "q" "q" 2 [.group 0 "k",.group 1 "k"] == none

-- The domain matters. Enumerating the interval is unnecessary on integers.
theorem integerSingleton (a : Int) (lo : 0 < a) (hi : a < 2) : a = 1 := by omega

-- Each distinct local endpoint is paired with the table and field at the
-- opposite end of a complete, unique-target FK. The adapter checks visibility.
abbrev Endpoint := String × String × String
def compatible (catalog : List Endpoint) (peer : String × String) :=
  ((catalog.filter (fun e => e.2 == peer)).map Prod.fst).eraseDups

def solve (catalog : List Endpoint) (peer : String × String) (visible : Bool) :=
  if visible then unique (compatible catalog peer) else none

theorem solveExact (es : List Endpoint) (peer : String × String) (v : Bool) (c : String) :
    solve es peer v = some c ↔ v = true ∧ compatible es peer = [c] := by
  cases v <;> simp [solve, uniqueIff]

theorem noGuess (es : List Endpoint) (peer : String × String) (v : Bool) (c : String)
    (h : solve es peer v = some c) :
    (c, peer) ∈ es ∧ ∀ d, (d, peer) ∈ es → d = c := by
  have only := ((solveExact es peer v c).mp h).2
  have spec (d : String) : d ∈ compatible es peer ↔ (d, peer) ∈ es := by
    simp [compatible, List.mem_map, List.mem_filter]
  constructor
  · exact (spec c).mp (by simp [only])
  · intro d hd
    have hh := (spec d).mpr hd
    simpa [only] using hh

#guard solve [("a","u","id"),("b","u","id")] ("u","id") true == none
#guard solve [("a","u","id"),("b","v","id")] ("u","id") true == some "a"
#guard solve [("a","u","id")] ("u","id") false == none

def dump : IO Unit := do
  for v in [false,true] do
    for xs in [[], [("a","u","id")], [("a","u","id"),("b","u","id")],
               [("a","u","id"),("b","v","id")], [("a","u","id"),("a","u","id")]] do
      let label := String.intercalate "," (xs.map fun (x,t,_) => x ++ t)
      IO.println s!"endpoint {v} [{label}] {(solve xs ("u","id") v).getD "-"}"
  for w in [false,true] do
    for v in [false,true] do
      for xs in [[],["a"],["a","b"]] do
        IO.println s!"bind {w} {v} {xs.length} {(bind (1,"x","bad") xs w v).isSome}"
      for xs in [["a"],["k","a"],["a","k"],["k","a","k"],["a","b","k"],["k"]] do
        IO.println s!"group {w} {v} {String.intercalate "," xs} {(group 0 "k" ["a"] xs w v).isSome}"
#print axioms uniqueIff
#print axioms bindWitness
#print axioms groupWitness
#print axioms protectedFrame
#print axioms consistentBinding
#print axioms groupFrame
#print axioms fresh
#print axioms rejected
#print axioms accepted
#print axioms sourceIsolation
#print axioms integerSingleton
#print axioms solveExact
#print axioms noGuess
end LocalPatch
