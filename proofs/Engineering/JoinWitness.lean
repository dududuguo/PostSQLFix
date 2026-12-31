import Std
set_option autoImplicit false

namespace JoinWitness
/- The adapter provides a single writable ON site with a valid, visible peer.
The frame encodes every AST position except this column name, including the
qualifier, operator, join order, scopes and opposite endpoint. -/
structure State where
  task : Nat
  frame : Nat
  name : Nat
  deriving DecidableEq

def replaceKey (s : State) (k : Nat) : State := {s with name := k}

def reuse (s old : State) (ready published : Bool) : Option State :=
  if ready && published && decide (s.task = old.task) &&
     decide (s.frame = old.frame) && decide (s.name ≠ old.name)
  then some (replaceKey s old.name) else none

theorem witness (s old out : State) (a b : Bool)
    (h : reuse s old a b = some out) :
    a ∧ b ∧ s.task = old.task ∧ s.frame = old.frame ∧
    s.name ≠ old.name ∧ out = old := by
  unfold reuse at h
  split at h
  · simp at h
    cases s; cases old; simp_all [replaceKey]
  · contradiction

/- Candidate enumeration is exhaustive for the supplied anchor, before any
   overlap threshold or ranking. Only the column changes, never the role. -/
def profile (s : State) (safe : Bool) (keys : List Nat) (hits total : Nat) : Option State :=
  match keys with
  | [k] => if safe && decide (0 < total) && hits == total && decide (s.name ≠ k)
           then some (replaceKey s k) else none
  | _ => none

theorem full (s out : State) (safe : Bool) (ks : List Nat) (hits total : Nat)
    (h : profile s safe ks hits total = some out) :
    safe ∧ ks = [out.name] ∧ hits = total ∧ 0 < total ∧
    out.frame = s.frame ∧ out.task = s.task ∧ out.name ≠ s.name := by
  match ks with
  | [] => simp [profile] at h
  | [k] =>
    simp only [profile] at h
    split at h
    · simp_all [replaceKey]; grind
    · contradiction
  | _::_::_ => simp [profile] at h

def check (s : State) (candidate : Option State) (admissible : State → Bool) : State :=
  match candidate with
  | none => s
  | some q => if admissible q then q else s

theorem rejected (s : State) (p : Option State) (gate : State → Bool)
    (h : ∀ t, p = some t → gate t = false) : check s p gate = s := by
  cases p <;> simp_all [check]

theorem accepted (s : State) (p : Option State) (gate : State → Bool)
    (h : check s p gate ≠ s) : ∃ t, p = some t ∧ gate t ∧ check s p gate = t := by
  cases p <;> simp_all [check] <;> grind

def dump : IO Unit := do
  let s : State := ⟨0,0,0⟩
  for a in [false,true] do
   for b in [false,true] do
    for t in [0,1] do
     for f in [0,1] do
      for k in [0,1] do
       IO.println s!"reuse {a} {b} {t} {f} {k} {(reuse s ⟨t,f,k⟩ a b).isSome}"
  for a in [false,true] do
   for n in [0,1,2] do
    for k in [0,1] do
     for hits in [0,1,2] do
      for total in [0,1,2] do
       IO.println s!"profile {a} {n} {k} {hits} {total} {(profile s a (List.replicate n k) hits total).isSome}"

/- A simple projection carries an input key through an explicit alias.
   A computed expression has no passthrough entry. -/
def project (exports : List (Nat × Nat)) (input : Nat) : List Nat :=
  (exports.filter fun item => item.1 == input).map Prod.snd

theorem passthrough (es : List (Nat × Nat)) (key alias : Nat)
    (h : project es key = [alias]) (name : Nat) :
    (key,name) ∈ es ↔ name = alias := by
  have hm : name ∈ project es key ↔ (key,name) ∈ es := by
    simp [project,List.mem_map,List.mem_filter]
  rw [← hm,h]
  simp

#guard project [(0,2),(0,3)] 0 == [2,3]
#guard project [(0,2),(1,3)] 0 == [2]
/- For a left lookup whose target is unique under the join comparison,
   the profile counts matched rows and non-NULL source keys. -/
def covered (r : Option Bool) := r != some false

theorem nullableLeft (xs : List (Option Bool))
    (h : (xs.filter (· == some true)).length = (xs.filter Option.isSome).length) :
    ∀ x ∈ xs, covered x = true := by
  have bound (ys : List (Option Bool)) :
      (ys.filter (· == some true)).length ≤ (ys.filter Option.isSome).length := by
    induction ys with
    | nil => simp
    | cons x ys ih =>
      cases x with
      | none => simpa using ih
      | some b => cases b <;> simp_all <;> omega
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hb := bound xs
    cases x with
    | none => simp [covered] at h ⊢; simpa [covered] using ih h
    | some b =>
      cases b
      · simp at h; omega
      · simp [covered] at h ⊢; simpa [covered] using ih h

#print axioms nullableLeft
#print axioms passthrough
#print axioms witness
#print axioms full
#print axioms rejected
#print axioms accepted
end JoinWitness
