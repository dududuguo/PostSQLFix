import PostSQLFix.Kernel

/-! A checked transport of diagnostic identities across changes of scope.
Nat encodes an interned raw key, including the role and scope. The SQL
contract supplies the correspondence witnesses. This layer checks conflicts,
not the truth of a witness. A canonical key is looked up exactly once. -/
set_option autoImplicit false
namespace PostSQLFix.Transport

abbrev Map := Nat → Option Nat
def emptyMap : Map := fun _ => none
def key (m : Map) (x : Nat) := (m x).getD x
def keys (m : Map) (xs : Finset Nat) := xs.image (key m)

structure Snapshot where
  raw : Finset Nat
  names : Map
  history : Finset Nat

def active (s : Snapshot) := keys s.names s.raw
def project (s : Snapshot) : State (Finset Nat) Nat := ⟨s.raw, active s, s.history⟩

/-- Lock the old name too, so a later match cannot redirect it. -/
def lock (m : Map) (x k : Nat) : Option Map :=
  match m x with
  | some v => if v = k then some m else none
  | none => some (fun y => if y = x then some k else m y)

def stage (s : Snapshot) (w : Finset Nat) :
    Map → List (Nat × Nat) → Option Map
  | m, [] => some m
  | m, (a,b) :: rest => do
    if a ∉ s.raw || b ∉ w || b ∈ s.history then none
    else
      let k := key s.names a
      let m₁ ← lock m a k
      let m₂ ← lock m₁ b k
      stage s w m₂ rest

def prepare (s : Snapshot) (w : Finset Nat) (ps : List (Nat × Nat)) : Option Map := do
  let m ← stage s w s.names ps
  if ∀ x ∈ s.raw, key m x = key s.names x then some m else none

/-- External plan and frame checks have already succeeded. -/
def commit (s : Snapshot) (w : Finset Nat) (ps : List (Nat × Nat)) : Option Snapshot := do
  let m ← prepare s w ps
  let y := keys m w
  if y.card < (active s).card ∧ Disjoint y s.history then
    some ⟨w, m, s.history ∪ (active s \ y)⟩
  else none

/-- One local gate comparison per prepared map. No fixed analyzer across maps is assumed. -/
def view (m : Map) : Env (Finset Nat) Nat Unit Unit where
  analyze x := some (keys m x)
  candidateOps _ := {()}
  enumerate _ _ _ := [{()}]
  planCheck _ _ _ := true

def OldStable : Prop := ∀ s w ps m, prepare s w ps = some m →
  keys m s.raw = active s ∧ (∀ x ∈ s.raw, key m x = key s.names x) ∧
  (∀ x k, s.names x = some k → m x = some k)

def Witnesses : Prop := ∀ s w ps m, prepare s w ps = some m →
  ∀ a b, (a,b) ∈ ps → a ∈ s.raw ∧ b ∈ w ∧ b ∉ s.history ∧
    m a = some (key s.names a) ∧ m b = some (key s.names a)

def OrderIndependent : Prop := ∀ s w ps qs, List.Perm ps qs →
  prepare s w ps = prepare s w qs

def GateAgreement : Prop := ∀ s w ps m, prepare s w ps = some m →
  (commit s w ps).map project =
    match gate (view m) (project s) (.candidate w ()) with
    | .accept _ t => some t
    | .reject _ => none

def ExactRetirement : Prop := ∀ s w ps t, commit s w ps = some t →
  t.raw = w ∧ (active t).card < (active s).card ∧ Disjoint (active t) t.history ∧
  t.history = s.history ∪ (active s \ active t) ∧
  (∀ a b, (a,b) ∈ ps → key s.names a ∉ t.history)

inductive Reach : Snapshot → Snapshot → Prop
  | refl (s) : Reach s s
  | step {s t u w ps} : Reach s t → commit t w ps = some u → Reach s u

/-- Both names remain locked across later accepted transitions. Once
retired, neither name can return even if its old scope becomes visible. -/
def NoResurrection : Prop := ∀ s w ps t a b u v,
  commit s w ps = some t → (a,b) ∈ ps → Reach t u →
  key s.names a ∉ active u → Reach u v →
  a ∉ v.raw ∧ b ∉ v.raw ∧ key s.names a ∈ v.history

def start : Snapshot := ⟨{1,2,3}, emptyMap, ∅⟩
def collision := stage start {2} emptyMap [(1,2)]
def lifted := commit start {4,3} [(1,4)]

def Examples : Prop :=
  (∃ m, collision = some m ∧ keys m {2} = {1} ∧
    active start \ keys m {2} ≠ keys m start.raw \ keys m {2}) ∧
  (prepare start {2} [(1,2)]).isSome = false ∧
  (prepare start {4} [(1,4),(2,4)]).isSome = false ∧
  (∃ t u, commit ⟨{1,2,3,5}, emptyMap, ∅⟩ {4,3,5} [(1,4)] = some t ∧
    active t = {1,3,5} ∧ t.history = {2} ∧
    commit t {3,5} [] = some u ∧ u.history = {1,2} ∧
    commit u {4} [] = none ∧ commit u {1} [] = none)

def Targets : Prop := OldStable ∧ Witnesses ∧ OrderIndependent ∧ GateAgreement ∧
  ExactRetirement ∧ NoResurrection ∧ Examples

end PostSQLFix.Transport
