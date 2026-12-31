import FrontierLab.Targets
set_option autoImplicit false
namespace Fidelity.Ledger
open Suite PostSQLFix.Transport FrontierLab Recovery
abbrev Table := List (Nat × Nat)
def read (t : Table) (x : Nat) := (t.find? fun p => p.1 == x).map Prod.snd
def domain (t : Table) := (t.map Prod.fst).toFinset
def same (t u : Table) :=
  ((t ++ u).map Prod.fst).all fun x => read t x == read u x
def bind (t : Table) (x k : Nat) : Option Table :=
  match read t x with
  | none => some ((x,k)::t)
  | some y => if y = k then some t else none
def applyLocks (t : Table) (xs : Table) := xs.foldlM (fun acc p => bind acc p.1 p.2) t
def consistent (t : Table) := ∀ x a b, (x,a) ∈ t → (x,b) ∈ t → a = b
structure Data where
  initial : Tree
  current : Tree
  ticket : Option ProofOfRun
  raw : List Nat
  locks : Table
  retired : List Nat
def view (d : Data) : Session :=
  ⟨d.initial,d.current,⟨d.raw.toFinset,read d.locks,d.retired.toFinset⟩,d.ticket⟩
def le (x y : Data) :=
  x.initial == y.initial && x.current == y.current && x.ticket == y.ticket &&
  x.raw.toFinset == y.raw.toFinset && same x.locks y.locks &&
  x.retired.all (fun i => y.retired.contains i)

structure Goals : Prop where
  support : ∀ t x, read t x = none ↔ x ∉ domain t
  entry : ∀ t x k, read t x = some k → (x,k) ∈ t
  functional : ∀ t, consistent t ↔ ∀ x k, (x,k) ∈ t → read t x = some k
  ext : ∀ t u, same t u = true ↔ read t = read u
  perm : ∀ t u, consistent t → t.Perm u → same t u
  update : ∀ t x k, (bind t x k).map read = lock (read t) x k
  preserves : ∀ t x k u, consistent t → bind t x k = some u → consistent u
  split : ∀ t xs ys, applyLocks t (xs ++ ys) = (applyLocks t xs).bind (fun u => applyLocks u ys)
  possible : ∀ t xs, consistent t → ((applyLocks t xs).isSome = true ↔ consistent (t ++ xs))
  effect : ∀ t xs u, applyLocks t xs = some u → ∀ x, read u x = (read t x).or (read xs x)
  commute : ∀ t xs ys, xs.Perm ys → (applyLocks t xs).map read = (applyLocks t ys).map read
  sim : ∀ a b, le a b = true ↔ Dominance.Sim (view a) (view b)
  exact : ∀ a b, (le a b = true ∧ le b a = true) ↔ view a = view b
  preserved : ∀ a b, le a b → active (view a).ledger = active (view b).ledger
  ambiguity : ∃ t u : Table, t.Perm u ∧ ¬ consistent t ∧ read t ≠ read u
  hidden : ∃ x y : Data, x.raw = y.raw ∧ x.retired = y.retired ∧
    active (view x).ledger = active (view y).ledger ∧
    consistent x.locks ∧ consistent y.locks ∧ le x y = false ∧
    ∃ i k, (bind x.locks i k).isSome ∧ bind y.locks i k = none
end Fidelity.Ledger
