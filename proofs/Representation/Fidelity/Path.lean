import FrontierLab.Targets
set_option autoImplicit false
namespace Fidelity.Path
open Suite PostSQLFix.Transport FrontierLab Recovery
structure Cursor where
  session : Session
  visited : List Nat
structure Input where
  src : Nat
  dst : Nat
  trial : Attempt
def fresh (v : List Nat) (a : Input) := a.src != a.dst && !v.contains a.dst
def push (v : List Nat) (a : Input) := a.dst :: a.src :: v
def step (E : Environment) (p : Cursor) (a : Input) : Option Cursor := do
  guard (fresh p.visited a)
  let t ← Dominance.applyOne E p.session a.trial
  return ⟨t,push p.visited a⟩
def run (E : Environment) (p : Cursor) (xs : List Input) := xs.foldlM (step E) p
def walk (v : List Nat) (xs : List Input) :=
  xs.foldlM (fun w a => if fresh w a then some (push w a) else none) v
def chain (k : Nat) : List Input → Prop
  | [] => True
  | a::xs => a.src = k ∧ chain a.dst xs
def CanReplay (p q : Cursor) :=
  Dominance.Sim p.session q.session ∧ p.visited ⊆ q.visited
def fromA (x : Nat) : Input := ⟨0,x,Diamond.a⟩
structure Goals : Prop where
  exact : ∀ v a, fresh v a = true ↔ a.src ≠ a.dst ∧ a.dst ∉ v
  joint : ∀ E p xs, run E p xs =
    (walk p.visited xs).bind fun v =>
      (Dominance.follow E p.session (xs.map Input.trial)).map fun t => Cursor.mk t v
  split : ∀ E p xs ys, run E p (xs ++ ys) = (run E p xs).bind (fun q => run E q ys)
  prefixClosed : ∀ E p xs ys, run E p xs = none → run E p (xs ++ ys) = none
  visited : ∀ v xs w, walk v xs = some w → ∀ k,
    k ∈ w ↔ k ∈ v ∨ k ∈ xs.map Input.src ∨ k ∈ xs.map Input.dst
  simple : ∀ v xs, (walk v xs).isSome → (xs.map Input.dst).Nodup
  criterion : ∀ k xs v, k ∈ v → chain k xs →
    ((walk v xs).isSome = true ↔ (xs.map Input.dst).Nodup ∧ ∀ i ∈ xs.map Input.dst, i ∉ v)
  weaken : ∀ v w xs z, v ⊆ w → walk w xs = some z → ∃ u, walk v xs = some u ∧ u ⊆ z
  replay : ∀ E p q xs t, CanReplay p q → run E q xs = some t →
    ∃ u, run E p xs = some u ∧ CanReplay u t
  noRepeat : ∀ E p xs t, run E p xs = some t → ∀ a ∈ xs, a.dst ∉ p.visited
  projection : ∀ E p xs t, run E p xs = some t → Recovery.Path E p.session t.session
  depth : ∀ E p xs t, run E p xs = some t →
    xs.length + (active t.session.ledger).card ≤ (active p.session.ledger).card
  fork : ∀ E p a b t, step E p a = some t → b.dst = a.dst →
    step E t b = none
  sibling : (step Diamond.world ⟨Diamond.root,[0]⟩ (fromA 1)).isSome ∧
    step Diamond.world ⟨Diamond.root,[1,0]⟩ (fromA 1) = none
  collision : (Dominance.applyOne Diamond.world Diamond.root Diamond.a).isSome ∧
    step Diamond.world ⟨Diamond.root,[0]⟩ (fromA 0) = none
#guard (step Diamond.world ⟨Diamond.root,[0]⟩ (fromA 1)).isSome
#guard !(step Diamond.world ⟨Diamond.root,[1,0]⟩ (fromA 1)).isSome
end Fidelity.Path
