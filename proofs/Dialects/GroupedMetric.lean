import Std

namespace GroupedMetric

-- Only the argument of the outer aggregate is abstracted here. Each leaf
-- "metric i" refers to the original aggregate #i on the current group.
-- It may count a bag, ignore NULLs or use DISTINCT internally.
inductive Term where
  | metric (i : Nat)
  | literal (i : Nat)
  | row (i : Nat)
  | unary (f : Nat) (a : Term)
  | binary (f : Nat) (a b : Term)
  deriving Repr, DecidableEq

def closed : Term → Bool
  | .row _ => false
  | .unary _ a => closed a
  | .binary _ a b => closed a && closed b
  | _ => true

def measures : Term → List Nat
  | .metric n => [n]
  | .unary _ a => measures a
  | .binary _ a b => measures a ++ measures b
  | _ => []

def eligible (e : Term) : Bool := closed e && !(measures e).isEmpty

structure Eval (G V : Type) where
  metric : G → Nat → V
  literal : Nat → V
  unary : Nat → V → V
  binary : Nat → V → V → V

variable {G V K : Type}

def eval (a : Eval G V) (g : G) (r : Nat → V) : Term → V
  | .metric n => a.metric g n
  | .row n => r n
  | .literal n => a.literal n
  | .unary f x => a.unary f (eval a g r x)
  | .binary f x y => a.binary f (eval a g r x) (eval a g r y)

theorem hasMeasure (x : Term) (ok : eligible x = true) :
    closed x = true ∧ measures x ≠ [] := by
  simpa [eligible] using ok

theorem independent (x : Term) (a : Eval G V) (g : G) (r s : Nat → V)
    (safe : closed x = true) : eval a g r x = eval a g s x := by
  induction x with
  | metric | literal => rfl
  | row => simp [closed] at safe
  | unary f x ih => simp only [eval, ih safe]
  | binary f x y ix iy =>
    obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp safe
    simp only [eval, ix l, iy r]

-- A group survives WHERE/GROUP BY/HAVING before the window is evaluated.
-- Its tag identifies the group even when the projected values coincide.
def stage (a : Eval G V) (e : Term) (r : G → Nat → V)
    (gs : List (K × G)) : List (K × V) :=
  gs.map fun p => (p.1, eval a p.2 (r p.2) e)

def broadcast (reduce : List V → V) (xs : List (K × V)) : List (K × V) :=
  xs.map fun x => (x.1, reduce (xs.map Prod.snd))

theorem windowSemantics (a : Eval G V) (e : Term) (r s : G → Nat → V)
    (gs : List (K × G)) (reduce : List V → V) (ok : eligible e = true) :
    broadcast reduce (stage a e r gs) =
      gs.map fun p => (p.1, reduce (gs.map fun t => eval a t.2 (s t.2) e)) := by
  have h (g : G) := independent e a g (r g) (s g) (hasMeasure e ok).1
  simp [broadcast, stage, List.map_map, Function.comp_def, h]

theorem preserved (xs : List (K × V)) (reduce : List V → V) :
    (broadcast reduce xs).map Prod.fst = xs.map Prod.fst := by
  simp [broadcast, List.map_map, Function.comp_def]

theorem grain (xs : List (K × V)) (reduce : List V → V) :
    (broadcast reduce xs).length = xs.length := by simp [broadcast]

-- In a scalar slot the consumer wants a single reduction, not repeated
-- copies. This is a separate shape with its own admission conditions.
def scalar (reduce : List V → V) (xs : List (K × V)) := reduce (xs.map Prod.snd)

theorem scalarSemantics (a : Eval G V) (e : Term) (r s : G → Nat → V)
    (gs : List (K × G)) (reduce : List V → V) (ok : eligible e = true) :
    scalar reduce (stage a e r gs) =
      reduce (gs.map fun p => eval a p.2 (s p.2) e) := by
  have h (g : G) := independent e a g (r g) (s g) (hasMeasure e ok).1
  simp [scalar, stage, List.map_map, Function.comp_def, h]

theorem firstGroup (x : K × V) (xs : List (K × V)) (reduce : List V → V) :
    (broadcast reduce (x :: xs)).head? = some (x.1,scalar reduce (x :: xs)) := by
  simp [broadcast,scalar]

theorem emptyInput (reduce : List V → V) :
    broadcast reduce ([] : List (K × V)) = [] ∧
    scalar reduce ([] : List (K × V)) = reduce [] := by
  simp [broadcast,scalar]

theorem duplicateAndNull :
    let xs : List (Nat × Option Nat) := [(1,some 2),(2,some 2),(3,none)]
    let count := fun vs : List (Option Nat) => some ((vs.filterMap id).length)
    scalar count xs = some 2 ∧
    broadcast count xs = [(1,some 2),(2,some 2),(3,some 2)] := by decide

theorem rowCounterexample :
    let bad := Term.binary 1 (.metric 0) (.row 7)
    let a : Eval Unit Nat := ⟨fun _ _ => 2, id, fun _ => id, fun _ => Nat.add⟩
    eligible bad = false ∧ eval a () (fun _ => 1) bad ≠ eval a () (fun _ => 0) bad := by
  decide

#print axioms hasMeasure
#print axioms independent
#print axioms windowSemantics
#print axioms preserved
#print axioms grain
#print axioms scalarSemantics
#print axioms firstGroup
#print axioms emptyInput
#print axioms duplicateAndNull
#print axioms rowCounterexample
end GroupedMetric
