import Std

namespace WindowInput

/- A read is either a resolved local column or one complete window call.
   A payload can contain SQL NULL. None *outside* the payload means an
   invalid slot index and must not be confused with a SQL NULL.

   The reference here is an explicit two-stage interpretation of a query
   rejected by MySQL. Window results are assigned at row occurrences of
   the original FROM/ON/WHERE, before any grouping. No ordering of ties,
   FD, engine totality, or business interpretation is assumed. -/

inductive Read (C W : Type) where
  | col (c : C)
  | win (w : W)
  deriving DecidableEq

variable {C W R V T : Type}

structure Plan (C W : Type) where
  slots : List (Read C W)
  uses : List Nat

def pull (xs : List T) (uses : List Nat) : List (Option T) :=
  uses.map fun i => xs[i]?

def Checks (p : Plan C W) (old : List (Read C W)) : Prop :=
  pull p.slots p.uses = old.map some

theorem pullMap (f : R → V) (xs : List R) (uses : List Nat) :
    pull (xs.map f) uses = (pull xs uses).map (Option.map f) := by
  simp [pull, List.map_map, Function.comp_def]

theorem decode {p : Plan C W} {old : List (Read C W)}
    (ok : Checks p old) (eval : Read C W → V) :
    pull (p.slots.map eval) p.uses = old.map (fun s => some (eval s)) := by
  rw [pullMap, show pull p.slots p.uses = _ from ok]
  simp [List.map_map, Function.comp_def]

theorem noHoles {p : Plan C W} {old : List (Read C W)}
    (ok : Checks p old) (eval : Read C W → V) :
    none ∉ pull (p.slots.map eval) p.uses := by simp [decode ok]

theorem oneMeaning {p : Plan C W} {xs ys : List (Read C W)}
    (hx : Checks p xs) (hy : Checks p ys) : xs = ys := by
  have h := (show pull p.slots p.uses = xs.map some from hx).symm.trans hy
  have back (zs : List (Read C W)) : (zs.map some).reduceOption = zs := by
    induction zs with
    | nil => rfl
    | cons a zs ih =>
      change a :: (zs.map some).reduceOption = a :: zs
      rw [ih]
  simpa only [back] using congrArg List.reduceOption h

structure Inputs (C W R V : Type) where
  read : R → C → V
  score : List R → Nat → W → V

def value (db : Inputs C W R V) (rows : List R) (atRow : R × Nat) : Read C W → V
  | .col c => db.read atRow.1 c
  | .win w => db.score rows atRow.2 w

def ideal (db : Inputs C W R V) (rows : List R) (old : List (Read C W)) :=
  rows.zipIdx.map fun r => old.map (fun s => some (value db rows r s))

def materialize (db : Inputs C W R V) (rows : List R) (p : Plan C W) :=
  rows.zipIdx.map fun r => p.slots.map (value db rows r)

def lowered (db : Inputs C W R V) (rows : List R) (p : Plan C W) :=
  (materialize db rows p).map (fun slots => pull slots p.uses)

theorem rowCount (db : Inputs C W R V) (rows : List R) (p : Plan C W) :
    (materialize db rows p).length = rows.length := by simp [materialize]

theorem transparent (db : Inputs C W R V) (rows : List R)
    {p : Plan C W} {old : List (Read C W)} (ok : Checks p old) :
    lowered db rows p = ideal db rows old := by
  simp [lowered, materialize, ideal, List.map_map, Function.comp_def, decode ok]

-- The consumer may use all observations, including duplicates. In
-- particular it can be another window layer or a grouped reduction.
theorem consume (db : Inputs C W R V) (rows : List R)
    {p : Plan C W} {old : List (Read C W)} (ok : Checks p old)
    (consumer : List (List (Option V)) → T) :
    consumer (lowered db rows p) = consumer (ideal db rows old) :=
  congrArg consumer (transparent db rows ok)

theorem groups (db : Inputs C W R V) (rows : List R)
    {p : Plan C W} {old : List (Read C W)} (ok : Checks p old)
    (keys : List C) (peer : C → List (Option V) → Bool)
    (reduce : List (List (Option V)) → T) :
    keys.map (fun k => reduce ((lowered db rows p).filter (peer k))) =
    keys.map (fun k => reduce ((ideal db rows old).filter (peer k))) := by
  rw [transparent db rows ok]

-- Concrete non-vacuity checks for a shared rank slot, multiplicities,
-- a SQL NULL, and edits that would silently alter the group key.
private def sample : Inputs Nat Nat Nat (Option Nat) :=
  ⟨fun _ _ => none, fun _ i _ => some (i+1)⟩
private def shared : Plan Nat Nat := ⟨[.col 0, .win 0], [0,1,1]⟩

theorem sharing : Checks shared [.col 0,.win 0,.win 0] := by rfl

theorem duplicates :
    lowered sample [4,4] shared =
    [[some none, some (some 1), some (some 1)],
     [some none, some (some 2), some (some 2)]] := by rfl

theorem badSlot :
    ¬ Checks {shared with uses := [0,1,2]} [.col 0,.win 0,.win 0] ∧
    ¬ Checks {shared with uses := [1,1,1]} [.col 0,.win 0,.win 0] := by
  unfold Checks
  decide

theorem noEarlyGrouping :
    lowered sample [4,4] shared ≠ lowered sample [4] shared := by decide

#print axioms pullMap
#print axioms decode
#print axioms noHoles
#print axioms oneMeaning
#print axioms rowCount
#print axioms transparent
#print axioms consume
#print axioms groups
#print axioms sharing
#print axioms duplicates
#print axioms badSlot
#print axioms noEarlyGrouping
end WindowInput
