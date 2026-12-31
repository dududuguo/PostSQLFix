import Std
namespace VarianceIdentity

-- Five spellings are distinct in the MySQL adapter. Non-native aliases
-- require a separate configured repair. A qualified or quoted routine is
-- not a native variance call in the measured session.
inductive Name where
 | varSamp | variance | varPop | varianceSamp | variancePop
 deriving DecidableEq, Repr

inductive Node where
 | sample | population | shortPop | longSamp | longPop | routine (n : Name)
 deriving DecidableEq

def parse (n : Name) (routine : Bool) : Node :=
  if routine then .routine n else
    match n with
    | .varSamp => .sample
    | .variance => .population
    | .varPop => .shortPop
    | .varianceSamp => .longSamp
    | .variancePop => .longPop

def emit : Node → Name × Bool
 | .sample => (.varSamp,false)
 | .population => (.variance,false)
 | .shortPop => (.varPop,false)
 | .longSamp => (.varianceSamp,false)
 | .longPop => (.variancePop,false)
 | .routine n => (n,true)

theorem roundtrip (n : Name) (q : Bool) : emit (parse n q) = (n,q) := by
  cases q <;> cases n <;> rfl

theorem identity (a b : Name) (u v : Bool) (h : parse a u = parse b v) :
    a = b ∧ u = v := by
  simpa [roundtrip] using congrArg emit h

def encode (p : Name × Bool) := parse p.1 p.2
theorem forest (xs : List (Name × Bool)) : (xs.map encode).map emit = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.map_cons,List.map_cons,ih]; simp [encode,roundtrip]

theorem unchanged (a b : List (Name × Bool)) (h : a.map encode = b.map encode) :
    a = b := by simpa only [forest] using congrArg (List.map emit) h

def divisor (kind : Name) (count : Nat) : Option Nat :=
  match kind with
  | .varSamp => if count > 1 then some (count-1) else none
  | .varPop | .variance => if count > 0 then some count else none
  | _ => none

theorem preservedDivisor (a b : Name) (count : Nat) (h : parse a false = parse b false) :
    divisor a count = divisor b count := by rw [(identity _ _ _ _ h).1]

theorem sampleDiffers (count : Nat) (h : 0 < count) :
    divisor .varSamp count ≠ divisor .variance count := by
  simp [divisor,h]
  omega

theorem noObservations : divisor .varSamp 0 = none ∧ divisor .variance 0 = none := by decide

theorem singleObservation :
    divisor .varSamp 1 = none ∧ divisor .variance 1 = some 1 := by decide

def oldNode : Name → Nat
 | .varSamp | .variance | .varianceSamp => 0
 | .varPop | .variancePop => 1

theorem oldCollision :
    oldNode .varSamp = oldNode .variance ∧ parse .varSamp false ≠ parse .variance false := by decide

#print axioms roundtrip
#print axioms identity
#print axioms forest
#print axioms unchanged
#print axioms preservedDivisor
#print axioms sampleDiffers
#print axioms noObservations
#print axioms singleObservation
#print axioms oldCollision
end VarianceIdentity
