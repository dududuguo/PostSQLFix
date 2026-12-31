import GroupedMetric

/- Scalar subqueries with no explicit grouping. The inner aggregate has one
   implicit group, including on empty input. The consumer is one outer
   aggregate. No grouping column can be inferred from the surrounding SQL. -/
namespace ImplicitScalar
open GroupedMetric

variable {R V : Type}

/-- Evaluate the aggregate argument on the filtered bag, with a single
    outer reduction. No row of that bag is privileged as a representative. -/
def requirement (inner : List R → V) (outer : List V → V) (xs : List R) : V :=
  outer [inner xs]

theorem sameScalar (a : Eval (List R) V) (m : Nat) (xs : List R)
    (env : List R → Nat → V) (outer : List V → V) :
    scalar outer (stage a (.metric m) env [((),xs)]) =
      requirement (fun rows => a.metric rows m) outer xs := by
  rw [scalarSemantics a (.metric m) env env _ _ rfl]
  rfl

theorem preservesBag (a : Eval (List R) V) (m : Nat) (xs : List R)
    (env : List R → Nat → V) :
    (stage a (.metric m) env [((),xs)]).map Prod.snd = [a.metric xs m] := rfl

theorem oneGroup (a : Eval (List R) V) (m : Nat) (xs : List R)
    (env : List R → Nat → V) (outer : List V → V) :
    broadcast outer (stage a (.metric m) env [((),xs)]) =
       [((),requirement (fun rows => a.metric rows m) outer xs)] := rfl

theorem observer (a : Eval (List R) V) (m : Nat) (rows : List R)
    (env : List R → Nat → V) (outer : List V → V) (use : V → Bool) :
    use (scalar outer (stage a (.metric m) env [((),rows)])) =
     use (outer [a.metric rows m]) := congrArg use (sameScalar a m rows env outer)

/-- GROUP BY on an invented constant would erase this inner row. -/
theorem emptyCounterexample :
    requirement List.length List.length ([] : List Nat) = 1 ∧
    scalar List.length ([] : List (Unit × Nat)) = 0 := by decide

theorem noRepresentative (a : Eval (List R) V) (e : Term) (xs : List R)
    (env : List R → Nat → V) (alt : Nat → V) (outer : List V → V)
    (closedTerm : eligible e = true) :
    scalar outer (stage a e env [((),xs)]) = outer [eval a xs alt e] := by
  rw [scalarSemantics a e env (fun _ => alt) _ _ closedTerm]
  rfl

/-- A bare row reference in the inner value breaks representation independence. -/
theorem mixedCounterexample :
    let a : Eval (List Nat) Nat := ⟨fun xs _ => xs.length, id, fun _ => id, fun _ => Nat.add⟩
    let bad := Term.binary 0 (.metric 0) (.row 0)
    let rows := [((),[2,4])]
    scalar List.sum (stage a bad (fun _ _ => 2) rows) ≠
      scalar List.sum (stage a bad (fun _ _ => 4) rows) ∧ eligible bad = false := by decide

/-- Replacing a scalar subquery by a window over arbitrary explicit groups
    does not give the cardinality guarantee of a scalar consumer. -/
theorem noBroadcastForTwo (a b : Unit × V) (f : List V → V) :
    (broadcast f [a,b]).length ≠ 1 := by simp [grain]

theorem outerCannotBeDropped :
    requirement List.length List.length [1,2,3] ≠ [1,2,3].length := by decide

#print axioms sameScalar
#print axioms preservesBag
#print axioms oneGroup
#print axioms observer
#print axioms emptyCounterexample
#print axioms noRepresentative
#print axioms mixedCounterexample
#print axioms noBroadcastForTwo
#print axioms outerCannotBeDropped
end ImplicitScalar
