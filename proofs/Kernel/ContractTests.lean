import Contracts

namespace PostSQLFix.Contracts.Tests
open Lookup
private def xs : List (Option Nat) := [some 1, none, some 1, some 7]
private def rs : List (Option Nat) := [some 1, none, none]
#guard safe id id xs rs
#guard (leftJoin id id xs rs).map Prod.fst == xs
#guard (leftJoin id id xs rs)[1]? == some (none, none)
#guard !(safe id id xs (some 1 :: rs))
#guard (leftJoin id id xs (some 1 :: rs)).length == 6
#guard safe id id xs (some 2 :: some 2 :: rs)
#guard ((leftJoin id id xs rs).filter (fun x => x.2.isSome)).length == 2

open Batch
#guard accepts q0 good [a,b,a]
#guard accepts q0 good [b,a]
#guard !(check q0 [b,conflict])
#guard !(accepts q0 {good with threshold := 2} [a,b])
#guard !(accepts q0 {good with filterCol := PostSQLFix.Binding.target conflict} [a,b])
#guard countAccept (serial q0 [a,b]) == 2
#guard (serial q0 [a,b]).getLast?.map Event.decision != (serial q0 [b,a]).getLast?.map Event.decision

#guard Lift.before Lift.catalog Lift.sample == {Lift.Key.nesting, Lift.missing}
#guard Lift.after Lift.catalog Lift.good == {Lift.missing}
#guard Lift.after Lift.catalog Lift.dropped == Lift.after Lift.catalog Lift.good
#guard !(Lift.check Lift.sample Lift.dropped)
#guard !(Lift.check Lift.sample Lift.unused)
#guard !(Lift.check Lift.sample {Lift.good with useName := "other"})
#guard !(Lift.check Lift.sample {Lift.good with src := {Lift.good.src with kind := .left}})
#guard gate (Lift.env Lift.catalog) ⟨.nested Lift.sample, Lift.before Lift.catalog Lift.sample, ∅⟩
  (.candidate (.lifted Lift.good) ()) == .accept {()} ⟨.lifted Lift.good,{Lift.missing},{Lift.Key.nesting}⟩
end PostSQLFix.Contracts.Tests
