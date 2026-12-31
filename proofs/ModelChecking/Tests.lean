import Plans
import BindingGraph
set_option autoImplicit false

namespace MC.Tests
/-- A diamond with a deliberately constant bucket and a failing self-loop.
    The error is on the second branch, which a global bucket cache loses. -/
def diamond : Model Nat Nat where
  name := "diamond"
  initial := 0
  actions s := if s = 0 then [1,2] else [s]
  label := toString
  describe := toString
  bucket _ := "_"
  step s a := ⟨a,"try",if s == 2 then some "self-loop" else none⟩
#guard (explore diamond 1).failure.isNone
#guard (explore diamond 1).frontier == 2
#guard (explore diamond 2).failure == some ⟨["2","2"],"self-loop"⟩
#guard (explore diamond 0).frontier == 1
#guard (explore {diamond with step := fun _ a => ⟨a,"ok",none⟩} 2).frontier == 0
#guard (explore {diamond with label := fun _ => "same"} 1).failure.isSome

open Binding
def s0 := (model .rows).initial
def next (v : Product) (t : Shape) := (transition .rows .none v (.pick t)).next
def viaA := next (next s0 .moved) .fixed
def viaB := next (next s0 .fresh) .fixed
#guard viaA.actual.point.tip == viaB.actual.point.tip
#guard viaA.actual.point.spent == viaB.actual.point.spent
#guard viaA.actual.point.commits == viaB.actual.point.commits
#guard (model .rows).bucket viaA == (model .rows).bucket viaB
#guard viaA.actual.point.history != viaB.actual.point.history
#guard (next viaA .novel).actual.point.commits == 3
#guard (next viaB .novel).actual.point.commits == 2
#guard (next viaA .third).actual.point.commits == 2
#guard (next viaB .third).actual.point.commits == 2
#guard (next viaA .clean).actual.ticket.isSome
#guard (next viaB .clean).actual.ticket.isSome
#guard (next s0 .moved).actual.point.tip == P0.Examples.moved
#guard viaA.actual == P0.Examples.s2
#guard (next (next viaA .third) .clean).actual == P0.run P0.Examples.c P0.Examples.trace
end MC.Tests
