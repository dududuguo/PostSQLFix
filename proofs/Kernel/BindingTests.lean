import Binding

/-! Executable checks only. No part of the proof library depends on this module. -/
set_option autoImplicit false
namespace PostSQLFix.Binding.Tests
open PostSQLFix.Binding

private def trial (q t : Query) (h : Bool := false) :=
  run environment 1 q (fun _ _ => .candidate t h)

#guard (violations original).card == 1
#guard (violations repaired).card == 0 && (violations overreach).card == 0
#guard (trial original repaired).any fun z =>
  z.tag == .clean && z.last.state.q == repaired && replay environment 1 original z
#guard (trial original overreach).any fun z =>
  z.tag == .exhausted && z.last.state.q == original &&
  z.log.getLast?.map Event.decision == some (.reject .noPlan) &&
  replay environment 1 original z

-- Both roles expose id. Qualifying either way resolves the ambiguity.
private def ambiguous : Query := {repaired with second := ⟨none, "id"⟩}
#guard (choices ambiguous).length == 2
#guard (trial ambiguous repaired true).any fun z => z.tag == .clean
#guard (trial ambiguous {repaired with second := ⟨some .building, "id"⟩}).any
  fun z => z.tag == .clean

-- Duplicate reports are one key. Only a complete replacement is authorized.
private def twice : Query := {original with second := original.first}
#guard (violations twice).card == 1
#guard (trial twice {twice with first := repaired.first}).any fun z => z.tag == .exhausted
#guard (trial twice {repaired with second := repaired.first}).any fun z => z.tag == .clean

-- Name absent from both sources. Replacing the requested measure is out of scope.
private def unknown : Query := {original with first := ⟨none, "revenue"⟩}
#guard (choices unknown).isEmpty
#guard (trial unknown repaired).any fun z => z.tag == .exhausted

end PostSQLFix.Binding.Tests
