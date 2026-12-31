import PostSQLFix

/-! Executable examples of the actual kernel, not proofs of the targets. -/
set_option autoImplicit false
namespace PostSQLFix.Tests

-- A query is a list of active keys. The two operations below distinguish
-- authorized repairs from candidates with no valid plan.
private def env : Env (List Nat) Nat Nat Bool where
  analyze q := if 99 ∈ q then none else some q.toFinset
  candidateOps _ := {1}
  enumerate _ _ hint := if hint then [{2}, {1}] else [{2}]
  planCheck _ _ _ := true

private abbrev Sample := Result (List Nat) Nat Nat Bool

private def propose (qs : List (Reply (List Nat) Bool)) : Proposer (List Nat) Nat Nat Bool :=
  fun _ es => qs[es.length]?.getD .invalid

private def offer (xs : List Nat) : Reply (List Nat) Bool := .candidate xs true

#guard (run env 0 [] (propose [])).map Result.tag == some Tag.clean
#guard (run env 0 [1] (propose [])).map Result.tag == some Tag.exhausted
#guard (run env 1 [99] (propose [])).isNone
#guard gate env ⟨[1], {1}, ∅⟩ (offer [99]) == .reject .analysisFailure
#guard gate env ⟨[1], {1}, ∅⟩ (.candidate [] false) == .reject .noPlan
#guard gate env ⟨[1], {1}, ∅⟩ (offer [1,1]) == .reject .noProgress

-- Last permitted attempt succeeds twice. The rejection counter must reset.
private def finalTry : Option Sample :=
  run env 2 [1,2] (propose [.invalid, offer [2], offer [2], offer []])

#guard finalTry.any fun z =>
  z.tag == .clean && z.log.length == 4 && countAccept z.log == 2 &&
  z.last.state.H == ({1,2} : Finset Nat) && replay env 2 [1,2] z &&
  !(replay env 2 [1,2] {z with log := z.log.dropLast}) &&
  !(replay env 2 [1,2] {z with tag := .exhausted}) &&
  !(replay env 2 [1,2] {z with log := z.log ++ z.log})

-- Key 5 was absent initially. Once resolved it must not recur, even when
-- the proposed violation count is strictly smaller.
#guard (run env 1 [1,2,3,4] (propose [offer [2,3,5], offer [2,3], offer [5]])).any fun z =>
  z.tag == .exhausted && z.last.state.q == [2,3] &&
  z.log.getLast?.map Event.decision == some (.reject .regression) &&
  replay env 1 [1,2,3,4] z

end PostSQLFix.Tests
