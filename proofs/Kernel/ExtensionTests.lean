import Extensions

/-! Executable reference cases. None is a proof of a universally quantified target. -/
set_option autoImplicit false
namespace PostSQLFix.Extensions.Tests

private def demo : Env (List Nat) Nat Unit Unit where
  analyze q := some q.toFinset
  candidateOps _ := {()}
  enumerate _ _ _ := [{()}]
  planCheck _ _ _ := true

private def offer (xs : List Nat) : Reply (List Nat) Unit := .candidate xs ()
private def seqP (xs : List (Reply (List Nat) Unit)) : Proposer (List Nat) Nat Unit Unit :=
  fun _ pre => xs[pre.length]?.getD .invalid

-- The very same candidate can be locally valid yet blocked by a retired key.
private def c : State (List Nat) Nat := ⟨[1,2,3], {1,2,3}, {4,5}⟩
#guard gate demo c (offer [4]) == .reject .regression
#guard gate demo {c with H := {5}} (offer [4]) ==
  .accept {()} ⟨[4], {4}, {1,2,3,5}⟩
#guard gate demo {c with H := {5}} (offer [4,5]) == .reject .regression

-- Different histories need not be distinguishable when only clean proposals can pass.
private def one : State (List Nat) Nat := ⟨[1], {1}, {4}⟩
#guard gate demo one (offer [4]) == .reject .noProgress
#guard gate demo {one with H := ∅} (offer [4]) == .reject .noProgress
#guard (advance demo ⟨one,0⟩ (offer [])).2.state.q ==
  (advance demo ⟨{one with H := ∅},0⟩ (offer [])).2.state.q

-- Rejected candidates consume budget but have no committed effects.
#guard (run demo 3 [1,2] (seqP [.invalid, offer [2], offer []])).any fun a =>
  (run demo 3 [1,2] (seqP [offer [2], offer []])).any fun b =>
    commits a.log == commits b.log && a.last.state == b.last.state &&
      a.log.length == b.log.length + 1

-- Same proposer, larger budget: the first run is a prefix of the second.
private def delayed := seqP [.invalid, offer [2], offer []]
#guard (run demo 1 [1,2] delayed).any fun a =>
  (run demo 2 [1,2] delayed).any fun b =>
    a.tag == .exhausted && b.tag == .clean && a.log == b.log.take a.log.length &&
      run demo 3 [1,2] delayed == some b

-- Sharpness: 4+3+2+1 distinct retired keys, only four accepted edits, 12 calls.
#guard (run Bounds.model 3 4 (Bounds.lastTry 3)).any fun z =>
  z.tag == .clean && countAccept z.log == 4 && z.log.length == 12 &&
  z.last.state.H.card == 10 && (seen (Bounds.level 4) z.log \ Bounds.level 4).card == 6
#guard (run Bounds.model 0 4 (Bounds.lastTry 0)).any fun z =>
  z.tag == .exhausted && z.log.isEmpty

-- A changed key space must also transport H. Leaving H in its old
-- numbering allows a regression to masquerade as a fresh key.
private def shift : Transport.Renaming (List Nat) Nat Unit Unit where
  query := List.map Nat.succ
  key := ⟨Nat.succ, fun _ _ h => Nat.succ.inj h⟩
  op := Function.Embedding.refl _
  hint := id

#guard gate demo (Transport.state shift c) (Transport.reply shift (offer [5])) ==
  .reject .regression
#guard (advance demo ⟨{Transport.state shift c with H := c.H},0⟩
    (Transport.reply shift (offer [5]))).2.state.q == [6]

-- The flag is a presentation detail ignored by analysis. Forgetting it
-- hides a forged last query. This is why reflection needs an extra premise.
private def tagged : Env (List Nat × Bool) Nat Unit Unit where
  analyze q := some q.1.toFinset
  candidateOps _ := {()}
  enumerate _ _ _ := [{()}]
  planCheck _ _ _ := true

private def forgetFlag : Transport.Renaming (List Nat × Bool) Nat Unit Unit where
  query q := (q.1, false)
  key := Function.Embedding.refl _
  op := Function.Embedding.refl _
  hint := id

private def forged : Result (List Nat × Bool) Nat Unit Unit :=
  ⟨init ([],true) ∅, .clean, []⟩
#guard !(replay tagged 1 ([],false) forged)
#guard replay tagged 1 ([],false) (Transport.result forgetFlag forged)

end PostSQLFix.Extensions.Tests

namespace PostSQLFix.Extensions.Binding.Tests
open PostSQLFix.Binding

private def a : Edit := ⟨⟨some .floor,"name"⟩,.building⟩
private def b : Edit := ⟨⟨some .building,"floor_no"⟩,.floor⟩
private def two : Query := ⟨a.source,b.source,b.source,7⟩
private def order (e : Edit) : Policy := fun c es =>
  if es.isEmpty then .candidate (applyEdit c.state.q e) false else firstChoice c es

#guard (run environment 1 two (order a)).any fun u =>
  (run environment 1 two (order b)).any fun v =>
    u.tag == .clean && v.tag == .clean && u.last == v.last &&
    u.last.state.H.card == 2 && u.log.length == 2 && u.log != v.log &&
    u.last.state.q.threshold == 7

#guard (run environment 1 eitherId (fun _ _ => .candidate repaired false)).any fun u =>
  (run environment 1 eitherId (fun _ _ => .candidate buildingId true)).any fun v =>
    u.tag == .clean && v.tag == .clean && u.last.state.q != v.last.state.q

-- All three sites have the same ambiguous request. A uniform replacement works.
-- A mixed owner assignment is individually well bound but is not a legal single rebinding.
private def repeated : Query := ⟨eitherId.second,eitherId.second,eitherId.second,1⟩
private def uniform : Query := ⟨repaired.second,repaired.second,repaired.second,1⟩
private def mixed : Query := {uniform with second := buildingId.second}
#guard (violations mixed).card == 0 && (violations uniform).card == 0
#guard (run environment 1 repeated (fun _ _ => .candidate mixed false)).any fun z =>
  z.tag == .exhausted && z.last.state.q == repeated
#guard (run environment 1 repeated (fun _ _ => .candidate uniform false)).any fun z =>
  z.tag == .clean && z.log.length == 1

-- One resolvable fault, one absent column. No amount of qualifier editing can add a column.
private def stuck : Query := {original with second := ⟨none,"revenue"⟩}
#guard (run environment 3 stuck firstChoice).any fun z =>
  z.tag == .exhausted && countAccept z.log == 1 && z.log.length == 4 &&
  z.last.state.q.second == stuck.second && z.last.state.V.card == 1
#guard (run environment 0 original firstChoice).any fun z => z.tag == .exhausted
#guard (run environment 0 repaired firstChoice).any fun z => z.tag == .clean

end PostSQLFix.Extensions.Binding.Tests
