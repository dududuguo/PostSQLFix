import Transport
open PostSQLFix.Transport

#guard (prepare start {2} [(1,2)]).isSome == false
#guard (prepare start {4} [(1,4),(2,4)]).isSome == false
#guard (collision.map fun m => keys m start.raw) == some {1,3}
#guard (lifted.map active) == some {1,3}
#guard (lifted.map Snapshot.history) == some {2}
private def retired := do
  let t ← commit ⟨{1,2,3,5}, emptyMap, ∅⟩ {4,3,5} [(1,4)]
  commit t {3,5} []
#guard (retired.map Snapshot.history) == some {1,2}
#guard (retired.bind fun u => commit u {4} []).isSome == false
#guard (retired.bind fun u => commit u {1} []).isSome == false
#guard (retired.bind fun u => commit u {6} []).isSome
