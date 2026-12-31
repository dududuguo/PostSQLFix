import Targets
open P0 P0.Examples P0.Eval
-- Executable controls. These checks do not discharge the proof obligations.
#guard lp == ro && lo != ro && Bridge.decode left lp != Bridge.decode right ro
#guard broken db left (readAt "p") != broken db right (readAt "o")
#guard broken db left (readAt "o") == some acct && broken db right (readAt "o") == some acct
#guard referent usesOuter inner == some ⟨1,0,"orders",0⟩
#guard referent shadowed inner == some ⟨1,1,"dept",0⟩ && !supported db blocked
#guard Adapter.Ledger.check legacy && !verify db left right badPair
#guard (attempt trEnv (start trEnv) trOffer).isSome && (attempt trEnv (start trEnv) trForged).isNone
#guard (attempt c (start c) lose).isNone && (attempt c (start c) a1).isSome
#guard tip c [a1] == moved && s2.point.tip == fixed
#guard s2.point.history.contains acct && !(run c [a1]).point.history.contains acct
#guard broken db origin (readAt "o") == some acct && broken db moved (readAt "u") == some acct
#guard broken db third (readAt "v") == some acct
#guard raw origin (readAt "o") != raw third (readAt "v") && raw moved (readAt "u") != raw third (readAt "v")
#guard (attempt c s2 a3).isNone && (attempt c unguarded sThird).isSome
#guard (run c trace).point.spent == 4 && (run c trace).point.commits == 3
#guard publish c trace == clean && publish (ctx .empty) trace == clean
#guard publish (ctx .infra) trace == origin && publish (ctx .sql) trace == origin
#guard (run c (List.replicate 6 lose)).point.spent == 5 && (run c (List.replicate 6 lose)).point.history.isEmpty
#guard Text.output (collision .rows) trace == "candidate" && Text.output (collision .empty) trace == "candidate"
#guard Text.output wrongParse trace == "input" && Text.output wrongEcho trace == "input"
#guard Adapter.Ledger.check (Bridge.input c (start c) a1)
#guard !(Adapter.Ledger.check (Bridge.input c s2 a3))
#guard supported db left && supported db right && !frameOK db left right
#guard broken db tr0 (readAt "o") == some acct && broken db more (readAt "o") == some acct
#guard (tested more).isNone && (tested tr1).isSome
#guard sameSet (active db swapped) (active db tr1) && (tested swapped).isNone
#guard active db changed == active db tr1 && (tested changed).isNone
#guard !supported db [⟨false,[],[o,p],[⟨"","acct_id"⟩],[]⟩]
#guard !supported db [⟨false,[],[o,o],[(readAt "o").ref],[]⟩]
#guard (active db (multi [] "o" ["x","x"])).length == 1
#guard (active db left).length == 2
#guard (run (ctx .infra) trace).point.history == s2.point.history
#guard (run (ctx .malformed) trace).point.commits == 2
#guard publish {c with k := 0} trace == origin
#guard publish {c with limit := 3} trace == origin
#guard (attempt c s2 a1).isNone
#guard (attempt c s2 {a3 with source := {a3.source with snapshot := none}}).isNone
#guard deliver c s2 (run c trace).ticket == origin
#guard (attempt c s2 (offer c s2 clean)).isSome
#guard (attempt c s2 {offer c s2 clean with source := {a3.source with snapshot := none}}).isNone
#guard (attempt c (start c) {a1 with proof := {a1.proof with previous := []}}).isNone
#guard (attempt c (start c) {a1 with proof := {a1.proof with proposed := []}}).isNone
