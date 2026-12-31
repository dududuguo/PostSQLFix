import ScopeCTE
namespace PostSQLFix.ScopeCTE.Tests
section
open Scope
#guard resolve "o" "acct_id" [localO,orders] == .missing 2
#guard resolve "o" "id" [orders ++ localO] == .duplicateAlias
#guard resolve "o" "id" [[("o",⟨1,["id","id"]⟩)],orders] == .ambiguous 1
#guard renameUse [localO] "o" "z" "o" == "o"
#guard renameUse [[],capture] "o" "fresh" "o" == "fresh"
#guard resolve "o" "id" [capture,orders] == .bound 1 "id"
#guard resolve "z" "id" [capture,[("z",⟨1,["id","acct_id"]⟩)]] == .bound 3 "id"
#guard resolve "fresh" "id" [capture,[("fresh",⟨1,["id","acct_id"]⟩)]] == .bound 1 "id"
end

section
open Exports
#guard readOut base layers "x" == some ⟨"orders",.left,"id"⟩
#guard readOut base layers "y" == some ⟨"orders",.right,"id"⟩
#guard readOut base layers "z" == readOut base layers "y"
#guard readOut base layers "src" == none
#guard Exports.trace "x" layers == some "src"
#guard Exports.trace "y" layers == some "dst"
#guard Exports.run base [[("x","src"),("x","dst")]] == none
#guard Exports.run base [[("x","src")],[("y","dst")]] == none
#guard Exports.run (base ++ base) [[("x","src")]] == none
#guard Exports.run base [[]] == none
end

section
open Recursive
#guard faults sample == {0,1}
#guard plans sample == {0,1}
#guard tryFirst partialFix == .accept {0} ⟨partialFix,{1},{0}⟩
#guard gate env ⟨partialFix,{1},{0}⟩ (.candidate fixed 1) == .accept {1} ⟨fixed,∅,{0,1}⟩
#guard tryFirst fixed == .reject .noPlan
#guard tryFirst {partialFix with bound := 100} == .reject .noPlan
#guard tryFirst {partialFix with mode := .distinct} == .reject .noPlan
#guard tryFirst {partialFix with source := "other"} == .reject .analysisFailure
#guard tryFirst {partialFix with seeds := [0]} == .reject .analysisFailure
#guard tryFirst {partialFix with terms := []} == .reject .analysisFailure
#guard tryFirst {partialFix with seeds := [1,0]} == .reject .noPlan
#guard tryFirst {partialFix with guardCol := "cost"} == .reject .noPlan
#guard tryFirst {partialFix with cols := ["n","n"]} == .reject .analysisFailure
#guard tryFirst {partialFix with terms := [⟨"w","n",5⟩,⟨"old","cost",2⟩]} == .reject .noPlan
#guard plans {sample with terms := [⟨"old","missing",1⟩,⟨"old","cost",2⟩]} == {1}
end
end PostSQLFix.ScopeCTE.Tests
