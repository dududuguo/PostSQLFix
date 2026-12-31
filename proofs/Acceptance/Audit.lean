import SQLTop
import Examples
set_option autoImplicit false
namespace AC.Audit
open P0 P0.Examples AC.SQL

def rows := collision .rows
def empty := collision .empty
def direct := offer c (start c) P0.Examples.clean
def later := offer c (run c [lose]) P0.Examples.clean
def wrongOwner := {direct with source := {direct.source with executor := 100}}
def denied := {direct with proof := {direct.proof with previous := []}}
def fakeStart (z : Result) : Driver :=
  {rows with observe := fun x => some ⟨x,if x.sql = "input" then z else .rows⟩}
def absent : Driver := {rows with observe := fun _ => none}
def switched : Driver :=
  {rows with observe := (fun x =>
    if x.sql = "input" then some ⟨x,.sql⟩
    else some ⟨{x with request := {x.request with snapshot := some 42}},.rows⟩)}
def wrongText : Driver := {rows with printSQL := fun _ => "input"}
def retrying : Driver :=
  {rows with observe := (fun x =>
    if x.sql = "input" then some ⟨x,.sql⟩
    else some ⟨x,if x.request.point.spent = 1 then .infra else .empty⟩)}

#guard decideSQL rows [] == none
#guard decideSQL rows [direct] == some "candidate"
#guard decideSQL rows [direct,wrongOwner] == some "candidate"
#guard decideSQL rows [wrongOwner] == none
#guard decideSQL rows [denied] == none
#guard decideSQL rows [a1,a2] == none
#guard decideSQL rows [a1,a2,a3] == none
#guard decideSQL rows trace == some "candidate"
#guard decideSQL empty trace == some "candidate"
#guard decideSQL {rows with k := 1} trace == none
#guard decideSQL {rows with k := 2, limit := 4} trace == some "candidate"
#guard decideSQL {rows with limit := 3} trace == none
#guard decideSQL rows [lose,later] == some "candidate"
#guard decideSQL rows [lose,direct] == none
#guard decideSQL retrying [direct] == none
#guard decideSQL retrying [direct,later] == some "candidate"
#guard decideSQL wrongParse trace == none
#guard decideSQL wrongEcho trace == none
#guard decideSQL switched trace == none
#guard decideSQL wrongText trace == none
#guard decideSQL absent trace == none
#guard [Result.rows,.empty,.infra,.malformed].all fun z => (decideSQL (fakeStart z) [direct]).isNone
#guard [Result.sql,.infra,.malformed].all fun z => (decideSQL (collision z) [direct]).isNone

/-- Distinct valid outputs distinguish first success from picking any passing offer. -/
def alt := multi [.cte] "u" ["id","id","id","id"]
def alternative := offer c (start c) alt
def two : Driver :=
  {rows with printSQL := fun q => if q = alt then "alt" else "candidate"
             parse := fun text => if text = "alt" then some alt else rows.parse text}
#guard decideSQL two [direct,alternative] == some "candidate"
#guard decideSQL two [alternative,direct] == some "alt"

def drivers : List Driver :=
  [two, rows, empty, switched, retrying, wrongParse, wrongEcho, wrongText, absent,
   collision .sql, collision .infra, collision .malformed, fakeStart .rows, fakeStart .empty,
   {rows with k := 0}, {rows with k := 1}, {rows with limit := 2}, {rows with limit := 3}]
def cases : List (List Offer) :=
  let pool := [direct,alternative,wrongOwner,denied,lose,later,a1,a2,a3,a4]
  [[],trace,[a1,a2,a3],[a1,a2,a3,a4,direct],[lose,lose,lose,lose,lose,later]] ++
    pool.flatMap (fun x => [x] :: pool.map (fun y => [x,y]))
def disagreements : List (Nat × Nat) :=
  drivers.zipIdx.flatMap fun (d,i) => cases.zipIdx.filterMap fun (xs,j) =>
    if (decideSQL d xs).getD d.original = P0.Text.output d xs then none else some (i,j)
#guard drivers.length * cases.length == 2070
#guard disagreements.isEmpty
end AC.Audit
