import Refinement
import Text
set_option autoImplicit false
namespace P0.Examples
open Eval Spec
def db : Catalog
  | "orders" => some ["id"]
  | "dept" => some ["dept_id"]
  | _ => none
def o : Source := ⟨"orders","o"⟩
def p : Source := ⟨"orders","p"⟩
def d : Source := ⟨"dept","d"⟩
def readAt (a : String) : Site := ⟨0,⟨a,"acct_id"⟩⟩
def pair (ds : List Source) : Query :=
  [⟨false,[],ds,[⟨"o","acct_id"⟩,⟨"p","acct_id"⟩],["select",","]⟩]
def left := pair [o,p]
def right := pair [d,o,p]
def lo := raw left (readAt "o")
def lp := raw left (readAt "p")
def ro := raw right (readAt "o")
def rp := raw right (readAt "p")
def badPair : Evidence := ⟨[lo,lp],[ro,rp],[(lo,ro),(lo,rp)]⟩
def multi (layers : List Layer) (a : String) (fields : List String) : Query :=
  [⟨false,layers,[⟨"orders",a⟩],fields.map (fun x => ⟨a,x⟩),["select",",",",",","]⟩]
def origin := multi [] "o" ["acct_id","x","y","z"]
def moved := multi [.cte] "u" ["acct_id","x","y","id"]
def fixed := multi [.cte] "u" ["id","x","y","id"]
-- Reintroduce the missing field at a still broken site, leaving the
-- already-correct first field alone. Both descent and frame checks pass.
def third := multi [.derived] "v" ["id","acct_id","id","id"]
def clean := multi [.derived] "v" ["id","id","id","id"]
def acct : Fault := ⟨⟨0,0,"orders",0⟩,"acct_id"⟩
def ctx (z : Result) : Context :=
  ⟨db,4,7,some 10,origin,5,20,fun r =>
    some ⟨r, if r.point.tip = origin then .sql else z⟩⟩
def offer (c : Context) (s : State) (q : Query) : Offer :=
  ⟨request c s.point,q,evidence c.db s.point.tip q⟩
def c := ctx .rows
def a1 := offer c (start c) moved
def a2 := offer c (run c [a1]) fixed
def s2 := run c [a1,a2]
def a3 := offer c s2 third
def a4 := offer c (run c [a1,a2,a3]) clean
def trace := [a1,a2,a3,a4]
def lose : Offer := {a1 with proof := {a1.proof with links := []}}
def eraseHistory (s : State) := {s with point := {s.point with history := []}}
def unguarded := eraseHistory s2
def sThird := offer c unguarded third
def collision (z : Result) : Text.Driver :=
  ⟨db,4,7,some 10,"input",
    (fun str => if str = "input" then some origin else if str = "candidate" then some clean else none),
    (fun _ => "candidate"),
    (fun x => some ⟨x,if x.sql = "input" then .sql else z⟩),5,20⟩
def wrongParse : Text.Driver :=
  {collision .rows with parse := fun str => if str = "input" then some origin else some third}
def wrongEcho : Text.Driver :=
  {collision .rows with observe := (fun x =>
    if x.sql = "input" then some ⟨x,.sql⟩
    else some ⟨{x with sql := "different candidate"},.rows⟩)}

def nested (correlated : Bool) (layers : List Layer) (locals : List Source) : Query :=
  [⟨false,[],[o],[],[]⟩,⟨correlated,layers,locals,[⟨"o","acct_id"⟩],[]⟩]
def inner : Site := ⟨1,⟨"o","acct_id"⟩⟩
def usesOuter := nested true [] [d]
def shadowed := nested true [] [⟨"dept","o"⟩]
def blocked := nested true [.cte] [d]
def triple (ls : List Layer) : Query :=
  [⟨false,ls,[o,p],[(readAt "o").ref,(readAt "p").ref,⟨"o","z"⟩],[]⟩]
def tr0 := triple []
def tr1 : Query :=
  [⟨false,[.cte],[o,p],[(readAt "o").ref,(readAt "p").ref,⟨"o","id"⟩],[]⟩]
def trC := {c with origin := tr0}
def trEnv := {trC with observe := fun r => some ⟨r,.sql⟩}
def trOffer := offer trEnv (start trEnv) tr1
def more : Query :=
  [⟨false,[.cte],[d,o,p],[(readAt "o").ref,(readAt "p").ref,⟨"o","id"⟩],[]⟩]
def swapped : Query :=
  [⟨false,[.cte],[o,p],[(readAt "p").ref,(readAt "o").ref,⟨"o","id"⟩],[]⟩]
def changed : Query :=
  [⟨false,[.cte],[o,p],[(readAt "o").ref,(readAt "p").ref,⟨"o","id"⟩],["WHERE 0"]⟩]
def tested (t : Query) := attempt trEnv (start trEnv) (offer trEnv (start trEnv) t)
def trForged := {trOffer with proof := {trOffer.proof with links :=
  [(lo,raw tr1 (readAt "o")),(lo,raw tr1 (readAt "p"))]}}
def legacy : Adapter.Ledger.Input :=
  let a := raw tr1 (readAt "o")
  let b := raw tr1 (readAt "p")
  ⟨[lo,lp],[lo,lp],[a,b],[],[],[(lo,lo),(a,lo),(b,lo)]⟩

/-- Fixed witnesses guard against specifications passing by rejecting all input.
    Every closed control is also evaluated in Smoke.lean. -/
structure Targets : Prop where
  physicalCollision : lp = ro ∧ lo ≠ ro ∧
    Bridge.decode left lp ≠ Bridge.decode right ro
  distinct : ¬SameFault db left (readAt "p") right (readAt "o")
  retained : SameFault db left (readAt "o") right (readAt "o")
  correlated : referent usesOuter inner = some ⟨1,0,"orders",0⟩ ∧
    referent shadowed inner = some ⟨1,1,"dept",0⟩ ∧ supported db blocked = false
  wrongPair : Adapter.Ledger.check legacy = true ∧ verify db left right badPair = false
  mergeControl : (attempt trEnv (start trEnv) trOffer).isSome = true ∧
    attempt trEnv (start trEnv) trForged = none
  noExtraTable : SameFault db tr0 (readAt "o") more (readAt "o") ∧ tested more = none
  noRoleSwap : (active db swapped).Perm (active db tr1) ∧ tested swapped = none
  noClauseChange : active db changed = active db tr1 ∧ tested changed = none
  omitted : attempt c (start c) lose = none ∧ (attempt c (start c) a1).isSome = true
  meaningful : tip c [a1] = moved ∧ s2.point.tip = fixed ∧ acct ∈ s2.point.history ∧
    acct ∉ (run c [a1]).point.history
  moves : SameFault db origin (readAt "o") moved (readAt "u") ∧
    SameFault db moved (readAt "u") third (readAt "v")
  thirdScope : raw origin (readAt "o") ≠ raw third (readAt "v") ∧
    raw moved (readAt "u") ≠ raw third (readAt "v") ∧
    attempt c s2 a3 = none ∧ (attempt c unguarded sThird).isSome = true
  charge : (run c trace).point.spent = 4 ∧ (run c trace).point.commits = 3
  terminal : publish c trace = clean ∧ publish (ctx .empty) trace = clean ∧
    publish (ctx .infra) trace = origin ∧ publish (ctx .sql) trace = origin
  budget : (run c (List.replicate 6 lose)).point.spent = 5 ∧
    (run c (List.replicate 6 lose)).point.history = []
  textAccepted : Text.output (collision .rows) trace = "candidate" ∧
    Text.output (collision .empty) trace = "candidate"
  textRejected : Text.output wrongParse trace = "input" ∧ Text.output wrongEcho trace = "input"
end P0.Examples
