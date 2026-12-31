import PostSQLFixGuarantees
set_option autoImplicit false

namespace Structural.Examples
open AST DialectAcceptance

/- The parser observations are independent of the supplied target and
   renderer. No scope depth or number of columns is fixed in AllTrees. -/
def field : Path := [("with",none),("expressions",some 0),("this",none),("expressions",some 0)]
def filterPath : Path := [("where",none),("this",none),("expression",none)]
def first : Tree := [(field,["column","p","costs"]),(filterPath,["number","50"])]
def last : Tree := [(field,["column","p","cost"]),(filterPath,["number","50"])]
def wrong : Tree := [(field,["column","p","cost"]),(filterPath,["number","5"])]
def oldText := "WITH a AS (SELECT p.costs FROM products p) SELECT * FROM a WHERE cost>50"
def newText := "WITH a AS (SELECT p.cost FROM products p) SELECT * FROM a WHERE cost>50"
def otherText := "WITH a AS (SELECT p.cost FROM products p) SELECT * FROM a WHERE cost>5"
def parses := [(oldText,first),(newText,last),(otherText,wrong)]
def stamp : SelectSQL.Stamp := ⟨1,4,7⟩
def job (sql : String) : Job Tree := ⟨stamp,oldText,first,.sqlError,fun _ => sql,5,20⟩

def patch : Edit := ⟨"bind",0,field,["column","p","costs"],["column","p","cost"]⟩
def badEdit : Edit := ⟨"literal",1,filterPath,["number","50"],["number","5"]⟩
def db : Schema Tree String Edit Nat String where
  base := ["catalog known","p.cost","bind"]
  evidence := ["literal"]
  obligations q :=
    match q[0]? with
    | some (_,["column",t,c]) => [(t ++ "." ++ c,⟨["catalog known"],[t ++ "." ++ c]⟩)]
    | _ => []
  grants _ o := [⟨[o.rule],[]⟩]
  regions _ o l := if l == 0 then [⟨[o.rule],[]⟩] else []

def proposal : Offer Tree String Edit := ⟨stamp,first,0,last,[⟨patch,last⟩],[]⟩
def forged := {proposal with target := wrong,
                             plan := proposal.plan ++ [AbstractAC.Atom.mk badEdit wrong]}
def logForSQL (sql : String) : SelectSQL.Log (List SQLiteReceipt.Step) :=
  fun n => if n == 1 then some ⟨stamp,sql,[.done]⟩ else none
def go (rows : List (String × Tree)) (sql : String) (a : Offer Tree String Edit) :=
  run db (observations rows) (job sql) contract checks sqlite (logForSQL sql) [a]

#guard go parses newText proposal == some newText
#guard go parses otherText proposal == none
#guard go parses otherText forged == none
#guard go ((newText,wrong)::parses) newText proposal == none
#guard go [(oldText,first)] newText proposal == none
#guard go ((newText,last)::parses) newText proposal == some newText
#guard compare first last (covers proposal.plan)
#guard !compare first wrong (covers proposal.plan)
#guard !compare first last.tail (fun _ _ _ => true)
#guard !compare first last.reverse (fun _ _ _ => true)

-- The independent MySQL grammar accepts the derived-table form.
def derived := "SELECT a.cost FROM (SELECT p.cost FROM products AS p) AS a WHERE a.cost>50"
def derivedOld := "SELECT a.cost FROM (SELECT p.costs FROM products AS p) AS a WHERE a.cost>50"
def derivedPath : Path := [("from",none),("this",none),("this",none),("expressions",some 0)]
def innerTree (c : String) : Tree :=
  [(derivedPath,["column","p",c]),(filterPath,["number","50"])]
def derivedJob := {(job derived) with root := innerTree "costs", original := derivedOld}
def innerOffer := {proposal with
  fromQ := innerTree "costs"
  target := innerTree "cost"
  plan := [⟨{patch with path := derivedPath}, innerTree "cost"⟩]}
def innerReads := [(derivedOld,innerTree "costs"),(derived,innerTree "cost")]
def mysqlLog : SelectSQL.Log (Option MySQLReceipt.Result) :=
  fun n => if n == 1 then some ⟨stamp,derived,some ⟨0,some 0,[]⟩⟩ else none
#guard run db (observations innerReads) derivedJob contract checks mysql mysqlLog [innerOffer] ==
  some derived

theorem published : PublishedSQL db (observations parses) (job newText) contract checks
    sqlite (logForSQL newText) [proposal] newText :=
  ((PostSQLFix.guarantees.sqlite.trees db parses (job newText) (logForSQL newText)).publish
    [proposal] newText (by decide +kernel)).1

#print axioms published
#print axioms Structural.AST.plan_delta
#print axioms Structural.AST.protected_slot

end Structural.Examples
