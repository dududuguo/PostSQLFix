import PostSQLFixGuarantees
set_option autoImplicit false

/- End-to-end examples use the public theorem and synthetic driver records.
   In the negative text cases the record echoes the wrong SQL exactly. -/
namespace SelectSQL.Examples
open DialectAcceptance

def stamp : Stamp := ⟨7,3,19⟩
def offline : Snapshot :=
  ⟨⟨[.x],true,true,false,[]⟩,none,none,false,none,none,⟨none,true⟩⟩
def start : Query := ⟨.x,false,some "t.id=1",false⟩
def joined := {start with joined := true}
def target := {joined with field := Expr.signedX}
def src := "SELECT u.x FROM t WHERE t.id=1"
def good := "SELECT CAST(u.x AS SIGNED) FROM t JOIN u ON t.id=u.id WHERE t.id=1"
def dropped := "SELECT CAST(u.x AS SIGNED) FROM t JOIN u ON t.id=u.id"
def changed := "SELECT CAST(u.x AS SIGNED) FROM t JOIN u ON t.id=u.id WHERE t.id=2"

def input (out : String) : Input := ⟨stamp,src,start,.sqlError,fun _ => out,5,10⟩
def fix : Offer := ⟨stamp,start,0,target,[⟨.add,joined⟩,⟨.cast,target⟩],[]⟩
def atStep {D : Type} (n : Nat) (text : String) (r : D) (tag := stamp) : Log D :=
  fun k => if k == n then some ⟨tag,text,r⟩ else none
def done : List SQLiteReceipt.Step := [.row,.done]
def fetched : Option MySQLReceipt.Result := some ⟨1,some 0,[]⟩
def lite (sql : String) := run .sqlite sqlite offline (input sql) (atStep 1 sql done) [fix]
def server (sql : String) := run .mysql mysql offline (input sql) (atStep 1 sql fetched) [fix]

#guard lite good == some good
#guard server good == some good
#guard lite dropped == none
#guard server dropped == none
#guard lite changed == none
#guard server changed == none
#guard lite (good ++ " GROUP BY u.id") == none
#guard server "SELECT CAST(u.x AS SIGNED) FROM t JOIN u ON t.id=t.id WHERE t.id=1" == none
#guard lite (good ++ "; SELECT 1") == none
#guard parse dropped == some {target with predicate := none}
#guard parse changed == some {target with predicate := some "t.id=2"}

-- No tactic assumes that publication has already respected the WHERE clause.
theorem cannot_drop {D : Type} {d : Engine} {ev : Evidence D} (h : Verified d ev)
    (db : Snapshot) (log : Log D) (xs : List Offer) (render : Query → String) :
    run d ev db {(input good) with render := render} log xs ≠ some dropped := by
  intro out
  have kept := h.frame out ((parse_iff src start).mp (by decide +kernel))
    ((parse_iff dropped {target with predicate := none}).mp (by decide +kernel))
  have clash : (none : Option String) = some "t.id=1" := kept.1
  contradiction

#guard run .sqlite sqlite offline {(input good) with entry := .success} (atStep 1 good done) [fix] == none
#guard run .sqlite sqlite offline {(input good) with entry := .unavailable} (atStep 1 good done) [fix] == none
#guard run .mysql mysql offline {(input good) with original := "SELECT u.x FROM t"}
  (atStep 1 good fetched) [fix] == none
#guard run .sqlite sqlite offline (input good) (atStep 1 good [.row,.fault]) [fix] == none
#guard run .mysql mysql offline (input good) (atStep 1 good none) [fix] == none
#guard run .mysql mysql offline (input good) (atStep 2 good fetched) [fix] == none
#guard run .sqlite sqlite offline (input good) (atStep 1 good done {stamp with snapshot := 2}) [fix] == none
#guard run .mysql mysql offline (input good) (atStep 1 good fetched {stamp with session := 6}) [fix] == none
#guard run .sqlite sqlite offline (input good) (atStep 1 changed done) [fix] == none

-- A refusal consumes the first attempt. The first commit preserves the
-- outstanding column error. The final commit has a fresh per-state budget.
def missing := {start with field := Expr.y}
def mid := {missing with joined := true}
def midSQL := "SELECT u.y FROM t JOIN u ON t.id=u.id WHERE t.id=1"
def rounds : Input := ⟨stamp,"SELECT u.y FROM t WHERE t.id=1",missing,.sqlError,
  fun q => if q == mid then midSQL else good,2,3⟩
def joinOnly : Offer := ⟨stamp,missing,1,mid,[⟨.add,mid⟩],[.unknown .y]⟩
def finish : Offer := ⟨stamp,mid,2,target,[⟨.bind .x,joined⟩,⟨.cast,target⟩],[]⟩
def stream := [fix,joinOnly,finish]
#guard run .sqlite sqlite offline rounds (atStep 3 good done) stream == some good
#guard run .mysql mysql offline rounds (atStep 3 good fetched) stream == some good
#guard run .sqlite sqlite offline {rounds with limit := 2} (atStep 3 good done) stream == none
#guard run .mysql mysql offline {rounds with k := 1} (atStep 3 good fetched) stream == none
#guard run .sqlite sqlite offline rounds (atStep 3 good done)
  [fix,{joinOnly with retained := []},finish] == none
#guard run .sqlite sqlite offline {rounds with render := fun _ => good}
  (atStep 3 good done) stream == none

-- Same plan under different catalog completeness and session settings.
def grouped := {start with grouped := true}
def groupedTarget := {grouped with joined := true}
def groupText := "SELECT u.x FROM t JOIN u ON t.id=u.id WHERE t.id=1 GROUP BY u.id"
def groupInput : Input := ⟨stamp,src ++ " GROUP BY u.id",grouped,.sqlError,fun _ => groupText,5,5⟩
def groupFix : Offer := ⟨stamp,grouped,0,groupedTarget,[⟨.add,groupedTarget⟩],[]⟩
def checkGroup (s : Snapshot) :=
  run .mysql mysql s groupInput (atStep 1 groupText fetched) [groupFix]
def complete := {offline with indexes := some true, generated := some []}
def indirect := {offline with indexes := some false, generated := some [.x]}
#guard checkGroup offline == none
#guard checkGroup complete == some groupText
#guard checkGroup indirect == some groupText
#guard checkGroup {complete with generated := none} == none
#guard checkGroup {indirect with indexes := none} == none
#guard checkGroup {offline with config := ⟨some [],true⟩} == some groupText
#guard checkGroup {offline with config := ⟨some ["ONLY_FULL_GROUP_BY"],false⟩} == none
#guard checkGroup {complete with base := {offline.base with lookup := false}} == none
#guard run .sqlite sqlite offline groupInput (atStep 1 groupText [.done]) [groupFix] == some groupText

def routines := {offline with stored := some [],loaded := some [],visible := true}
def call := {joined with field := Expr.routineX}
#guard analyze .mysql routines call == [.routine]
#guard analyze .mysql {routines with visible := false} call == []
#guard analyze .mysql {routines with stored := none} call == []
#guard analyze .mysql {routines with loaded := some ["F_SQLFIX"]} call == []
#guard analyze .sqlite routines call == []

-- A concrete nonempty publication, with a rejection followed by two separate commits.
theorem three_paid :
    Delivered .sqlite sqlite offline rounds (atStep 3 good done) stream good ∧
    KernelRefinement.Refines (live .sqlite sqlite offline rounds (atStep 3 good done)) stream good := by
  have ok : run .sqlite sqlite offline rounds (atStep 3 good done) stream = some good := by
    decide +kernel
  have all := PostSQLFix.guarantees.sqlite.publish _ _ _ _ _ ok
  exact ⟨all.1,all.2.1⟩

-- Vary everything up to the execution interface, with no restrictions on the supplied renderer.
theorem no_literal_swap {D : Type} {d : Engine} {ev : Evidence D}
    (h : Verified d ev) (s : Snapshot) (log : Log D) (xs : List Offer) (r : Query → String) :
    run d ev s {(input good) with render := r} log xs ≠ some changed := by
  intro out
  have kept := h.frame out ((parse_iff src start).mp (by decide +kernel))
    ((parse_iff changed {target with predicate := some "t.id=2"}).mp (by decide +kernel))
  have eq : some "t.id=2" = some "t.id=1" := kept.1
  exact (by decide : some "t.id=2" ≠ some "t.id=1") eq

-- A constant empty analyzer cannot satisfy the new adapter.
theorem empty_analyzer_fails :
    ¬ AbstractAC.AdapterLaws { (bound .mysql offline (input good)) with
      analyze := fun _ => some [] } := by
  intro h
  have mem : Fault.source ∈ ([] : List Fault) :=
    (h.identity start [] .source rfl).mpr (by exact rfl)
  contradiction
#print axioms three_paid
#print axioms no_literal_swap
#print axioms empty_analyzer_fails
#print axioms cannot_drop
#check PostSQLFix.guarantees.sqlite.frame
#check PostSQLFix.guarantees.mysql.sameEdits
end SelectSQL.Examples
