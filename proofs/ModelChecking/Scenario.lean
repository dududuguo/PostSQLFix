import Explorer
import FirstBinding
import Examples
set_option autoImplicit false
namespace MC.Binding
open P0

/-- Fixed one-owner workload. Names are normalized. Site order is immutable.
    The independent oracle below sees only lists of requested column names. -/
inductive Shape where
  | start | moved | fresh | fixed | third | novel | repeated | clean | badFrame | unknown
  deriving Repr, DecidableEq
def Shape.name : Shape → String
  | .start => "start" | .moved => "cte" | .fresh => "fresh" | .fixed => "fixed"
  | .third => "third" | .novel => "novel" | .repeated => "repeat" | .clean => "finish"
  | .badFrame => "drop" | .unknown => "unknown"
def fields : Shape → List String
  | .start => ["acct_id","x","y","z"]
  | .moved => ["acct_id","x","y","id"]
  | .fresh => ["w","x","y","id"]
  | .fixed => ["id","x","y","id"]
  | .third => ["id","acct_id","id","id"]
  | .novel => ["id","w","id","id"]
  | .repeated => ["id","x","x","id"]
  | .clean | .badFrame | .unknown => ["id","id","id","id"]
def query (s : Shape) : Query :=
  match s with
  | .start => P0.Examples.origin
  | .moved | .fixed | .fresh => P0.Examples.multi [.cte] "u" (fields s)
  | .badFrame => P0.Examples.clean.map (fun b => {b with skeleton := ["other clause"]})
  | .unknown => [⟨false,[],[⟨"no_table","v"⟩],(fields s).map (fun f => ⟨"v",f⟩),["select",",",",",","]⟩]
  | _ => P0.Examples.multi [.derived] "v" (fields s)
def faults (s : Shape) := ((fields s).filter (· != "id")).eraseDups

inductive Mode where
  | rows | empty | failure | retry | swapped | originalOK | staleSnapshot
  deriving Repr, DecidableEq
def Mode.name : Mode → String
  | .rows => "binding" | .empty => "empty" | .failure => "infra"
  | .retry => "retry" | .swapped => "swapped" | .originalOK => "original"
  | .staleSnapshot => "snapshot"

def driver (m : Mode) : P0.Text.Driver :=
  {P0.Examples.collision .rows with observe := (fun x =>
    if x.sql = "input" then some ⟨x,if m = .originalOK then .rows else .sql⟩
    else match m with
      | .rows | .originalOK => some ⟨x,.rows⟩
      | .empty => some ⟨x,.empty⟩
      | .failure => some ⟨x,.infra⟩
      | .retry => some ⟨x,if x.request.point.spent = 1 then .infra else .empty⟩
      | .swapped => some ⟨{x with sql := "other"},.rows⟩
      | .staleSnapshot => some ⟨{x with request := {x.request with snapshot := some 99}},.rows⟩)}

inductive Action where
  | pick (s : Shape)
  | stale
  | missing
  | inject
  deriving Repr, DecidableEq
def Action.name : Action → String
  | .pick s => s.name
  | .stale => "stale" | .missing => "omit" | .inject => "inject"

def Action.target : Action → Shape
  | .pick s => s | .missing => .moved | .stale | .inject => .clean
def alphabet : List Action :=
  [.pick .moved,.pick .fresh,.pick .fixed,.pick .third,.pick .novel,
   .pick .repeated,.pick .clean,.pick .badFrame,.pick .unknown,.stale,.missing,.inject]

/-- Source and candidate are real P0 syntax. Malformed evidence is produced
    by changing one field at a time after normal evidence synthesis. -/
def propose (c : Context) (s : P0.State) (a : Action) : Offer :=
  let base := P0.Examples.offer c s (query a.target)
  match a with
  | .pick _ => base
  | .stale => {base with source := {base.source with executor := 999}}
  | .missing => {base with proof := {base.proof with links := []}}
  | .inject => {base with proof := {base.proof with links := [(.slot 0,.slot 0)]}}

structure Oracle where
  tip : Shape := .start
  earlier : List Shape := []
  retries : Nat := 0
  spent : Nat := 0
  deriving Repr, DecidableEq

def Oracle.past (o : Oracle) := (o.earlier.flatMap faults).eraseDups
def Oracle.retired (o : Oracle) := o.past.filter fun f => !(faults o.tip).contains f
def Oracle.stopped (o : Oracle) (m : Mode) :=
  m == .originalOK || o.retries >= 5 || o.spent >= 20 || o.tip == .clean
def Oracle.brokenInterval (o : Oracle) (t : Shape) :=
  (faults t).any fun f => !(faults o.tip).contains f && o.earlier.any fun s => (faults s).contains f
def Oracle.expectedResult (o : Oracle) (m : Mode) : Option Result :=
  if o.tip != .clean then none else
    match m with
    | .rows => some .rows
    | .empty | .retry => some .empty
    | _ => none

/-- No call to P0 evaluation, evidence, monitor, budget or history functions. -/
def predict (m : Mode) (o : Oracle) (a : Action) : Oracle × String :=
  let t := a.target
  let reject := fun why => ({o with retries := o.retries+1, spent := o.spent+1},why)
  if o.stopped m then (o,"stop")
  else if a == .stale then reject "source"
  else if a == .inject || a == .missing then reject "evidence"
  else if t == .unknown then reject "domain"
  else if t == .badFrame || ((fields o.tip).zip (fields t)).any
      (fun (x,y) => x == "id" && y != "id") then reject "frame"
  else if (faults t).length >= (faults o.tip).length then reject "rank"
  else if o.brokenInterval t then reject "history"
  else if t == .clean && !(m == .rows || m == .empty || (m == .retry && o.spent > 0))
    then reject "receipt"
  else (⟨t,o.tip :: o.earlier,0,o.spent+1⟩,if t == .clean then "publish" else "commit")
end MC.Binding
