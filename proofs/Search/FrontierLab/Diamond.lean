import FrontierLab.Audit
import FrontierLab.Pruning
set_option autoImplicit false
namespace FrontierLab.Diamond
open Suite PostSQLFix.Transport Recovery

open Replay DFS Dominance

/- A fixed four-site binding fixture. The first two repairs commute on
   syntax, yet the two paths retire different transient diagnostics. -/
def old : Ref := ⟨"t","missing"⟩
def good : Ref := ⟨"t","id"⟩
def leafAt (b : Bool) := Suite.Examples.node (if b then good else old)
def query (a b c d : Bool) := Tree.pair (.pair (leafAt a) (leafAt b)) (.pair (leafAt c) (leafAt d))
def q0 := query false false false false
def qA := query true false false false
def qB := query false true false false
def qAB := query true true false false
def qC := query true true true false
def qD := query true true true true

def addrA : Addr := ["0","0"]
def addrB : Addr := ["0","1"]
def addrC : Addr := ["1","0"]
def addrD : Addr := ["1","1"]
def op (p : Addr) : Op := ⟨.binding,[],[⟨p,refCell old,refCell good⟩]⟩
def occ (x : Nat) : Occurrence := ⟨x,0,"t","binding",⟨0,x⟩⟩
def facts (ns : List Nat) (ps : List Addr) : Option Analysis :=
  some ⟨ns.map occ,ps.map op⟩
def analyze (t : Tree) :=
  if t == q0 then facts [0,1,2,3] [addrA,addrB]
  else if t == qA then facts [0,1,4] [addrB]
  else if t == qB then facts [0,1,5] [addrA]
  else if t == qAB then facts [0,1] [addrC]
  else if t == qC then facts [4] [addrD]
  else if t == qD then facts [] []
  else none
def packet : Request := ⟨[⟨"t",["id"],"T"⟩],[],[⟨old,good⟩]⟩
def world : Environment := ⟨11,7,analyze,
  fun s t => if [(q0,qA),(q0,qB),(qA,qAB),(qB,qAB),(qAB,qC),(qC,qD)].contains (s,t)
               then some ⟨[packet],[]⟩ else none,[],[]⟩
def root : Session := ⟨q0,q0,⟨{0,1,2,3},emptyMap,∅⟩,none⟩
def make (x y : Tree) (p : Addr) : Attempt :=
  ⟨⟨x,y,.lookup,[op p]⟩,if y == qD then some ⟨11,7,q0,qD,.rows⟩ else none⟩
def a := make q0 qA addrA
def b := make q0 qB addrB
def ab := make qA qAB addrB
def ba := make qB qAB addrA
def c := make qAB qC addrC
def d := make qC qD addrD
def left := follow world root [a,ab]
def right := follow world root [b,ba]
def idOf (t : Tree) := [q0,qA,qB,qAB,qC,qD].idxOf t
def keyPair : Keys := ⟨idOf,idOf⟩
def menu (s : Session) : List Trial :=
  [a,b,ab,ba,c,d].filterMap fun x => if x.offer.source == s.current then some ⟨x,false⟩ else none
def cfg (extra : Nat) : Config := ⟨world,keyPair,⟨5,20,extra⟩,4,2,menu⟩
def first : Event := ⟨0,1,q0,some qA,some a⟩
def second : Event := ⟨1,1,qA,some qAB,some ab⟩
def refused : Event := ⟨2,1,qAB,some qC,none⟩
def decline : Event := ⟨2,1,qAB,none,none⟩
def run (g : Config) (e : Event) : Option Machine := do
  let cp ← replay world keyPair 5 (seed root) [first,second,e]
  return finish g (start g cp)
def publishedSQL (x : Option Machine) := x.bind fun m => m.winner.map Session.current

/- Same raw keys, same canonical active set, same history, different locks. -/
def rawRoot : Snapshot := ⟨{1,2,3,4},emptyMap,∅⟩
def straight := commit rawRoot {7,8} [(1,7),(2,8)]
def swapped := commit rawRoot {7,8} [(1,8),(2,7)]

structure Goals : Prop where
  reachable : ∃ l r, left = some l ∧ right = some r ∧
    l.current = qAB ∧ r.current = qAB ∧ synced world l ∧ synced world r
  history : ∀ l r, left = some l → right = some r →
    l.ledger.raw = r.ledger.raw ∧ l.ledger.names = r.ledger.names ∧
    l.ledger.history = {2,3,4} ∧ r.ledger.history = {2,3,5}
  incomparable : ∀ l r, left = some l → right = some r → ¬ Sim l r ∧ ¬ Sim r l
  obstruction : (follow world root [a,ab,c]).isSome = false ∧ wins world root [b,ba,c,d] qD
  unsoundKey : ∃ l r, left = some l ∧ right = some r ∧
    Replay.edge keyPair l qC = Replay.edge keyPair r qC ∧ applyOne world l c = none ∧ (applyOne world r c).isSome
  cacheSeparates : ∀ l r, left = some l → right = some r →
    Cache.Bad world ⟨l,c.offer,c.proofOfRun⟩ ∧
    ¬ Cache.Hit [⟨l,c.offer,c.proofOfRun⟩] ⟨r,c.offer,c.proofOfRun⟩
  blocked : ∃ m, run (cfg 4) refused = some m ∧ m.winner = none ∧ m.log.length = 2
  recovered : ∃ m t, run (cfg 4) decline = some m ∧ m.winner = some t ∧
    t.current = qD ∧ m.core.bill.spent = 7 ∧ m.core.bill.trials = 4 ∧
    m.core.bill.used (idOf qAB) = 2 ∧ Model.CleanReceipt world root t
  exactBudget : ∀ n, publishedSQL (run (cfg n) decline) = some qD ↔ 4 ≤ n
  singleWidth : publishedSQL (run {cfg 8 with width := 1} decline) = none
  depthCut : publishedSQL (run {cfg 8 with depth := 3} decline) = none
  locks : ∃ x y, straight = some x ∧ swapped = some y ∧ x.raw = y.raw ∧
    active x = active y ∧ x.history = y.history ∧ x.names ≠ y.names ∧
    (commit x {1} [(7,1)]).isSome ∧ commit y {1} [(7,1)] = none

#guard left.isSome && right.isSome
#guard !(follow world root [a,ab,c]).isSome
#guard (follow world root [b,ba,c,d]).isSome
#guard publishedSQL (run (cfg 4) decline) == some qD
#guard publishedSQL (run (cfg 3) decline) == none
#guard ((run (cfg 4) refused).map fun m => m.log.length) == some 2
#guard (straight.bind fun s => commit s {1} [(7,1)]).isSome
#guard !(swapped.bind fun s => commit s {1} [(7,1)]).isSome
end FrontierLab.Diamond
