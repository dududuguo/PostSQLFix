import Suite.Targets
set_option autoImplicit false
namespace Suite.Examples
open PostSQLFix.Transport

def x : Ref := ⟨"x","missing"⟩
def z : Ref := ⟨"z","fk"⟩
def y : Ref := ⟨"y","id"⟩
def u : Ref := ⟨"x","fk"⟩
def bad : Ref := ⟨"y","other"⟩
def ss : Level := [⟨"x",["fk"],"A"⟩,⟨"z",["fk"],"B"⟩,⟨"y",["id","other"],"C"⟩]
def bond (r : Ref) : Link := ⟨0,1,["0"],["1"],["x","z","y"],"y",⟨x,y⟩,⟨r,y⟩⟩
def msg (r : Ref) : Request := ⟨ss,[bond r],[⟨x,r⟩]⟩
def permit : Permit := ⟨11,0,1,x,z,y⟩

#guard boundary (msg z) == some .redirect
#guard boundary (msg u) == none
#guard boundary (msg bad) == some .collapse
#guard boundary (msg ⟨"later","id"⟩) == some .invisible
#guard boundary ⟨ss,[{bond z with introduced := "x"}],[]⟩ == some .disconnect
#guard boundary (msg ⟨"x","other"⟩) == some .unresolved
#guard boundary ⟨ss,[],[⟨u,z⟩]⟩ == some .bound
#guard extended 11 [permit] (msg z)
#guard !extended 12 [permit] (msg z)
#guard !extended 11 [permit,{permit with toRef := u}] (msg z)
#guard !extended 11 [{permit with toRef := bad}] (msg bad)

def node (r : Ref) := Tree.tip ⟨"ref",[r.role,r.col]⟩
def tree (r : Ref) := Tree.pair (node r) (node y)
def write (r : Ref) : Write := ⟨["0"],refCell x,refCell r⟩
def op (f : Family) (r : Ref) : Op := ⟨f,[(["1"],refCell y)],[write r]⟩
def issue : Occurrence := ⟨9,0,"x","column",⟨0,0⟩⟩

/- Two concrete successful paths through the same commit point.
   The test input is the ON subtree, with the role layout held externally. -/
def world (f : Family) (r : Ref) : Environment where
  snapshot := 11
  executor := 7
  analyze a := if a == tree x then some ⟨[issue],[op f r]⟩
               else if a == tree r then some ⟨[],[]⟩ else none
  compile a b := if a == tree x && b == tree r then some ⟨[msg r],[]⟩ else none
  redirects := [permit]
  correspondence := []
def beginState : Session := ⟨tree x,tree x,⟨{9},emptyMap,∅⟩,none⟩
def ticket (r : Ref) : ProofOfRun := ⟨11,7,tree x,tree r,.rows⟩
def start (r : Ref) (f : Family) := ready (world f r) beginState (tree r) .model (some (ticket r))
def layout : Layout := ⟨ss,[["0"]],[bond x]⟩
def site (r : Ref) : EditAt := ⟨["0"],⟨x,r⟩⟩
def certify (r : Ref) (f : Family) :=
  sealed (world f r) beginState (tree r) layout [site r] [bond r] .model (some (ticket r))

#guard (certify u .binding).isSome
#guard (start z .redirect).isSome
#guard !(start z .binding).isSome
#guard !(certify z .redirect).isSome
def test : Bag.Test Nat Nat := ⟨permit,
  fun a b => Bag.sqlEq (some a) (some b),
  fun a b => Bag.sqlEq (some a) (some b), [1,2,2],[2,3]⟩
def certifiedExample (qs : List (Bag.Test Nat Nat)) :=
  admitRoute (world .redirect z) qs beginState (tree z)
    ⟨layout,[site z],[bond z]⟩ .automatic (some (ticket z))
#guard (certifiedExample [test]).isSome
#guard !(certifiedExample []).isSome
#guard !(certifiedExample [{test with left := [4]}]).isSome
#guard !(certifiedExample [test,{test with actual := fun _ _ => .no}]).isSome
#guard !(certifiedExample [{test with label := {permit with ordinal := 3}}]).isSome
#guard !(start bad .redirect).isSome
#guard !(ready (world .binding u) beginState (tree u) .model none).isSome
#guard !(ready (world .binding u) beginState (tree u) .history
    (some {(ticket u) with executor := 8})).isSome
#guard !(ready (world .binding u) beginState (tree u) .history
    (some {(ticket u) with result := .error})).isSome
#guard !attest (tree x) (tree u) layout [] [bond u]
#guard !attest (tree x) (tree u) layout [site u] []
#guard !attest (tree x) (tree u) layout [site u] [{bond u with rightAddr := ["0"]}]
#guard !attest (tree x) (tree u) layout [site u,site u] [bond u]

def mid := tree ⟨"x","still_missing"⟩
#guard squash (image (tree x)) (diff (tree x) mid) (diff mid (tree u)) == [write u]
#guard (merged (world .binding u) beginState [mid,tree u] (some (ticket u))).isSome
#guard !(merged (world .binding u) beginState [mid,tree u] (some (ticket z))).isSome
#guard net (tree x) [mid,tree u,tree x] == []
#guard !screened (tree x) mid layout [site ⟨"x","still_missing"⟩] [bond ⟨"x","still_missing"⟩]
#guard (extract (image (tree x)) (image (tree u)) [op .binding u]).isSome
#guard !(extract (image (tree x)) (image (tree u)) [op .binding u,op .binding u]).isSome
#guard !(assemble (image (tree x)) [op .binding u] [op .binding u,op .binding u]).isSome

def graph : Graph := ⟨{⟨0,0⟩,⟨1,0⟩,⟨2,0⟩},[(⟨0,0⟩,⟨1,0⟩),(⟨1,0⟩,⟨0,0⟩)]⟩
#guard (closure graph {⟨0,0⟩}).card == 2
#guard (closure graph ∅).card == 0
#guard !validExports ⟨some ["u","u"],["a","b"],[2]⟩
#guard bindPort 2 ⟨some ["a"],["b"],[1]⟩ "a" == some ⟨2,0⟩
#guard resolve [[⟨"x",["tmp"],"A"⟩],ss] u == .hidden 0
#guard !captureFree [[],ss] ⟨"x",["fk"],"D"⟩ [u]

end Suite.Examples
