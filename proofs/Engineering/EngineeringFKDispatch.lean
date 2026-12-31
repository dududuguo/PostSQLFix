import Proofs

/-! Bridges to FKBranchTargets and SQL witnesses for the MySQL adapter.
Indices are stable original block addresses. A three-leaf UNION below has
at most one authorized INNER route per leaf. No statement about natural
language intent or the cardinality of the resulting INNER joins is used. -/
set_option autoImplicit false
namespace EngineeringFKDispatch
open PostSQLFix PostSQLFix.FKBranch PostSQLFix.ScopeCTE.Scope

theorem preservesBare (inner : Context) (pre more tail : Block) (outer : Context)
    (c : String) (h : nearest c inner ≠ [] ∨ providers more c = []) :
    nearest c (inner ++ (pre ++ more ++ tail) :: outer) =
    nearest c (inner ++ (pre ++ tail) :: outer) := by
  rcases h with localRead | noExport
  · exact Proofs.Final.fk_branch_targets.1 _ _ _ _ _ _ localRead
  · exact Proofs.Final.fk_branch_targets.2.1 _ _ _ _ _ _ noExport

theorem endpoint (s : Site) (a c : String) (r : Source)
    (ok : s.valid) (fresh : hits s.block a = []) (one : hits s.extra a = [(a,r)])
    (unique : r.columns.count c = 1) :
    resolve a c [s.now] = .bound r.role c ↔ s.before < s.through :=
  PostSQLFix.Proofs.Final.fk_branch_targets.2.2.2.2.2.1 s a c r ok fresh one unique

theorem independentBatch (catalog : Catalog) (q : Query) (ts : List Ticket)
    (ok : Legal catalog q ts) :
    SlotPlan (blocks catalog) q (batch q ts) ts.toFinset ∧
      (∀ n, (batch q ts n).payload = (q n).payload) ∧
      (∀ u, SlotPlan (blocks catalog) q u ts.toFinset → u = batch q ts) := by
  have goals := PostSQLFix.Proofs.Final.fk_branch_targets.2.2.2.2.2.2.2.2.2
  have frame := goals.1 catalog q ts ok
  exact ⟨frame.1, frame.2, fun u h => (goals.2.1 catalog q ts u ok).mp h⟩

def indices := [0,1,2]
def mask (n : Nat) : List Nat := indices.filter fun i => n.testBit i
def applyMask (faults changes : List Nat) (extended : Bool) : Bool :=
  !changes.isEmpty && changes.all faults.contains &&
    (changes.length == 1 || (extended && faults.all changes.contains))

theorem noExtra (faults changes : List Nat) (extended : Bool)
    (ok : applyMask faults changes extended = true) :
    ∀ i ∈ changes, i ∈ faults := by
  simp [applyMask] at ok
  exact ok.1.2

theorem batchCloses (faults changes : List Nat)
    (ok : applyMask faults changes true = true) (many : changes.length ≠ 1) :
    ∀ i ∈ faults, i ∈ changes := by
  simp [applyMask,many] at ok
  exact ok.2

def hop := " JOIN u y ON x.a=y.a"

def renderMask (faults changes : List Nat) : String :=
  String.intercalate " UNION ALL " (indices.map fun i =>
    let ref := if faults.contains i then
      (if changes.contains i then "y.c" else "x.c") else "x.b"
    "SELECT " ++ ref ++ " FROM t x" ++ (if changes.contains i then hop else ""))

def bit (b : Bool) := toString b.toNat
def row (group before after : String) (legacy current : Bool) : IO Unit :=
  IO.println (String.intercalate "\t" [group,bit legacy,bit current,before,after])

def innerA : Block := [("w",⟨2,["a","extra"]⟩)]
def innerK : Block := [("v",⟨3,["k","d"]⟩)]
def newY : Block := [("y",⟨4,["a","c"]⟩)]
def oldX : Block := [("x",⟨1,["a","b"]⟩)]
def oldZ : Block := [("z",⟨5,["k","d"]⟩)]

def localName (inside : Block) :=
  nearest "a" [inside,oldX] == nearest "a" [inside,oldX ++ newY]
def qualifiedName (inside : Block) :=
  let outer := [("y",⟨6,["a"]⟩)]
  resolve "y" "a" [inside,oldX,outer] == resolve "y" "a" [inside,oldX ++ newY,outer]

def writeOn (early kept plain : Bool) : Bool :=
  let s : Site := ⟨oldX ++ oldZ, if early then 1 else 2, 2, newY⟩
  plain && kept && (resolve "y" "c" [s.now] == .bound 4 "c")

def onSql (early kept plain : Bool) (fixed : Bool) :=
  let edge := (if plain then " JOIN" else " LEFT JOIN") ++ " v z ON " ++
    (if fixed then "y.c" else "x.c") ++ (if fixed && !kept then "=z.d" else "=z.k")
  "SELECT x.a FROM t x" ++
    (if !fixed then edge else if early then hop ++ edge else edge ++ hop)

def dump : IO Unit := do
  for i in [1:8] do
    for j in [1:8] do
      let faults := mask i
      let edits := mask j
      row "union" (renderMask faults []) (renderMask faults edits)
        (applyMask faults edits false) (applyMask faults edits true)
  for (name,source) in [("w",innerA), ("v",innerK)] do
    let tail := ",(SELECT a FROM " ++ name ++ ") FROM t x"
    row "bare" ("SELECT x.c" ++ tail) ("SELECT y.c" ++ tail ++ hop) false (localName source)
  for (source,inside) in [("w y",[("y",⟨2,["a","extra"]⟩)]), ("v",innerK)] do
    let start := "SELECT 1 FROM w y WHERE EXISTS (SELECT "
    let tail := " WHERE EXISTS (SELECT y.a FROM " ++ source ++ "))"
    row "shadow" (start ++ "x.c FROM t x" ++ tail)
      (start ++ "y.c FROM t x" ++ hop ++ tail) false (qualifiedName inside)
  for early in [false,true] do
    for kept in [false,true] do
      for plain in [false,true] do
        row "on" (onSql early kept plain false) (onSql early kept plain true)
          false (writeOn early kept plain)
  for (table,col) in [("u","a"),("v","k")] do
    for correct in [true,false] do
      let key := if correct then "x.a" else "x.b"
      row "catalog" "SELECT x.c FROM t x"
        (s!"SELECT y.c FROM t x JOIN {table} y ON {key}=y.{col}")
        (table == "u" && correct) correct

#guard applyMask [0,2] [0,2] true
#guard !applyMask [0,2] [0,1,2] true
#guard !applyMask [0,1,2] [0,1] true
#guard !applyMask [0,2] [0,2] false
#guard localName innerA && !localName innerK
#guard !qualifiedName innerK && qualifiedName [("y",⟨2,["a"]⟩)]
#guard writeOn true true true && !writeOn false true true
end EngineeringFKDispatch
