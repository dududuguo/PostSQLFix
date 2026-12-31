import Mathlib.Data.Finset.Card

/-!
The one-LEFT-JOIN subset of validation/mysql_grouping.py::_local_facts.
`known` means a sufficient functional dependency, not a completeness claim.
All references are resolved, names are normalized, and the comparison uses
the same key domain on both sides. A result marked unknown can still be
accepted by MySQL through dependencies outside this deliberately small model.

The archived engineering-before-correlated version looked up only derived
keys. The reference also uses primary and catalog-verified UNIQUE NOT NULL
keys, including composite keys. The optional right input can be a grouped
CTE with one directly exposed grouping key. Aliases x and y denote roles.
-/
set_option autoImplicit false
namespace EngineeringLeftJoin

abbrev Cols := Finset String

structure Source where
  table : String
  columns : Cols
  primary : Cols
  uniqueNotNull : List Cols
  grouped : Option Cols

def t : Source := ⟨"t", {"a","b"}, {"a"}, [], none⟩
def u : Source := ⟨"u", {"a","c"}, {"a"}, [], none⟩
def v : Source := ⟨"v", {"a","b","c"}, ∅, [{"a","b"}], none⟩
def w : Source := ⟨"w", {"a","b","c"}, ∅, [], none⟩
def q : Source := ⟨"q", {"a","c"}, ∅, [], some {"a"}⟩

inductive Role where
  | x | y
  deriving Repr, DecidableEq

structure Ref where
  role : Role
  column : String
  deriving Repr, DecidableEq

def Ref.sql (r : Ref) : String := (if r.role == .x then "x." else "y.") ++ r.column

def xa : Ref := ⟨.x,"a"⟩
def xb : Ref := ⟨.x,"b"⟩
def ya : Ref := ⟨.y,"a"⟩
def yb : Ref := ⟨.y,"b"⟩
def yc : Ref := ⟨.y,"c"⟩

/-- Conjunctions of WHERE clauses are flattened. A disjunction or an
inequality is an explicit negative control. -/
inductive Filter where
  | literal (r : Ref)
  | reversed (r : Ref)
  | interval (r : Ref)
  | disj (r : Ref)
  deriving Repr, DecidableEq

def Filter.sql : Filter → String
  | .literal r => r.sql ++ "=1"
  | .reversed r => "1=" ++ r.sql
  | .interval r => r.sql ++ ">1"
  | .disj r => "(" ++ r.sql ++ "=1 OR " ++ r.sql ++ "=2)"

def Filter.constant : Filter → Option Ref
  | .literal r | .reversed r => some r
  | .interval _ | .disj _ => none

/-- The order of operands is immaterial. The grouped guard and two-edge
cases need additional premises beyond the initial one-edge check. -/
inductive Predicate where
  | eq (lhs rhs : Ref)
  | additional (lhs rhs extra : Ref)
  | pair (l₁ r₁ l₂ r₂ : Ref)
  deriving Repr, DecidableEq

def Predicate.sql : Predicate → String
  | .eq l r => l.sql ++ "=" ++ r.sql
  | .additional l r g => l.sql ++ "=" ++ r.sql ++ " AND " ++ g.sql ++ "=1"
  | .pair a b c d => a.sql ++ "=" ++ b.sql ++ " AND " ++ c.sql ++ "=" ++ d.sql

def Predicate.edge : Predicate → Option (String × String)
  | .eq ⟨.x,a⟩ ⟨.y,b⟩ | .eq ⟨.y,b⟩ ⟨.x,a⟩ => some (a,b)
  | _ => none

structure Query where
  lhs : Source
  rhs : Source
  pred : Predicate
  groups : List Ref
  filters : List Filter
  probe : Ref

def Query.sql (s : Query) : String :=
  let head := if s.rhs.table == "q" then
    "WITH q AS (SELECT a,COUNT(*) AS c FROM t GROUP BY a) " else ""
  let wherePart := if s.filters.isEmpty then ""
    else " WHERE " ++ String.intercalate " AND " (s.filters.map Filter.sql)
  head ++ "SELECT " ++ s.probe.sql ++ ", COUNT(*) FROM " ++ s.lhs.table ++
    " AS x LEFT JOIN " ++ s.rhs.table ++ " AS y ON " ++ s.pred.sql ++ wherePart ++
    " GROUP BY " ++ String.intercalate ", " (s.groups.map Ref.sql)

structure Facts where
  x : Cols
  y : Cols
  deriving DecidableEq

def Facts.has (f : Facts) (r : Ref) : Bool :=
  match r.role with
  | .x => decide (r.column ∈ f.x)
  | .y => decide (r.column ∈ f.y)

def selectRole (refs : List Ref) (role : Role) : Cols :=
  ((refs.filter fun r => r.role == role).map Ref.column).toFinset

def seeds (s : Query) : Facts :=
  let refs := s.groups ++ s.filters.filterMap Filter.constant
  ⟨selectRole refs .x, selectRole refs .y⟩

def keys (checked : Bool) (src : Source) : List Cols :=
  match src.grouped with
  | some ks => [ks]
  | none => if checked then src.primary :: src.uniqueNotNull else []

/-- Empty or partial keys do not determine a row. -/
def expand (checked : Bool) (src : Source) (known : Cols) : Cols :=
  if ∃ k ∈ keys checked src, k ≠ ∅ ∧ k ⊆ known then known ∪ src.columns else known

def through (checked : Bool) (src : Source) (pred : Predicate) (left right : Cols) : Cols :=
  match pred.edge with
  | none => right
  | some (a,b) =>
    if a ∈ left ∧ (checked = true ∨ src.grouped = some {b}) then insert b right else right

/-- The archived fallback processed equality before expanding derived keys.
The first extension closes the left role, follows one unconditional edge,
then closes the right role. This intermediate model is retained to identify
the effects of the additional guarded and paired rules independently. -/
def derive (checked : Bool) (lhs rhs : Source) (pred : Predicate) (seed : Facts) : Facts :=
  let left := expand checked lhs seed.x
  let next := through checked rhs pred (if checked then left else seed.x) seed.y
  ⟨left,expand checked rhs next⟩

/-- Strong-side inputs determine which right rows match only when every
strong-side reference of the ON condition is known. A right-only equality
is symmetric, since a NULL-extended row displays NULL for both operands.
No branch writes to the preserved role. -/
def strengthenRight (pred : Predicate) (x y : Cols) : Cols :=
  match pred with
  | .eq ⟨.y,a⟩ ⟨.y,b⟩ =>
    if a ∈ y ∨ b ∈ y then insert a (insert b y) else y
  | .additional l r ⟨.x,g⟩ =>
    match (Predicate.eq l r).edge with
    | some (a,b) => if a ∈ x ∧ g ∈ x then insert b y else y
    | none => y
  | .pair l r a b =>
    match (Predicate.eq l r).edge, (Predicate.eq a b).edge with
    | some (lx,ry), some (ax,byCol) =>
      if lx ∈ x ∧ ax ∈ x then insert ry (insert byCol y) else y
    | _, _ => y
  | _ => y

def strengthened (lhs rhs : Source) (pred : Predicate) (seed : Facts) : Facts :=
  let first := derive true lhs rhs pred seed
  let y := strengthenRight pred first.x first.y
  ⟨first.x,expand true rhs y⟩

def localFacts (checked : Bool) (s : Query) : Facts :=
  if checked then strengthened s.lhs s.rhs s.pred (seeds s)
  else derive false s.lhs s.rhs s.pred (seeds s)

def verdict (checked : Bool) (s : Query) : String :=
  if (localFacts checked s).has s.probe then "known" else "unknown"

/-! Catalog evidence and one-way propagation. -/

theorem determinant (src : Source) (known : Cols) (col : String)
    (hc : col ∈ src.columns) (hn : col ∉ known) :
    col ∈ expand true src known ↔ ∃ k ∈ keys true src, k ≠ ∅ ∧ k ⊆ known := by
  unfold expand
  split <;> simp_all

theorem completeComposite (known : Cols) (hn : "c" ∉ known) :
    "c" ∈ expand true v known ↔ "a" ∈ known ∧ "b" ∈ known := by
  rw [determinant v known "c" (by decide) hn]
  simp [keys,v,Finset.insert_subset_iff]

theorem noKey (known : Cols) : expand true w known = known := by
  simp [expand,keys,w]

theorem sameRole (lhs rhs : Source) (pred : Predicate) (x y z : Cols) :
    (derive true lhs rhs pred ⟨x,y⟩).x = (derive true lhs rhs pred ⟨x,z⟩).x := rfl

theorem orientation (lhs rhs : Source) (s : Facts) (l r : Ref) :
    derive true lhs rhs (.eq l r) s = derive true lhs rhs (.eq r l) s := by
  obtain ⟨roleL,a⟩ := l
  obtain ⟨roleR,b⟩ := r
  cases roleL <;> cases roleR <;> rfl

theorem directPropagation (rhs : Source) (a b : String) (x y : Cols) :
    b ∈ through true rhs (.eq ⟨.x,a⟩ ⟨.y,b⟩) x y ↔ a ∈ x ∨ b ∈ y := by
  simp [through,Predicate.edge]
  split <;> simp_all

theorem singleEdgeGuarded (lhs rhs : Source) (s : Facts) (x y e : Ref) :
    (derive true lhs rhs (.additional x y e) s).y = expand true rhs s.y := rfl

theorem singleEdgeTwoConjuncts (lhs rhs : Source) (s : Facts) (a b c d : Ref) :
    (derive true lhs rhs (.pair a b c d) s).y = expand true rhs s.y := rfl

/-! Finite differential corpus. All input rows may be empty. The oracle
tests the analyzer's positive knowledge, not the result of query execution. -/

structure Case where
  category : String
  reason : String
  query : Query

def sample (lhs rhs : Source) (onClause : Predicate) (gs : List Ref) (fs : List Filter)
    (probe : Ref) : Query := ⟨lhs,rhs,onClause,gs,fs,probe⟩

def direct : Predicate := .eq xa ya
def indirect : Predicate := .eq xb ya

def primaryCases : List Case :=
  let predicates : List (String × Predicate) :=
    [("simple equality", direct), ("reversed equality",.eq ya xa),
     ("left PK determines the actual join input",indirect),
     ("extra left condition",.additional xa ya xb),
     ("same left role",.eq xa xb),("same right role",.eq ya yc)]
  let groups := [[xa],[xb],[ya],[yc],[xa,ya]]
  predicates.flatMap fun (note,pred) => groups.flatMap fun gs =>
    [xa,xb,ya,yc].map fun probe =>
      ⟨"primary",note,sample t u pred gs [] probe⟩

def compositeCases : List Case :=
  let predicates : List (String × Predicate) :=
    [("first key component",direct),("second key component",.eq xb yb),
     ("compound ON uses both left inputs",.pair xa ya xb yb)]
  let groups := [[xa],[xb],[ya],[yb],[xa,yb],[xa,ya],[ya,yb]]
  predicates.flatMap fun (note,pred) => groups.flatMap fun gs =>
    [ya,yb,yc].map fun probe =>
      ⟨"composite",note,sample t v pred gs [] probe⟩

def compositeLeftCases : List Case :=
  let groups := [[xa],[xb],[xa,xb],[ya]]
  let filters : List (List Filter) :=
    [[],[.literal xa],[.reversed xb],[.interval xa],[.disj xb]]
  groups.flatMap fun gs => filters.flatMap fun fs =>
    [⟨.x,"c"⟩,ya,yc].map fun probe =>
      ⟨"composite","join through a nonkey input of a composite-key table",
       sample v u (.eq ⟨.x,"c"⟩ ya) gs fs probe⟩

def whereCases : List Case :=
  let filters : List (String × List Filter) :=
    [("constant supplies missing key",[.literal yb]),
     ("reversed literal",[.reversed yb]),
     ("left key and second right component",[.literal xa,.literal yb]),
     ("right literal alone",[.literal ya]),
     ("both right components",[.literal ya,.literal yb]),
     ("range does not determine key",[.interval yb]),
     ("disjunction does not determine key",[.disj yb])]
  filters.flatMap fun (note,fs) =>
    [direct,.additional xa ya xb].flatMap fun pred =>
      [[xa],[xb]].flatMap fun gs => [xb,yc].map fun probe =>
        ⟨"where",note,sample t v pred gs fs probe⟩

def controlCases : List Case :=
  let groups := [[xa],[xb],[ya],[xa,ya]]
  let predicates := [direct,indirect,Predicate.additional xa ya xb]
  let selfJoin := groups.flatMap fun gs => predicates.flatMap fun pred =>
    [xb,yb].map fun probe =>
      Case.mk "self" "separate occurrences of t" (sample t t pred gs [] probe)
  let derived := groups.flatMap fun gs => predicates.flatMap fun pred =>
    [ya,yc].map fun probe =>
      Case.mk "cte" "direct export of a grouping key" (sample t q pred gs [] probe)
  let missing := groups.flatMap fun gs => predicates.flatMap fun pred =>
    [ya,yc].map fun probe =>
      Case.mk "no_key" "right equality can establish a column without a full determinant"
        (sample t w pred gs [] probe)
  selfJoin ++ derived ++ missing

def corpus := primaryCases ++ compositeCases ++ compositeLeftCases ++ whereCases ++ controlCases

def dump : IO Unit :=
  for c in corpus do
    let s := c.query
    IO.println (String.intercalate "\t" [c.category,verdict false s,verdict true s,
      s.probe.sql,c.reason,s.sql])

theorem missingBaseKeys :
    verdict false (sample t u direct [xa] [] xb) = "unknown" ∧
    verdict false (sample t u direct [xa] [] yc) = "unknown" ∧
    verdict true (sample t u direct [xa] [] xb) = "known" ∧
    verdict true (sample t u direct [xa] [] yc) = "known" := by
  decide +kernel

theorem noReversePropagation :
    verdict true (sample t u direct [ya] [] xb) = "unknown" ∧
    verdict true (sample t u direct [ya] [] yc) = "known" := by
  decide +kernel

theorem compositeBoundary :
    verdict true (sample t v direct [xa] [] yc) = "unknown" ∧
    verdict true (sample t v direct [xa,yb] [] yc) = "known" ∧
    verdict true (sample t v direct [xa] [.literal yb] yc) = "known" ∧
    verdict true (sample t v direct [xa] [.disj yb] yc) = "unknown" := by
  decide +kernel

#guard verdict true (sample t t direct [ya] [] xb) == "unknown"
#guard verdict true (sample t t direct [xa] [] yb) == "known"
#guard verdict true (sample t w direct [xa] [] yc) == "unknown"
#guard verdict true (sample t w direct [xa] [] ya) == "known"
#guard verdict true (sample t u (.additional xa ya xb) [xa] [] yc) == "known"
#guard verdict true (sample w u (.additional xa ya xb) [xa] [] yc) == "unknown"
#guard verdict true (sample t v (.pair xa ya xb yb) [xa,xb] [] yc) == "known"
#guard verdict true (sample w v (.pair xa ya xb yb) [xa] [] yc) == "unknown"
#guard verdict true (sample t q direct [xa] [] yc) == "known"
#guard verdict false (sample t q direct [xa] [] yc) == "known"
#guard verdict true (sample t q indirect [xa] [] yc) == "known"
#guard verdict false (sample t q indirect [xa] [] yc) == "unknown"
#guard corpus.length == 371

/-! The patched Python implementation calls close on both roles before
propagation, and again on the right after an insertion. These lemmas justify
eliminating the first right-side call in the three-phase reference. -/

theorem expandInsert (src : Source) (known : Cols) (col : String) :
    expand true src (insert col (expand true src known)) = expand true src (insert col known) := by
  by_cases h : ∃ k ∈ keys true src, k ≠ ∅ ∧ k ⊆ known
  · obtain ⟨k,hk,ne,sub⟩ := h
    have h₀ : expand true src known = known ∪ src.columns :=
      if_pos ⟨k,hk,ne,sub⟩
    rw [h₀]
    have h₁ : ∃ k ∈ keys true src, k ≠ ∅ ∧ k ⊆ insert col known :=
      ⟨k,hk,ne,Finset.Subset.trans sub (Finset.subset_insert _ _)⟩
    have h₂ : ∃ k ∈ keys true src, k ≠ ∅ ∧ k ⊆ insert col (known ∪ src.columns) :=
      ⟨k,hk,ne,Finset.Subset.trans sub
        (Finset.Subset.trans Finset.subset_union_left (Finset.subset_insert _ _))⟩
    simp only [expand, if_pos h₁, if_pos h₂]
    ext a
    simp only [Finset.mem_union, Finset.mem_insert]
    tauto
  · have h₀ : expand true src known = known := if_neg h
    rw [h₀]

def pythonDerive (lhs rhs : Source) (p : Predicate) (s : Facts) : Facts :=
  let x := expand true lhs s.x
  let y := expand true rhs s.y
  match p.edge with
  | none => ⟨x,y⟩
  | some (a,b) =>
    if a ∈ x then ⟨x,expand true rhs (insert b y)⟩ else ⟨x,y⟩

theorem pythonExact (lhs rhs : Source) (p : Predicate) (s : Facts) :
    pythonDerive lhs rhs p s = derive true lhs rhs p s := by
  unfold pythonDerive derive through
  cases he : p.edge with
  | none => rfl
  | some pair =>
    obtain ⟨a,b⟩ := pair
    by_cases ha : a ∈ expand true lhs s.x <;> simp [ha,expandInsert]

theorem expandGrows (checked : Bool) (s : Source) (cols : Cols) :
    cols ⊆ expand checked s cols := by
  unfold expand
  split
  · exact Finset.subset_union_left
  · exact Finset.Subset.refl _

theorem oldKeyStillAvailable (s : Source) (k : Cols) (h : k ∈ keys false s) :
    k ∈ keys true s := by
  unfold keys at *
  cases hq : s.grouped <;> simp_all

theorem expandExtension (s : Source) (a b : Cols) (h : a ⊆ b) :
    expand false s a ⊆ expand true s b := by
  unfold expand
  split
  · rename_i h₀
    obtain ⟨k,hk,ne,sub⟩ := h₀
    have hb : ∃ k ∈ keys true s, k ≠ ∅ ∧ k ⊆ b :=
      ⟨k,oldKeyStillAvailable s k hk,ne,Finset.Subset.trans sub h⟩
    rw [if_pos hb]
    exact Finset.union_subset_union h (Finset.Subset.refl _)
  · exact Finset.Subset.trans h (expandGrows _ _ _)

theorem edgeExtension (rhs : Source) (pred : Predicate) (x y z : Cols) (h : x ⊆ y) :
    through false rhs pred x z ⊆ through true rhs pred y z := by
  unfold through
  cases pred.edge with
  | none => exact Finset.Subset.refl _
  | some pair =>
    obtain ⟨a,b⟩ := pair
    simp only
    split
    · rename_i hp
      simp [h hp.1]
    · split
      · exact Finset.subset_insert _ _
      · exact Finset.Subset.refl _

/-- This extension never loses a column that the previous fallback could
already establish. This does not turn a negative result into a SQL error. -/
theorem conservesKnowledge (lhs rhs : Source) (p : Predicate) (s : Facts) :
    (derive false lhs rhs p s).x ⊆ (pythonDerive lhs rhs p s).x ∧
    (derive false lhs rhs p s).y ⊆ (pythonDerive lhs rhs p s).y := by
  rw [pythonExact]
  exact ⟨expandExtension lhs _ _ (Finset.Subset.refl _),
    expandExtension rhs _ _ (edgeExtension rhs p _ _ _ (expandGrows true lhs s.x))⟩

/-! The second extension. Its dependence on the strong-side inputs is
checked explicitly in the syntax model and again below on finite rows. -/

theorem strengthenGrows (p : Predicate) (x y : Cols) :
    y ⊆ strengthenRight p x y := by
  unfold strengthenRight
  split
  · split
    · exact Finset.Subset.trans (Finset.subset_insert _ _) (Finset.subset_insert _ _)
    · exact Finset.Subset.refl _
  · split
    · split
      · exact Finset.subset_insert _ _
      · exact Finset.Subset.refl _
    · exact Finset.Subset.refl _
  · split
    · split
      · exact Finset.Subset.trans (Finset.subset_insert _ _) (Finset.subset_insert _ _)
      · exact Finset.Subset.refl _
    · exact Finset.Subset.refl _
  · exact Finset.Subset.refl _

theorem strengthenedExtension (lhs rhs : Source) (pred : Predicate) (s : Facts) :
    (derive true lhs rhs pred s).x = (strengthened lhs rhs pred s).x ∧
    (derive true lhs rhs pred s).y ⊆ (strengthened lhs rhs pred s).y :=
  ⟨rfl,Finset.Subset.trans (strengthenGrows _ _ _) (expandGrows _ _ _)⟩

theorem noBackPropagation (lhs rhs : Source) (p : Predicate) (x y z : Cols) :
    (strengthened lhs rhs p ⟨x,y⟩).x = (strengthened lhs rhs p ⟨x,z⟩).x := rfl

theorem guardedCriterion (x y : Cols) (a b g : String) (hb : b ∉ y) :
    b ∈ strengthenRight (.additional ⟨.x,a⟩ ⟨.y,b⟩ ⟨.x,g⟩) x y ↔ a ∈ x ∧ g ∈ x := by
  simp only [strengthenRight,Predicate.edge]
  split <;> simp_all

theorem pairedCriterion (x y : Cols) (a b c d : String) (hb : b ∉ y) :
    b ∈ strengthenRight (.pair ⟨.x,a⟩ ⟨.y,b⟩ ⟨.x,c⟩ ⟨.y,d⟩) x y ↔ a ∈ x ∧ c ∈ x := by
  simp only [strengthenRight,Predicate.edge]
  split <;> simp_all

theorem sameRightCriterion (x y : Cols) (a b : String) :
    a ∈ strengthenRight (.eq ⟨.y,a⟩ ⟨.y,b⟩) x y ↔ a ∈ y ∨ b ∈ y := by
  simp only [strengthenRight]
  split <;> simp_all

theorem observedBoundaries :
    verdict true (sample w u (.additional xa ya xb) [xa] [] yc) = "unknown" ∧
    verdict true (sample t u (.additional xa ya xb) [xa] [] yc) = "known" ∧
    verdict true (sample t v (.pair xa ya xb yb) [xa] [] yc) = "known" ∧
    verdict true (sample t u (.eq ya yc) [yc] [] ya) = "known" := by
  decide +kernel

#guard verdict true (sample w v (.pair xa ya xb yb) [xa,xb] [] yc) == "known"
#guard verdict true (sample w u (.additional xa ya xb) [xa] [.literal xb] yc) == "known"
#guard verdict true (sample t u (.eq xa xb) [xa] [] yc) == "unknown"
#guard verdict true (sample t u (.eq ya yc) [yc] [] xb) == "unknown"

namespace Rows

/-- Each cell is already normalized for the equality used by this query.
The two columns denote the participating positions, not a full SQL row. -/
abbrev Cell := Option Nat
abbrev Row := Cell × Cell
abbrev OnTest := Row → Row → Bool

def hit (x y : Cell) := x.isSome && x == y
def guardedEq (l r : Row) := hit l.1 r.1 && hit l.2 (some 1)
def pairedEq (l r : Row) := hit l.1 r.1 && hit l.2 r.2
def sameRight (_l r : Row) := hit r.1 r.2

/-- A match displays a real right row, and an unmatched input displays
two NULLs. Only membership is needed for a functional dependency. -/
inductive Shown (p : OnTest) (rs : List Row) (l : Row) : Row → Prop where
  | found (r : Row) : r ∈ rs → p l r = true → Shown p rs l r
  | missing : (∀ r ∈ rs, p l r = false) → Shown p rs l (none,none)

theorem hitEq {x y : Cell} (h : hit x y = true) : x = y := by
  simp [hit] at h
  exact h.2

/-- Matched and NULL-extended outputs cannot mix when the set of ON
matches is determined by the group. Repeated matched rows must agree
only on the projected key, not on every column. -/
theorem determined {α : Type} {p : OnTest} {rs : List Row} {l l' r r' : Row}
    (get : Row → α) (a : Shown p rs l r) (b : Shown p rs l' r')
    (same : ∀ z, p l z = p l' z)
    (agree : ∀ x y, p l x = true → p l' y = true → get x = get y) :
    get r = get r' := by
  cases a with
  | found _ hx ho =>
    cases b with
    | found _ _ hb => exact agree _ _ ho hb
    | missing m =>
      have bad := m _ hx
      rw [← same,ho] at bad
      contradiction
  | missing m =>
    cases b with
    | found _ hy hb =>
      have bad := m _ hy
      rw [same,hb] at bad
      contradiction
    | missing _ => rfl

theorem guardedSound {rs : List Row} {l l' r r' : Row}
    (a : Shown guardedEq rs l r) (b : Shown guardedEq rs l' r')
    (hk : l.1 = l'.1) (hg : l.2 = l'.2) : r.1 = r'.1 := by
  refine determined Prod.fst a b (by intro z; simp [guardedEq,hk,hg]) ?_
  intro x y hx hy
  simp only [guardedEq,Bool.and_eq_true] at hx hy
  have h₁ := hitEq hx.1
  have h₂ := hitEq hy.1
  exact h₁.symm.trans (hk.trans h₂)

theorem pairedSound {rs : List Row} {l l' r r' : Row}
    (a : Shown pairedEq rs l r) (b : Shown pairedEq rs l' r')
    (hk : l.1 = l'.1) (hg : l.2 = l'.2) : r = r' := by
  refine determined id a b (by intro z; simp [pairedEq,hk,hg]) ?_
  intro x y hx hy
  simp only [pairedEq,Bool.and_eq_true] at hx hy
  obtain ⟨ha,hb⟩ := hx
  obtain ⟨hc,hd⟩ := hy
  exact Prod.ext ((hitEq ha).symm.trans (hk.trans (hitEq hc)))
                 ((hitEq hb).symm.trans (hg.trans (hitEq hd)))

theorem sameRightSound {rs : List Row} {l r : Row}
    (h : Shown sameRight rs l r) : r.1 = r.2 := by
  cases h with
  | found _ _ h => exact hitEq h
  | missing _ => rfl

theorem sameRightGrouped {rs : List Row} {l l' r r' : Row}
    (h : Shown sameRight rs l r) (h' : Shown sameRight rs l' r')
    (hg : r.2 = r'.2) : r.1 = r'.1 :=
  (sameRightSound h).trans (hg.trans (sameRightSound h').symm)

/-- Without a determined guard, two rows with the same first column can
produce a match and an outer NULL even on a singleton right input. -/
theorem guardNeeded :
    ∃ l l' r r' : Row,
      l.1 = l'.1 ∧ Shown guardedEq [(some 2,some 0)] l r ∧
      Shown guardedEq [(some 2,some 0)] l' r' ∧ r.1 ≠ r'.1 := by
  refine ⟨(some 2,some 1),(some 2,some 0),(some 2,some 0),(none,none),rfl,
          .found _ (by simp) (by decide),.missing ?_,by decide⟩
  simp [guardedEq,hit]

end Rows

/-! Literal scheduler of the strengthened Python fallback. Each equality
is examined in both directions, but only right-hand destinations are
writable. Right-to-right propagation does not require strong-side coverage.
The original three-phase abstraction is compared independently in corpus. -/

def Predicate.atoms : Predicate → List (Ref × Ref)
  | .eq a b | .additional a b _ => [(a,b),(b,a)]
  | .pair a b c d => [(c,d),(d,c),(a,b),(b,a)]

def Predicate.strong (p : Predicate) : Cols :=
  let extra := match p with | .additional _ _ g => [g] | _ => []
  selectRole (p.atoms.map Prod.fst ++ extra) .x

def mark (x : Cols) (strongOK : Bool) (y : Cols) (e : Ref × Ref) : Cols :=
  if e.2.role == .y && (Facts.mk x y).has e.1 && (e.1.role == .y || strongOK) then
    insert e.2.column y
  else y

def scanRight (rhs : Source) (p : Predicate) (x y : Cols) : Cols :=
  expand true rhs (p.atoms.foldl (mark x (decide (p.strong ⊆ x))) y)

def saturate (rhs : Source) (p : Predicate) (x : Cols) : Nat → Cols → Cols
  | 0, y => y
  | n+1, y =>
    let next := scanRight rhs p x y
    if next.card == y.card then y else saturate rhs p x n next

def bound (rhs : Source) (p : Predicate) (initial : Cols) : Cols :=
  initial ∪ rhs.columns ∪ (p.atoms.map (fun e => e.2.column)).toFinset

def pythonSaturated (s : Query) : Facts :=
  let seed := seeds s
  let x := expand true s.lhs seed.x
  let y := expand true s.rhs seed.y
  ⟨x,saturate s.rhs s.pred x ((bound s.rhs s.pred y).card + 1) y⟩

theorem scanGrows (rhs : Source) (p : Predicate) (x y : Cols) :
    y ⊆ scanRight rhs p x y := by
  have hm : ∀ (es : List (Ref × Ref)) (ys : Cols),
      ys ⊆ es.foldl (mark x (decide (p.strong ⊆ x))) ys := by
    intro es
    induction es with
    | nil => intro ys; exact Finset.Subset.refl _
    | cons e es ih =>
      intro ys
      refine Finset.Subset.trans ?_ (ih (mark x (decide (p.strong ⊆ x)) ys e))
      unfold mark
      split
      · exact Finset.subset_insert _ _
      · exact Finset.Subset.refl _
  exact Finset.Subset.trans (hm _ _) (expandGrows _ _ _)

theorem scanBound (rhs : Source) (p : Predicate) (x y cap : Cols)
    (hy : y ⊆ cap) (hr : rhs.columns ⊆ cap) (hp : ∀ e ∈ p.atoms, e.2.column ∈ cap) :
    scanRight rhs p x y ⊆ cap := by
  have hm : ∀ (es : List (Ref × Ref)) (ys : Cols), ys ⊆ cap →
      (∀ e ∈ es, e.2.column ∈ cap) →
      es.foldl (mark x (decide (p.strong ⊆ x))) ys ⊆ cap := by
    intro es
    induction es with
    | nil => intro ys h _; exact h
    | cons e es ih =>
      intro ys h he
      apply ih _ _ (fun a ha => he a (List.mem_cons_of_mem _ ha))
      unfold mark
      split
      · exact Finset.insert_subset (he e List.mem_cons_self) h
      · exact h
  have h := hm p.atoms y hy hp
  unfold scanRight expand
  split
  · exact Finset.union_subset h hr
  · exact h

theorem stabilized (rhs : Source) (p : Predicate) (x y cap : Cols)
    (hy : y ⊆ cap) (hr : rhs.columns ⊆ cap) (hp : ∀ e ∈ p.atoms, e.2.column ∈ cap)
    (n : Nat) (limit : cap.card < y.card + n) :
    let result := saturate rhs p x n y
    scanRight rhs p x result = result := by
  induction n generalizing y with
  | zero =>
    have := Finset.card_le_card hy
    omega
  | succ n ih =>
    simp only [saturate,beq_iff_eq]
    split
    · rename_i he
      exact (Finset.eq_of_subset_of_card_le (scanGrows rhs p x y) (le_of_eq he)).symm
    · rename_i hn
      apply ih _ (scanBound rhs p x y cap hy hr hp)
      have := Finset.card_le_card (scanGrows rhs p x y)
      omega

theorem pythonStopsAtFixedPoint (s : Query) :
    let f := pythonSaturated s
    scanRight s.rhs s.pred f.x f.y = f.y := by
  let init := expand true s.rhs (seeds s).y
  let cap := bound s.rhs s.pred init
  refine stabilized s.rhs s.pred _ init cap ?_ ?_ ?_ _ ?_
  · exact Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left
  · exact Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left
  · intro e he
    exact Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨e,he,rfl⟩))
  · unfold cap init
    omega

#guard corpus.all fun c => pythonSaturated c.query == localFacts true c.query
#guard (corpus.filter fun c => verdict true c.query == "known").length == 226

end EngineeringLeftJoin
