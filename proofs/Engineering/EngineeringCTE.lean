import Std

/-!
Executable checks for the MySQL 8.0.14+ CTE adapter.

This model starts with ordered, normalized column names. A source has a
nonempty, duplicate-free interface. Only direct *, a.*, b.* and explicit
CTE column lists are modeled. The lexical tests concern nonrecursive WITH.
The relation directory and row aliases are separate namespaces.

The model follows the MySQL 8.0 manual, sections 15.2.13.2 and 15.2.20.
No SQL parser or production diagnostics are used here.
-/
set_option autoImplicit false
namespace EngineeringCTE

abbrev Names := List String
abbrev Directory := List (String × Names)

/-! ## Ordered JOIN output and explicit CTE column names -/

/-- ON and a pair of qualified stars keep both occurrences. USING and
NATURAL put the common keys first in *left input* order, then nonkeys
from the left and right. The order of the USING list is immaterial. -/
def merge (left right keys : Names) : Names :=
  left.filter (keys.contains ·) ++ left.filter (!keys.contains ·) ++
    right.filter (!keys.contains ·)

/-- Mode 0 uses ON, 1 uses INNER or LEFT JOIN USING, 2 uses JOIN USING
with a.* and b.* instead of *, 3 uses NATURAL INNER JOIN, 4 uses RIGHT
JOIN USING. The latter has the right input as its leading relation. -/
def raw (left right usingKeys : Names) : Nat → Names
  | 1 => merge left right usingKeys
  | 3 => merge left right (left.filter (right.contains ·))
  | 4 => merge right left usingKeys
  | _ => left ++ right

-- Repeated USING entries are legal on the tested MySQL 8.0.28 server.
-- Occurrences in each operand, not in the USING list, must be unique.
def usingOK (left right keys : Names) : Bool :=
  !keys.isEmpty &&
    keys.all (fun k => left.count k == 1 && right.count k == 1)

/-- A declaration renames every output position or none of them. Apply
the uniqueness test to the final column names, even across wildcards. -/
def expose (projected explicit : Names) : Except String Names :=
  if explicit ≠ [] ∧ explicit.length ≠ projected.length then .error "arity"
  else
    let names := if explicit = [] then projected else explicit
    if names.Nodup then .ok names else .error "duplicate"

theorem exposeExact (projected explicit names : Names) :
    expose projected explicit = .ok names ↔
    names = (if explicit = [] then projected else explicit) ∧
      names.length = projected.length ∧ names.Nodup := by
  by_cases h : explicit = []
  · subst explicit
    simp [expose]
    split <;> simp_all
    exact ⟨fun eq => by subst names; simp_all, fun h => h.1.symm⟩
  · by_cases len : explicit.length = projected.length
    · simp [expose, h, len]
      split <;> simp_all
      exact ⟨fun eq => by subst names; simp_all, fun h => h.1.symm⟩
    · simp [expose,h,len]
      intro he
      simp_all

def result (left right usingKeys : Names) (mode : Nat) (explicit : Names) :
    Except String Names :=
  if mode > 4 then .error "mode"
  else if (mode == 1 || mode == 2 || mode == 4) && !usingOK left right usingKeys then .error "using"
  else expose (raw left right usingKeys mode) explicit

theorem outputInterface (left right keys : Names) (mode : Nat) (explicit names : Names)
    (h : result left right keys mode explicit = .ok names) :
    names.length = (raw left right keys mode).length ∧ names.Nodup := by
  unfold result at h
  split at h
  · contradiction
  · split at h
    · contradiction
    · exact ((exposeExact _ _ _).mp h).2

def exportCheck (left right usingKeys : Names) (mode : Nat) (explicit : Names) : String :=
  match result left right usingKeys mode explicit with
  | .ok _ => "ok"
  | .error e => e

def exportNames (left right usingKeys : Names) (mode : Nat) (explicit : Names) : Option Names :=
  (result left right usingKeys mode explicit).toOption

/-- A sequence of CTE definitions. Each definition reads its predecessor's
actual exposed interface, never that predecessor's hidden input columns. -/
structure Layer where
  right : Names
  keys : Names
  mode : Nat
  explicit : Names := []

def chain : Names → List Layer → Except String Names
  | left, [] => .ok left
  | left, l :: ls => do
    let names ← result left l.right l.keys l.mode l.explicit
    chain names ls

/-- A step failing at any depth is sticky, including across a later
explicit column list that would mask duplicate output names. -/
theorem chainAppend (input : Names) (xs ys : List Layer) :
    chain input (xs ++ ys) = ((chain input xs) >>= fun mid => chain mid ys) := by
  induction xs generalizing input with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, chain]
    cases result input x.right x.keys x.mode x.explicit with
    | error _ => rfl
    | ok t => exact ih t

theorem chainFailure (input : Names) (xs ys : List Layer) (e : String)
    (h : chain input xs = .error e) : chain input (xs ++ ys) = .error e := by
  rw [chainAppend, h]
  rfl

theorem chainUnique (input output : Names) (layers : List Layer)
    (h : input.Nodup) (ok : chain input layers = .ok output) : output.Nodup := by
  induction layers generalizing input with
  | nil => cases ok; exact h
  | cons x xs ih =>
    simp only [chain] at ok
    cases step : result input x.right x.keys x.mode x.explicit with
    | error msg => rw [step] at ok; contradiction
    | ok mid =>
      rw [step] at ok
      exact ih mid (outputInterface _ _ _ _ _ _ step).2 ok

/-- Swapping the order of supplied keys preserves output order. -/
theorem mergePerm (left right keys keys' : Names) (h : keys.Perm keys') :
    merge left right keys = merge left right keys' := by
  have same : (fun a => keys.contains a) = (fun a => keys'.contains a) := by
    funext a
    exact Bool.eq_iff_iff.mpr (by simp only [List.contains_iff_mem, h.mem_iff])
  have rest : (fun a => !keys.contains a) = (fun a => !keys'.contains a) := by
    funext a
    exact congrArg Bool.not (congrFun same a)
  unfold merge
  rw [same, rest]

/-- Every old left name survives, and only shared names explicitly listed
for coalescing can lose the right occurrence. -/
theorem mergeCount (left right keys : Names) (x : String) :
    (merge left right keys).count x =
      left.count x + (if x ∈ keys then 0 else right.count x) := by
  have hit (xs : Names) (f : String → Bool) :
      (xs.filter f).count x = if f x then xs.count x else 0 := by
    split
    · exact List.count_filter ‹_›
    · apply List.count_eq_zero_of_not_mem
      simp [List.mem_filter, *]
  simp only [merge, List.count_append, hit]
  by_cases hx : x ∈ keys <;> simp [hx]

/-- For unique input interfaces, a plain star has a valid name interface
exactly when all shared names are coalesced. -/
theorem mergeUnique (left right keys : Names) (l : left.Nodup) (r : right.Nodup) :
    (merge left right keys).Nodup ↔ ∀ x ∈ left, x ∈ right → x ∈ keys := by
  let common := left.filter (keys.contains ·)
  let lhs := left.filter (!keys.contains ·)
  let rhs := right.filter (!keys.contains ·)
  have partitioned : (common ++ lhs).Nodup := by
    refine List.nodup_append.mpr ⟨List.Pairwise.filter _ l, List.Pairwise.filter _ l, ?_⟩
    intro a ha b hb eq
    subst b
    simp [common,lhs] at ha hb
    exact hb.2 ha.2
  have leftMem (x : String) : x ∈ common ++ lhs ↔ x ∈ left := by
    by_cases hx : x ∈ keys <;> simp [common, lhs, hx]
  change (common ++ lhs ++ rhs).Nodup ↔ _
  constructor
  · intro h x hx hy
    apply Decidable.byContradiction
    intro hn
    have hright : x ∈ rhs := by simp [rhs, hy, hn]
    exact (List.nodup_append.mp h).2.2 x ((leftMem x).mpr hx) x hright rfl
  · intro h
    refine List.nodup_append.mpr ⟨partitioned, List.Pairwise.filter _ r, ?_⟩
    intro x hx y hy eq
    subst y
    simp [rhs] at hy
    exact hy.2 (h x ((leftMem x).mp hx) hy.1)

/-! ## CTE declaration visibility versus row correlation -/

/-- Once a relation is found, a missing column cannot fall through to a
more distant declaration of the same name. Directories are innermost first. -/
def nearest (name column : String) : List (String × Directory) → String
  | [] => "absent"
  | (label, entries) :: rest =>
    match entries.lookup name with
    | none => nearest name column rest
    | some cols => if cols.contains column then label else "missing"

/-- Later siblings do not participate in nonrecursive WITH resolution. -/
def lookupCTE (outer prior _later : Directory) (relName column : String) : String :=
  nearest relName column [("prior",prior), ("outer",outer)]

/-- An edge from the body at ordinal i to an earlier sibling is possible
only for a declaration already visible at that point. Ordinals are zero-based. -/
def sibling (defs : Directory) (i : Nat) (name : String) : Option Nat :=
  (defs.take i).findIdx? (fun d => name == d.1)

def Depends (defs : Directory) (j i : Nat) : Prop :=
  ∃ name, sibling defs i name = some j

theorem dependsEarlier (defs : Directory) (i j : Nat) (h : Depends defs j i) :
    j < i := by
  obtain ⟨name, found⟩ := h
  exact Nat.lt_of_lt_of_le (List.findIdx?_eq_some_iff_findIdx_eq.mp found).1
    (List.length_take_le i defs)

theorem siblingAcyclic (defs : Directory) : WellFounded (Depends defs) := by
  exact Subrelation.wf (fun h => dependsEarlier defs _ _ h) Nat.lt_wfRel.wf

theorem fallbackToOuter (defs outer : Directory) (i : Nat) (name col : String)
    (absent : sibling defs i name = none) :
    lookupCTE outer (defs.take i) (defs.drop i) name col =
      nearest name col [("outer",outer)] := by
  have h : (defs.take i).lookup name = none := by
    rw [List.lookup_eq_none_iff]
    intro p hp
    exact bne_iff_ne.mpr (by simpa using List.findIdx?_eq_none_iff.mp absent p hp)
  simp [lookupCTE, nearest, h]

theorem sourceShadows (name col label : String) (entries : Directory) (cols : Names)
    (a b : List (String × Directory)) (found : entries.lookup name = some cols) :
    nearest name col ((label,entries)::a) = nearest name col ((label,entries)::b) := by
  simp [nearest, found]

theorem missingDoesNotFallThrough (name col : String) (outer prior later : Directory)
    (cols : Names) (found : prior.lookup name = some cols) (missing : col ∉ cols) :
    lookupCTE outer prior later name col = "missing" := by
  simp [lookupCTE, nearest, found, missing]

/-- In a CTE inside a correlated subquery, the consuming SELECT's row
sources are not enclosing row sources of its own WITH definitions.
Each nonempty list is the export list of alias x in that block. -/
def aliasX (cols : Names) : Directory :=
  if cols.isEmpty then [] else [("x",cols)]

def correlated (outerCols _consumerCols localCols : Names) (column : String) : String :=
  nearest "x" column [("local",aliasX localCols), ("outer",aliasX outerCols)]

/-- Regression model for traversing the SQLGlot parent chain without
distinguishing the SELECT that owns the WITH declarations. -/
def legacyCorrelated (outerCols consumerCols localCols : Names) (column : String) : String :=
  nearest "x" column [("local",aliasX localCols), ("consumer",aliasX consumerCols),
                      ("outer",aliasX outerCols)]

theorem localShadow (outer consumer : Names) (name c : String) (cs : Names) :
    correlated outer consumer (name::cs) c =
      (if c ∈ name::cs then "local" else "missing") := by
  simp [correlated, aliasX, nearest]

theorem noProducerLeak (outer consumer : Names) (column : String) :
    correlated outer consumer [] column =
      (if outer.isEmpty then "absent" else if column ∈ outer then "outer" else "missing") := by
  cases outer <;> simp [correlated, aliasX, nearest]

/-! ## Concrete regressions -/

theorem flatDedupInsufficient :
    ¬ ∃ f : Names → String, ∀ l r,
      f (l ++ r).eraseDups = exportCheck l r [] 0 [] := by
  rintro ⟨f,h⟩
  have a := h ["id"] ["x"]
  have b := h ["id"] ["id","x"]
  change f ["id","x"] = "ok" at a
  change f ["id","x"] = "duplicate" at b
  rw [a] at b
  contradiction

#guard exportCheck ["id","x"] ["id","x"] ["id"] 1 [] == "duplicate"
#guard exportCheck ["id","x"] ["id","x"] ["id"] 2 [] == "duplicate"
#guard exportCheck ["id","x"] ["id","x"] ["id"] 3 [] == "ok"
#guard exportCheck ["id","x"] ["id","x"] ["id"] 2 ["i","x","j","y"] == "ok"
#guard exportCheck ["id","x"] ["id","x"] ["id"] 1 ["i","x","j","y"] == "arity"
#guard exportCheck ["id","x"] ["id","x"] ["id"] 1 ["i","x","y"] == "ok"
#guard exportCheck ["id","x"] ["id","y"] ["bad"] 1 ["x","y"] == "using"
#guard exportNames ["a","x","b"] ["b","a","y"] ["b","a"] 1 [] == some ["a","b","x","y"]
#guard exportNames ["a","x","b"] ["b","a","y"] [] 3 [] == some ["a","b","x","y"]
#guard exportNames ["a","x","b"] ["b","a","y"] ["a","b"] 4 [] == some ["b","a","y","x"]
#guard exportNames ["id","x"] ["id","y"] ["id","id"] 1 [] == some ["id","x","y"]
#guard lookupCTE [("q",["id"])] [("q",["cost"])] [] "q" "id" == "missing"
#guard lookupCTE [("q",["id"])] [] [("q",["cost"])] "q" "id" == "outer"
#guard lookupCTE [] [] [("q",["cost"])] "q" "cost" == "absent"
#guard sibling [("a",["id"]),("q",["id"])] 0 "q" == none
#guard sibling [("a",["id"]),("q",["id"])] 1 "a" == some 0
#guard sibling [("a",["id"]),("q",["id"])] 1 "q" == none
#guard (chain ["id","x"]
  [⟨["id","x"], ["id"], 1, ["id","l","r"]⟩,
   ⟨["id","z"], ["id"], 1, []⟩,
   ⟨["z","other"], ["z"], 1, []⟩]).toOption == some ["z","id","l","r","other"]
#guard (chain ["id","x"]
  [⟨["id","x"], ["id"], 1, ["id","l","r"]⟩,
   ⟨["x","z"], ["x"], 1, []⟩]).toOption == none
#guard legacyCorrelated ["a"] ["b"] [] "a" == "missing"
#guard legacyCorrelated ["a"] ["b"] [] "b" == "consumer"
#guard correlated ["a"] ["b"] [] "a" == "outer"
#guard correlated ["a"] ["b"] [] "b" == "missing"
#guard correlated ["a"] ["b"] ["c"] "a" == "missing"
#guard correlated ["a"] ["b"] ["c"] "c" == "local"
#guard correlated [] ["a"] [] "a" == "absent"

end EngineeringCTE
