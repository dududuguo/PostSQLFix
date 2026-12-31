import MissingTableMenu

/- The catalog is a list of table occurrences. Names are normalized by the
   dialect before comparison. A request may mention an identifier more than
   once or in several blocks. Unknown, implicit reads require the full list.
   The proof is about explicit column membership, not query results or intent. -/
set_option autoImplicit false
namespace TablePrompt
open MissingTableMenu

abbrev Catalog := List (String × List String)

structure Demand where
  names : List String
  implicitReads : Bool

def project (d : Demand) (cols : List String) :=
  if d.implicitReads then cols else cols.filter d.names.contains

def view (d : Demand) (db : Catalog) : Catalog :=
  db.map fun (t, cs) => (t, project d cs)

/-- Independent lookup over the supplied schema, including tables with no matches. -/
def supplies (db : Catalog) (t c : String) : Prop :=
  ∃ cs, (t,cs) ∈ db ∧ c ∈ cs

theorem tables (d : Demand) (db : Catalog) :
    (view d db).map Prod.fst = db.map Prod.fst := by
  simp [view, Function.comp_def]

theorem keepAll (d : Demand) (db : Catalog) (h : d.implicitReads = true) :
    view d db = db := by
  simp [view, project, h]

theorem field (d : Demand) (xs : List String) (c : String) :
    c ∈ project d xs ↔ c ∈ xs ∧ (d.implicitReads = true ∨ c ∈ d.names) := by
  unfold project
  split <;> simp_all

theorem lookup (d : Demand) (db : Catalog) (t c : String) :
    supplies (view d db) t c ↔ supplies db t c ∧ (d.implicitReads = true ∨ c ∈ d.names) := by
  constructor
  · rintro ⟨cols,h,hc⟩
    obtain ⟨⟨name,cs⟩,mem,eq⟩ := List.mem_map.mp h
    change (name, project d cs) = (t,cols) at eq
    cases eq
    obtain ⟨col,rel⟩ := (field d cs c).mp hc
    exact ⟨⟨cs,mem,col⟩,rel⟩
  · rintro ⟨⟨cs,mem,col⟩,rel⟩
    exact ⟨project d cs, List.mem_map.mpr ⟨(t,cs),mem,rfl⟩, (field d cs c).mpr ⟨col,rel⟩⟩

/-- A role can occur under a different alias at every use. Any superset
    of its physical reads suffices, including names from other query blocks. -/
def covers (d : Demand) (ss : List Site) :=
  ∀ s ∈ ss, ∀ c ∈ s.reads, d.implicitReads = true ∨ c ∈ d.names

theorem menu (d : Demand) (ss : List Site) (cs : List String)
    (related frame fresh : Bool) (h : covers d ss) :
    offers ss (project d cs) related frame fresh = offers ss cs related frame fresh := by
  apply Bool.eq_iff_iff.mpr
  rw [MissingTableMenu.exact, MissingTableMenu.exact]
  have same (s : Site) (hs : s ∈ ss) :
      (∀ c ∈ s.reads, c ∈ project d cs) ↔ (∀ c ∈ s.reads, c ∈ cs) := by
    exact ⟨fun a c hc => ((field d cs c).mp (a c hc)).1,
           fun a c hc => (field d cs c).mpr ⟨a c hc,h s hs c hc⟩⟩
  constructor
  · rintro ⟨r,f,n,pos,e⟩
    refine ⟨r,f,n,pos,fun s hs => ?_⟩
    obtain ⟨a,b,ok⟩ := e s hs
    exact ⟨a,b,(same s hs).mp ok⟩
  · rintro ⟨r,f,n,pos,e⟩
    refine ⟨r,f,n,pos,fun s hs => ?_⟩
    obtain ⟨a,b,ok⟩ := e s hs
    exact ⟨a,b,(same s hs).mpr ok⟩

/-- An absent reference stays absent even when it occurs in a different table. -/
theorem noFabrication (d : Demand) (db : Catalog) (t c : String) (h : ¬ supplies db t c) :
    ¬ supplies (view d db) t c := fun hx => h ((lookup d db t c).mp hx).1

def owners (db : Catalog) (c : String) :=
  (db.filter fun t => t.2.contains c).map Prod.fst

theorem sameOwners (d : Demand) (db : Catalog) (c : String)
    (h : d.implicitReads = true ∨ c ∈ d.names) :
    owners (view d db) c = owners db c := by
  induction db with
  | nil => rfl
  | cons x xs ih =>
    have test : (project d x.2).contains c = x.2.contains c := by
      apply Bool.eq_iff_iff.mpr
      simp [field,h]
    simp only [view, owners] at ih ⊢
    simp only [List.map_cons, List.filter_cons, test]
    split <;> simp only [List.map_cons,ih]

-- Dropping an outer read can incorrectly turn an ambiguous name into a
-- unique match. Column relevance must span the whole statement.
#guard owners [("a",["id"]),("b",["id"])] "id" == ["a","b"]
#guard owners [("a",["id"]),("b",[])] "id" == ["a"]
#guard view ⟨["id"],false⟩ [("x",["v"]),("y",["id","v"])] == [("x",[]),("y",["id"])]
#guard view ⟨[],true⟩ [("t",["extra"])] == [("t",["extra"])]

#print axioms tables
#print axioms keepAll
#print axioms field
#print axioms lookup
#print axioms menu
#print axioms noFabrication
#print axioms sameOwners

def sample (i : Nat) :=
  (["a","b","c"].zipIdx.filter fun p => i.testBit p.2).map Prod.fst
end TablePrompt

def main : IO Unit := do
  for a in [:8] do
    for b in [:8] do
      for used in [:8] do
        for wide in [false,true] do
          let db := [("s",TablePrompt.sample a),("t",TablePrompt.sample b)]
          let ans := TablePrompt.view ⟨TablePrompt.sample used,wide⟩ db
          let fields := ans.map fun p => p.1 ++ "=" ++ String.intercalate "," p.2
          IO.println s!"catalog {a} {b} {used} {wide} {String.intercalate "|" fields}"
