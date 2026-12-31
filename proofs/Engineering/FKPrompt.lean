import Std

/- Rendering a catalog for a MySQL FK draft. The parser, dialect-specific name
   normalization and tokenization are adapter obligations. A table carries its
   entire display block, including field order, types and primary key marks.
   This view is never the catalog used for analysis or authorization. -/
set_option autoImplicit false
namespace FKPrompt

abbrev Table := String × String
abbrev Endpoint := String × String
abbrev Edge := Endpoint × Endpoint

structure Catalog where
  tables : List Table
  keys : List Edge
  deriving DecidableEq, Repr

structure Request where
  enabled : Bool
  words : List String
  sources : List String
  deriving Repr

/-- Independent specifications use the original catalog and explicit mentions. -/
def named (c : Catalog) (q : Request) (n : String) : Prop :=
  n ∈ q.words ∧ ∃ row ∈ c.tables, row.1 = n

def endpoints (c : Catalog) (q : Request) (e : Edge) : Prop :=
  named c q e.1.1 ∧ named c q e.2.1

def appropriate (c : Catalog) (q : Request) : Prop :=
  q.enabled = true ∧ q.sources ≠ [] ∧
  (∀ n ∈ q.sources, named c q n) ∧
  (∃ t ∈ c.tables, t.1 ∉ q.words) ∧
  (∃ e ∈ c.keys, endpoints c q e)

def project (c : Catalog) (q : Request) : Catalog :=
  let rows := c.tables.filter fun t => q.words.contains t.1
  let ids := rows.map Prod.fst
  ⟨rows, c.keys.filter fun e => ids.contains e.1.1 && ids.contains e.2.1⟩

def useView (c : Catalog) (q : Request) : Bool :=
  q.enabled && !q.sources.isEmpty &&
  q.sources.all (fun n => ((project c q).tables.map Prod.fst).contains n) &&
  c.tables.any (fun t => !q.words.contains t.1) &&
  !(project c q).keys.isEmpty

def view (c : Catalog) (q : Request) : Catalog :=
  if useView c q then project c q else c

theorem rowExact (c : Catalog) (q : Request) (t : Table) :
    t ∈ (project c q).tables ↔ t ∈ c.tables ∧ t.1 ∈ q.words := by
  simp [project]

theorem nameExact (c : Catalog) (q : Request) (n : String) :
    n ∈ (project c q).tables.map Prod.fst ↔ named c q n := by
  rw [List.mem_map]
  constructor
  · rintro ⟨t,h,rfl⟩
    have m := (rowExact c q t).mp h
    exact ⟨m.2,t,m.1,rfl⟩
  · rintro ⟨used,t,h,rfl⟩
    exact ⟨t,(rowExact c q t).mpr ⟨h,used⟩,rfl⟩

theorem keyExact (c : Catalog) (q : Request) (e : Edge) :
    e ∈ (project c q).keys ↔ e ∈ c.keys ∧ endpoints c q e := by
  change e ∈ c.keys.filter (fun x =>
    ((project c q).tables.map Prod.fst).contains x.1.1 &&
    ((project c q).tables.map Prod.fst).contains x.2.1) ↔ _
  simp [nameExact,endpoints]

theorem useExact (c : Catalog) (q : Request) :
    useView c q = true ↔ appropriate c q := by
  have h : (project c q).keys ≠ [] ↔ ∃ e ∈ c.keys, endpoints c q e := by
    constructor
    · intro ne
      obtain ⟨e,h⟩ := List.exists_mem_of_ne_nil _ ne
      exact ⟨e,(keyExact c q e).mp h⟩
    · rintro ⟨e,mem,cover⟩ nil
      have m := (keyExact c q e).mpr ⟨mem,cover⟩
      simp [nil] at m
  simp [useView,appropriate,nameExact,h,and_assoc]

theorem fallback (c : Catalog) (q : Request) (h : ¬ appropriate c q) :
    view c q = c :=
  if_neg (mt (useExact c q).mp h)

theorem exactCatalog (c : Catalog) (q : Request) :
    (∀ t, t ∈ (view c q).tables ↔ t ∈ c.tables ∧
        (appropriate c q → t.1 ∈ q.words)) ∧
    (∀ e, e ∈ (view c q).keys ↔ e ∈ c.keys ∧
        (appropriate c q → endpoints c q e)) := by
  by_cases h : appropriate c q
  · simp [view,(useExact c q).mpr h,rowExact,keyExact,h]
  · simp [fallback c q h,h]

/-- Filtering retains the order of records. In particular it cannot invent
    columns, reverse an FK or add extra copies of any key. -/
theorem subsequences (c : Catalog) (q : Request) :
    (view c q).tables.Sublist c.tables ∧ (view c q).keys.Sublist c.keys := by
  unfold view
  split
  · exact ⟨List.filter_sublist, List.filter_sublist⟩
  · exact ⟨.refl _, .refl _⟩

theorem fullMetadata (c : Catalog) (q : Request) (n : String) (h : n ∈ q.words) :
    (view c q).tables.filter (fun t => t.1 == n) =
    c.tables.filter (fun t => t.1 == n) := by
  unfold view
  split
  · simp only [project,List.filter_filter]
    congr 1
    funext t
    by_cases ht : t.1 = n <;> simp [ht,h]
  · rfl

theorem sourcePreserved (c : Catalog) (q : Request) (n : String) (h : n ∈ q.sources) :
    (view c q).tables.filter (fun t => t.1 == n) =
    c.tables.filter (fun t => t.1 == n) := by
  by_cases hc : appropriate c q
  · exact fullMetadata c q n (hc.2.2.1 n h).1
  · rw [fallback c q hc]

def supports (c : Catalog) (path : List Edge) : Prop :=
  ∀ e ∈ path, e ∈ c.keys ∨ e.swap ∈ c.keys

/-- Any witness using explicitly named catalog vertices is retained in both
    traversal directions, even with repeated hops or parallel keys. -/
theorem routeExact (c : Catalog) (q : Request) (path : List Edge)
    (cover : ∀ e ∈ path, endpoints c q e) :
    supports (view c q) path ↔ supports c path := by
  constructor
  · intro hp e he
    rcases hp e he with m|m
    · exact Or.inl ((subsequences c q).2.subset m)
    · exact Or.inr ((subsequences c q).2.subset m)
  · intro hp e he
    have h := cover e he
    rcases hp e he with h1|h2
    · exact Or.inl (((exactCatalog c q).2 e).mpr ⟨h1,fun _ => h⟩)
    · exact Or.inr (((exactCatalog c q).2 e.swap).mpr ⟨h2,fun _ => ⟨h.2,h.1⟩⟩)

/-- The independent source inventory includes every displayed hop. If a name
    was lost in text extraction, keeping the original catalog is mandatory. -/
theorem requiredRoute (c : Catalog) (q : Request) (path : List Edge)
    (required : ∀ e ∈ path, e.1.1 ∈ q.sources ∧ e.2.1 ∈ q.sources) :
    supports (view c q) path ↔ supports c path := by
  by_cases h : appropriate c q
  · apply routeExact
    intro e he
    exact ⟨h.2.2.1 _ (required e he).1, h.2.2.1 _ (required e he).2⟩
  · rw [fallback c q h]

theorem missingSource (c : Catalog) (q : Request) (n : String)
    (needed : n ∈ q.sources) (missing : n ∉ q.words) :
    view c q = c := by
  apply fallback
  intro h
  exact missing (h.2.2.1 n needed).1

theorem strictlySmaller (c : Catalog) (q : Request) (h : appropriate c q) :
    (view c q).tables.length < c.tables.length := by
  obtain ⟨row,mem,absent⟩ := h.2.2.2.1
  have diff : (view c q).tables ≠ c.tables := by
    intro same
    have used := ((exactCatalog c q).1 row).mp (same.symm ▸ mem)
    exact absent (used.2 h)
  exact Nat.lt_of_not_ge (fun hle => diff ((subsequences c q).1.eq_of_length_le hle))

def sample (m : Nat) : List String :=
  (["a","b","c"].zipIdx.filter fun x => m.testBit x.2).map Prod.fst

def catalog (m : Nat) : Catalog :=
  ⟨[("a","A"),("b","B"),("c","C")],
   ([(("a","id"),("b","a_id")), (("b","id"),("c","b_id")),
     (("b","parent"),("b","id")), (("c","id"),("a","c_id"))].zipIdx.filter
       fun x => m.testBit x.2).map Prod.fst⟩

-- Keeping just the ends of a two-hop route does lose that witness.
#guard (view (catalog 11) ⟨true,["a","c"],["a"]⟩).keys == [(("c","id"),("a","c_id"))]
#guard view (catalog 3) ⟨true,["a","b"],["a","c"]⟩ == catalog 3
#guard view (catalog 3) ⟨false,["a","b"],["a"]⟩ == catalog 3
#guard view (catalog 3) ⟨true,["a","c"],["a"]⟩ == catalog 3
#guard view (catalog 3) ⟨true,["b","a","a"],["a"]⟩ ==
  ⟨[("a","A"),("b","B")],[(("a","id"),("b","a_id"))]⟩

#print axioms rowExact
#print axioms nameExact
#print axioms keyExact
#print axioms useExact
#print axioms fallback
#print axioms exactCatalog
#print axioms subsequences
#print axioms fullMetadata
#print axioms sourcePreserved
#print axioms routeExact
#print axioms requiredRoute
#print axioms missingSource
#print axioms strictlySmaller
end FKPrompt

open FKPrompt in
def main : IO Unit := do
  for enabled in [false,true] do
    for m in [:16] do
      for w in [:8] do
        for s in [:8] do
          let q : Request := ⟨enabled,sample w,sample s⟩
          let v := view (catalog m) q
          let names := String.join (v.tables.map Prod.fst)
          let links := String.join (v.keys.map fun e => e.1.1 ++ e.2.1)
          IO.println s!"fkview {enabled} {m} {w} {s} {names} {links}"
