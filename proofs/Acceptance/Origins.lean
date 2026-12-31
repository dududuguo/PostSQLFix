import Std
set_option autoImplicit false

/- Closed fragment of binding repair. Inputs are normalized syntax, never
   diagnostics, interned error numbers, locks or a supplied correspondence.
   The two namespaces below separate relational meaning from computation. -/
namespace P0
abbrev Name := String
abbrev Catalog := Name → Option (List Name)

inductive Layer where
  | cte | derived
  deriving Repr, DecidableEq
structure Source where
  table : Name
  binder : Name
  deriving Repr, DecidableEq
structure Ref where
  qualifier : Name
  field : Name
  deriving Repr, DecidableEq

/-- One chain of SELECT blocks, outside first. A block can read its predecessor
    iff correlated and free of non-lateral wrappers. Each wrapper is a transparent
    single-consumer projection around the block. Ref positions are fixed holes
    in the immutable clause skeleton, after all local declarations are visible. -/
structure Block where
  correlated : Bool
  layers : List Layer
  sources : List Source
  refs : List Ref
  skeleton : List String
  deriving Repr, DecidableEq
abbrev Query := List Block
abbrev Frame := Block × Nat
structure Site where
  reader : Nat
  ref : Ref
  deriving Repr, DecidableEq

def sites (q : Query) : List Site :=
  q.zipIdx.flatMap fun (b,i) => b.refs.map fun x => ⟨i,x⟩
def chain (q : Query) (r : Nat) : List Frame :=
  if r < q.length then (q.zipIdx.take (r+1)).reverse else []
def openOuter (b : Block) := b.correlated && b.layers.isEmpty
def mentions (x : Ref) (s : Source) := x.qualifier = "" ∨ s.binder = x.qualifier
instance (x : Ref) (s : Source) : Decidable (mentions x s) := by
  unfold mentions
  infer_instance

/-- Declaration rank counts only earlier occurrences of THIS physical table.
    Repeated reads in one block share an obligation. Readers and owners of
    correlated references are separate. No alias, AST path or absolute ordinal. -/
structure Role where
  reader : Nat
  owner : Nat
  table : Name
  occurrence : Nat
  deriving Repr, DecidableEq
structure Fault where
  role : Role
  field : Name
  deriving Repr, DecidableEq

namespace Spec
def Occurs (q : Query) (x : Site) :=
  ∃ b, q[x.reader]? = some b ∧ x.ref ∈ b.refs
/-- Lexical interval in syntax. This specification uses no traversal,
    zipIdx, chain, openOuter, physical key or runtime extraction machinery. -/
def Accessible (q : Query) (x : Site) (i : Nat) :=
  x.reader < q.length ∧ i ≤ x.reader ∧
  ∀ j b, i < j → j ≤ x.reader → q[j]? = some b →
    b.correlated = true ∧ b.layers = [] ∧ ∀ d ∈ b.sources, ¬mentions x.ref d
/-- A nearest declaration witness in lexical syntax. An ambiguous inner frame
    shadows the outer frame. A failed column lookup never resumes outer search. -/
def Reads (q : Query) (x : Site) (r : Role) : Prop :=
  ∃ b i left s right,
    q[i]? = some b ∧ Accessible q x i ∧
    b.sources = left ++ s :: right ∧ mentions x.ref s ∧
    (∀ d ∈ left ++ right, ¬mentions x.ref d) ∧
    r = ⟨x.reader,i,s.table,(left.map Source.table).count s.table⟩
def Missing (db : Catalog) (r : Role) (field : Name) :=
  ∃ cols, db r.table = some cols ∧ field ∉ cols
def At (db : Catalog) (q : Query) (x : Site) (f : Fault) :=
  Occurs q x ∧ Reads q x f.role ∧ x.ref.field = f.field ∧ Missing db f.role f.field
def Present (db : Catalog) (q : Query) (f : Fault) := ∃ x, At db q x f
def SameFault (db : Catalog) (q : Query) (x : Site) (t : Query) (y : Site) :=
  ∃ f, At db q x f ∧ At db t y f
def Clean (db : Catalog) (q : Query) :=
  ∀ x, Occurs q x → ∃ r cols, Reads q x r ∧ db r.table = some cols ∧ x.ref.field ∈ cols
def Represents (db : Catalog) (q : Query) (xs : List Fault) :=
  xs.Nodup ∧ ∀ f, f ∈ xs ↔ Present db q f
end Spec

namespace Eval
structure Hit where
  owner : Nat
  offset : Nat
  source : Source
  ordinal : Nat
  deriving Repr, DecidableEq
def eligible (x : Ref) (s : Source) := x.qualifier.isEmpty || s.binder == x.qualifier
def seek (x : Ref) : List Frame → Option Hit
  | [] => none
  | (b,i)::fs =>
    match b.sources.zipIdx.filter (fun p => eligible x p.1) with
    | [] => if openOuter b then seek x fs else none
    | [(s,j)] =>
      let n := ((b.sources.take j).filter fun d => d.table == s.table).length
      some ⟨i,j,s,n⟩
    | _ => none
def find (q : Query) (x : Site) := seek x.ref (chain q x.reader)
def role (x : Site) (h : Hit) : Role := ⟨x.reader,h.owner,h.source.table,h.ordinal⟩
def referent (q : Query) (x : Site) := (find q x).map (role x)
def broken (db : Catalog) (q : Query) (x : Site) : Option Fault := do
  let r ← referent q x
  let cols ← db r.table
  if cols.contains x.ref.field then none else some ⟨r,x.ref.field⟩
def active (db : Catalog) (q : Query) :=
  ((sites q).filterMap (broken db q)).eraseDups
def declared (db : Catalog) (b : Block) :=
  (b.sources.map Source.binder).eraseDups.length == b.sources.length &&
  b.sources.all fun s => !s.binder.isEmpty && (db s.table).isSome
/-- Unsupported or ambiguous resolution blocks the whole state. An unknown
    table must never be treated as a known table with no missing columns. -/
def supported (db : Catalog) (q : Query) :=
  !q.isEmpty && q.all (declared db) &&
  (sites q).all fun x => !x.ref.field.isEmpty && (referent q x).isSome
end Eval

open Spec Eval
structure OriginTargets : Prop where
  sitesExact : ∀ q x, x ∈ sites q ↔ Occurs q x
  separation : ∀ q x r, Reads q x r → r.owner ≤ r.reader ∧ r.reader < q.length
  isolation : ∀ q x r j b, Reads q x r → q[j]? = some b →
    r.owner < j → j ≤ x.reader → b.layers = [] ∧ b.correlated = true
  resolution : ∀ q x r, referent q x = some r ↔ Reads q x r
  unique : ∀ q x a b, Reads q x a → Reads q x b → a = b
  unknown : ∀ db q x r, Reads q x r → db r.table = none → x ∈ sites q →
    supported db q = false
  ambiguous : ∀ db q x, x ∈ sites q → (∀ r, ¬ Reads q x r) → supported db q = false
  hit : ∀ db q x f, x ∈ sites q → (broken db q x = some f ↔ At db q x f)
  exact : ∀ db q, Represents db q (active db q)
  complete : ∀ db q, supported db q = true → (active db q = [] ↔ Clean db q)
  same : ∀ db q x t y, x ∈ sites q → y ∈ sites t →
    (SameFault db q x t y ↔ ∃ f, broken db q x = some f ∧ broken db t y = some f)
  transitive : ∀ db q x t y u z, SameFault db q x t y → SameFault db t y u z →
    SameFault db q x u z
  selfJoin : ∀ db q x t y h k, find q x = some h → find t y = some k →
    h.source.table = k.source.table → h.ordinal ≠ k.ordinal → ¬SameFault db q x t y
  reader : ∀ db q x t y, SameFault db q x t y → x.reader = y.reader
  owner : ∀ db q x t y h k, find q x = some h → find t y = some k →
    SameFault db q x t y → h.owner = k.owner
  shadow : ∀ q x b i fs, chain q x.reader = (b,i)::fs →
    (∃ d ∈ b.sources, mentions x.ref d) → ∀ r, Reads q x r → r.owner = i
  barrier : ∀ q (x : Site) front b i tail, chain q x.reader = front ++ (b,i)::tail →
    openOuter b = false → seek x.ref (chain q x.reader) = seek x.ref (front ++ [(b,i)])
  insertion : ∀ x b i fs h (extra : List Source), seek x ((b,i)::fs) = some h →
    (∀ s ∈ extra, ¬mentions x s ∧ s.table ≠ h.source.table) →
    ∃ k, seek x (({b with sources := extra ++ b.sources},i)::fs) = some k ∧
      k.owner = h.owner ∧ k.source = h.source ∧ k.ordinal = h.ordinal
  noHiding : ∀ db q x f, At db q x f → ¬Clean db q
end P0
