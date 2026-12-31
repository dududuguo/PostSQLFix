import Lean
set_option autoImplicit false
namespace Bridge
open Lean

/- One SELECT, lower-case ASCII identifiers, explicit source aliases. The
   Python encoder checks the grammar including every SQLGlot argument.
   Each JOIN is introduced in order. Its condition is a nonempty left
   associated AND of equalities between qualified column references. -/
structure Ref where
  role : String
  col : String
  deriving DecidableEq, Repr, FromJson, ToJson
structure Source where
  table : String
  role : String
  deriving DecidableEq, Repr, FromJson, ToJson
structure Edge where
  lhs : Ref
  rhs : Ref
  deriving DecidableEq, Repr, FromJson, ToJson
structure Join where
  src : Source
  kind : String
  terms : List Edge
  deriving DecidableEq, Repr, FromJson, ToJson
structure Item where
  arg : Ref
  op : String
  label : String
  deriving DecidableEq, Repr, FromJson, ToJson
structure Filter where
  arg : Ref
  op : String
  literal : String
  quoted : Bool
  deriving DecidableEq, Repr, FromJson, ToJson
structure Query where
  root : Source
  joins : List Join
  items : List Item
  distinct : Bool
  filters : List Filter
  groups : List Ref
  deriving DecidableEq, Repr, FromJson, ToJson
structure Relation where
  table : String
  columns : List String
  deriving DecidableEq, Repr, FromJson, ToJson
abbrev Catalog := List Relation

/-- In this fragment roles are local aliases, not physical table names. -/
def sources (q : Query) := q.root :: q.joins.map Join.src
def scopeAt (q : Query) (i : Nat) := (sources q).take (i+2)
def edges (q : Query) := q.joins.flatMap Join.terms
def refs (q : Query) : List Ref :=
  q.items.map Item.arg ++ (edges q).flatMap (fun e => [e.lhs,e.rhs]) ++
  q.filters.map Filter.arg ++ q.groups

/-- The fixed-shape fragment explicitly protects JOIN grouping and orientation,
    comparison operators, numeric vs string literals, DISTINCT and aliases. -/
def skeleton (q : Query) :=
  (q.root, q.joins.map (fun j => (j.src,j.kind,j.terms.length)),
   q.items.map (fun x => (x.op,x.label)), q.distinct,
   q.filters.map (fun f => (f.op,f.literal,f.quoted)), q.groups.length)

def resolves (s : List Source) (a : String) : Bool := s.any (·.role == a)
def binds (db : Catalog) (ss : List Source) (r : Ref) : Bool :=
  ss.any fun s => s.role == r.role &&
    db.any fun t => t.table == s.table && t.columns.contains r.col

def wellFormed (db : Catalog) (q : Query) : Bool :=
  !(q.items.isEmpty) && (q.joins.all fun j => !j.terms.isEmpty) &&
  decide (((sources q).map Source.role).Nodup) &&
  (sources q).all fun s => db.any (·.table == s.table)

/-- A previously declared but not yet visible ON role is a separate
    JOIN_SOURCE_NOT_VISIBLE diagnostic. This fragment excludes it. -/
def inScope (q : Query) : Bool :=
  q.joins.zipIdx.all fun (j,i) => j.terms.all fun e =>
    [e.lhs,e.rhs].all fun r =>
      !resolves (sources q) r.role || resolves (scopeAt q i) r.role

/-- Fixed single-block physical-role keys mirror binding_key: an unresolved
    qualifier is distinct from a bound source at a particular ordinal. -/
abbrev Key := Option (String × Nat) × String × String
def key (q : Query) (r : Ref) : Key :=
  match (sources q).zipIdx.find? (fun p => p.1.role == r.role) with
  | none => (none,r.role,r.col)
  | some (s,i) => (some (s.table,i),"",r.col)
def faults (db : Catalog) (q : Query) : List Key :=
  ((refs q).filter (fun r => !(binds db (sources q) r))).map (key q) |>.eraseDups

/- Grant is an input from the diagnostic adapter, not a certificate.
   keep = keep_role, qualify = TABLE_NOT_IN_FROM. No outer scope here.
   Raw references use structural pairs rather than dot splitting. -/
structure Grant where
  site : Ref
  owners : List String
  keep : Bool
  qualify : Bool
  deriving DecidableEq, Repr, FromJson, ToJson
abbrev Grants := List Grant
def grant (gs : Grants) (r : Ref) := gs.reverse.find? (·.site == r)

end Bridge
