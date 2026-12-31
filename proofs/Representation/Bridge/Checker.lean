import Bridge.IR
set_option autoImplicit false
namespace Bridge

/-- Executable model of _binding_match for qualified non-star references. -/
def allowed (gs : Grants) (r t : Ref) : Bool :=
  match grant gs r with
  | none => r == t
  | some g =>
    if g.keep then r.role == t.role || (g.owners.contains t.role && r.col == t.col)
    else (g.owners.isEmpty || r == t || (g.owners.contains t.role && r.col == t.col)) &&
      (!g.qualify || r.col == t.col)

def pairs (q t : Query) := (refs q).zip (refs t)
def uniform (ps : List (Ref × Ref)) : Bool :=
  ps.all fun a => ps.all fun b => a.1 != b.1 || a.2 == b.2

def loops (q : Query) : List Ref :=
  ((edges q).filter fun e => e.lhs == e.rhs).map Edge.lhs

/-- The existing check is per-column multiset inclusion, not mere presence. -/
def noExtraLoops (q t : Query) : Bool :=
  (loops t).all fun r => decide ((loops t).count r ≤ (loops q).count r)

def current (gs : Grants) (q t : Query) : Bool :=
  skeleton q == skeleton t && noExtraLoops q t &&
  ((pairs q t).all fun p => allowed gs p.1 p.2) && uniform (pairs q t)

/-- Hold a visible role fixed in a cross-role ON equality. A genuinely absent
    role may be filled, but never with the opposite operand's role. -/
def pin (ss : List Source) (old new : Ref) : Bool :=
  resolves ss new.role && (!resolves ss old.role || old.role == new.role)

def link (ss : List Source) (introduced : String) (a b : Edge) : Bool :=
  if a == b then true
  else pin ss a.lhs b.lhs && pin ss a.rhs b.rhs &&
       b.lhs.role != b.rhs.role &&
       (b.lhs.role == introduced || b.rhs.role == introduced)

def joinsOK (q t : Query) : Bool :=
  (q.joins.zip t.joins).zipIdx.all fun ((a,b),i) =>
    (a.terms.zip b.terms).all fun (u,v) => link (scopeAt q i) a.src.role u v

/-- Stronger, proposed specification. It is not installed in production. -/
def strict (db : Catalog) (gs : Grants) (q t : Query) : Bool :=
  current gs q t && wellFormed db q && inScope q && inScope t &&
  ((pairs q t).all fun (r,s) => r == s ||
    (!binds db (sources q) r && binds db (sources q) s)) && joinsOK q t

/-- Fixed-shape MySQL without lifted identities. Input lists denote sets. -/
def progress (old history proposed : List Key) : Bool :=
  proposed.all (fun k => !history.contains k) &&
  decide (proposed.eraseDups.length < old.eraseDups.length)

def remember (h old proposed : List Key) : List Key :=
  (h ++ old.filter (fun k => !proposed.contains k)).eraseDups

inductive Status where
  | untested | error | empty | rows
  deriving DecidableEq, Repr
def executed : Status → Bool
  | .rows | .empty => true
  | _ => false

structure Run where
  sql : Query
  history : List Key
  deriving DecidableEq, Repr

/-- Stage after diagnostics. No draft metadata may choose a weaker contract. -/
inductive Origin where
  | model | menu | automatic | cached
  deriving DecidableEq, Repr
def step (db : Catalog) (gs : Grants) (s : Run) (t : Query)
    (_origin : Origin) (result : Status) : Option Run :=
  let old := faults db s.sql
  let w := faults db t
  if progress old s.history w && strict db gs s.sql t &&
      (!w.isEmpty || executed result)
  then some ⟨t, remember s.history old w⟩ else none

/-- A missing or stale execution record cannot authorize publication.
    Strings are raw SQL, not normalized ASTs. Executor IDs model object identity. -/
structure Receipt where
  initial : String
  sql : String
  executor : Nat
  result : Status
structure Publication where
  original : String
  requested : String
  executor : Nat
  loopExecutor : Nat
  firstSql : String
  lastSql : String
  active : List Key
  initialFailure : Bool
def publish (p : Publication) (proof : Option Receipt) : String :=
  match proof with
  | none => p.original
  | some r =>
    if p.initialFailure && p.requested != p.original &&
       r.initial == p.original && r.sql == p.requested &&
       r.executor == p.executor && p.loopExecutor == p.executor &&
       p.firstSql == p.original && p.lastSql == p.requested &&
       p.active.isEmpty && executed r.result
    then p.requested else p.original

end Bridge
