import Std

/-!
An executable comparison of group_issues and _strict_group on a bounded
MySQL fragment. Each SELECT has one source. The outer source is t AS x,
inner sources are t(a,b) or u(a,c), all with complete empty unique-key
metadata. Every use has a nearest owner. There is no derived table, HAVING,
ROLLUP or aggregate whose operands refer only to an outer query.

The old path models SQLGlot pruning in validation/mysql_grouping.py and
validation/mysql_blocks.py. Both inspections stop at a nested SELECT.
The reference path crosses a subquery in a grouped projection and, with
explicit grouping keys, in ORDER BY. Ordering a single implicit group
adds no row-input obligation in this check on MySQL 8.0.28. A WHERE
on the grouped block remains a row filter. A WHERE in an observed nested
SELECT can instead read the enclosing row. These predicates model the
BEAVER profile with ONLY_FULL_GROUP_BY enabled, not SQL result values.
-/
set_option autoImplicit false
namespace EngineeringCorrelated

structure Source where
  table : String
  role : String
  deriving DecidableEq, Repr

def Source.cols (s : Source) : List String :=
  if s.table == "t" then ["a","b"] else ["a","c"]

def x : Source := ⟨"t","x"⟩
def y : Source := ⟨"u","y"⟩
def z : Source := ⟨"u","z"⟩

/-- The alias on the nearest matching source shadows any outer alias.
The owner is identified by lexical depth, not alias spelling alone. -/
def owns (s : Source) (qualifier name : String) : Bool :=
  if qualifier.isEmpty then s.cols.contains name else qualifier == s.role

def outerUse (inner : List Source) (qualifier name : String) : Bool :=
  !(inner.any (fun src => owns src qualifier name)) && owns x qualifier name

inductive E where
  | one
  | col (role name : String)
  | eq (a b : E)
  | count
  | max (arg : E)
  | sumCase (predicate : E)
  | anyValue (arg : E)
  | windowAvg (arg : E)
  | windowSum (arg : E)
  | windowCase (predicate : E)
  | rowNumber (partition : E)
  | existsQ (src : Source) (value condition : E)
  | scalar (src : Source) (value condition : E)
  deriving DecidableEq, Repr

def xa := E.col "x" "a"
def xb := E.col "x" "b"
def yc := E.col "y" "c"

def groupAggregate : E → Bool
  | .max _ | .sumCase _ | .count => true
  | .windowAvg e | .windowSum e | .windowCase e | .rowNumber e | .anyValue e => groupAggregate e
  | .eq a b => groupAggregate a || groupAggregate b
  | _ => false

inductive Pass where
  | beta | strict | reference
  deriving DecidableEq, Repr

/-- beta prunes all AggFunc nodes including analytic aggregates. The stricter
block walk sees inputs of a window function, but still prunes a subquery. -/
def reads (p : Pass) (inner : List Source) : E → List String
  | .one | .count | .max _ | .sumCase _ | .anyValue _ => []
  | .col a n => if outerUse inner a n then [n] else []
  | .eq a b => reads p inner a ++ reads p inner b
  | .rowNumber e => reads p inner e
  | .windowAvg e | .windowSum e | .windowCase e =>
    if p == .beta then [] else reads p inner e
  | .existsQ src value pred | .scalar src value pred =>
    if p == .reference then
      reads p (src::inner) value ++ reads p (src::inner) pred
    else []

structure Query where
  items : List E
  keys : List String := []
  filter : E := .one
  order : E := .one
  deriving DecidableEq, Repr

def determined (q : Query) : List String :=
  match q.filter with
  | .eq (.col "x" name) .one => name :: q.keys
  | _ => q.keys

def grouped (q : Query) := !q.keys.isEmpty || q.items.any groupAggregate

def unknown (q : Query) (xs : List String) : Bool :=
  xs.any (fun n => !(determined q).contains n)

/-- The old equality-closure helper drops completeness on a WHERE EXISTS.
Partial knowledge is still enough for the explicit GROUP BY projection pass. -/
def complete (q : Query) : Bool :=
  match q.filter with
  | .one | .eq (.col "x" _) .one => true
  | _ => false

def legacy (q : Query) : Bool :=
  let explicit := !q.keys.isEmpty && unknown q (q.items.flatMap (reads .beta []))
  let stricter := grouped q && complete q &&
    unknown q (q.items.flatMap (reads .strict []) ++ reads .strict [] q.order)
  explicit || stricter

def reference (q : Query) : Bool :=
  let ordering := if q.keys.isEmpty then [] else reads .reference [] q.order
  grouped q && unknown q (q.items.flatMap (reads .reference []) ++ ordering)

theorem implicitOrderIgnored (q : Query) (h : q.keys = []) (ord : E) :
    reference {q with order := ord} = reference q := by
  cases q
  simp_all [reference,grouped,unknown,determined]

theorem noLocalCapture (src : Source) (name : String) (inner : List Source)
    (nonempty : src.role.isEmpty = false) :
    outerUse (src :: inner) src.role name = false := by
  simp [outerUse, owns, nonempty]

theorem unqualifiedShadow (src : Source) (name : String) (inner : List Source)
    (localColumn : name ∈ src.cols) :
    outerUse (src :: inner) "" name = false := by
  have empty : "".isEmpty = true := by decide
  simp [outerUse, owns, empty, localColumn]

theorem outerAggregationShields (p : Pass) (inner : List Source) (e : E) :
    reads p inner (.sumCase e) = [] := by rfl

theorem oldSubqueryPruned (src : Source) (v f : E) :
    reads .beta [] (.existsQ src v f) = [] ∧
    reads .strict [] (.existsQ src v f) = [] := ⟨rfl,rfl⟩

theorem correlatedInput (src : Source) (n : String)
    (outer : outerUse [src] "x" n = true) :
    reads .reference [] (.existsQ src .one (.eq .one (.col "x" n))) = [n] := by
  simp [reads, outer]

def corr (e : E) : E := .existsQ y .one (.eq yc e)
def scalarMax (e : E) : E := .scalar y (.max yc) (.eq yc e)
def nested (e : E) : E := .existsQ y .one (.existsQ z .one (.eq (.col "z" "a") e))
def shadow : E := .existsQ x .one (.eq xb .one)
def deepShadow : E := .existsQ x .one (corr xb)
def implicitQ (e : E) : Query := {items := [.count,e]}
def explicitQ (e : E) : Query := {items := [xa,e],keys := ["a"]}
def rowFilter (e : E) : Query := {items := [xa], keys := ["a"], filter := e}
def sortedQ (e : E) : Query := {items := [xa], keys := ["a"], order := e}
def fixB (q : Query) : Query := {q with filter := .eq xb .one}

def orderBySubquery := E.scalar y (.max yc) (.eq (.col "y" "a") xb)
def orderPairs : List Query :=
  [ {items := [.max xb], order := xa},
    {items := [.max xb], keys := ["b"], order := xa},
    {items := [.count], order := orderBySubquery},
    {items := [.count], keys := ["a"], order := orderBySubquery},
    {items := [.count], order := .windowSum xb},
    {items := [.count], keys := ["a"], order := .windowSum xb},
    {items := [.count,xb], order := xa} ]

#guard orderPairs.map reference == [false,true,false,true,false,true,true]
#guard orderPairs.map legacy == [true,true,false,false,true,true,true]

theorem missedProjection :
    legacy (explicitQ (corr xb)) = false ∧ reference (explicitQ (corr xb)) = true := by
  decide +kernel

theorem missedOrder :
    legacy (sortedQ (scalarMax xb)) = false ∧ reference (sortedQ (scalarMax xb)) = true := by
  decide +kernel

theorem missedImplicit :
    legacy (implicitQ (corr xb)) = false ∧ reference (implicitQ (corr xb)) = true := by
  decide +kernel

theorem phaseSensitive :
    reference (explicitQ (corr xb)) = true ∧
    reference (explicitQ (.sumCase (corr xb))) = false ∧
    reference (rowFilter (corr xb)) = false ∧
    reference (explicitQ (.windowCase (corr xb))) = true := by
  decide +kernel

#guard reference (explicitQ (nested xb))
#guard !reference (explicitQ shadow)
#guard !reference (explicitQ deepShadow)
#guard !reference (explicitQ (corr xa))
#guard !reference (fixB (explicitQ (corr xb)))
#guard reference (explicitQ (.windowAvg xb))
#guard !reference (explicitQ (.windowAvg (.max xb)))
#guard reference (implicitQ xb)
#guard !reference {items := [xa,.windowAvg xb]}
#guard reference {items := [.count,xb], filter := corr xb}
#guard !legacy {items := [.count,xb], filter := corr xb}

def renderE : E → String
  | .one => "1"
  | .col r n => if r.isEmpty then n else r ++ "." ++ n
  | .eq a b => renderE a ++ "=" ++ renderE b
  | .count => "COUNT(*)"
  | .max e => "MAX(" ++ renderE e ++ ")"
  | .sumCase e => "SUM(CASE WHEN " ++ renderE e ++ " THEN 1 ELSE 0 END)"
  | .anyValue e => "ANY_VALUE(" ++ renderE e ++ ")"
  | .windowAvg e => "AVG(" ++ renderE e ++ ") OVER ()"
  | .windowSum e => "SUM(" ++ renderE e ++ ") OVER ()"
  | .windowCase e => "AVG(CASE WHEN " ++ renderE e ++ " THEN 1 ELSE 0 END) OVER ()"
  | .rowNumber e => "ROW_NUMBER() OVER (PARTITION BY " ++ renderE e ++ ")"
  | .existsQ s v f =>
    s!"EXISTS(SELECT {renderE v} FROM {s.table} {s.role}" ++
      (if f == .one then "" else " WHERE " ++ renderE f) ++ ")"
  | .scalar s v f =>
    s!"(SELECT {renderE v} FROM {s.table} {s.role}" ++
      (if f == .one then "" else " WHERE " ++ renderE f) ++ ")"

def sql (q : Query) :=
  "SELECT " ++ String.intercalate "," (q.items.map renderE) ++ " FROM t x" ++
  (if q.filter == .one then "" else " WHERE " ++ renderE q.filter) ++
  (if q.keys.isEmpty then "" else " GROUP BY " ++ String.intercalate "," (q.keys.map ("x." ++ ·))) ++
  (if q.order == .one then "" else " ORDER BY " ++ renderE q.order)

def caseList : List Query :=
  let examples : List E := [
    xa, xb, corr xa, corr xb, corr (.col "" "b"), corr (.col "" "a"),
    .existsQ y xa .one, .existsQ y xb .one, scalarMax xa, scalarMax xb,
    nested xa, nested xb, shadow, deepShadow, .sumCase (corr xb),
    .windowAvg xb, .windowAvg (.max xb), .rowNumber xb, .windowCase (corr xb), .anyValue xb]
  examples.map explicitQ ++ examples.map implicitQ ++
  [rowFilter (corr xb), rowFilter (nested xb), sortedQ (scalarMax xb), sortedQ (scalarMax xa),
   sortedQ xb, sortedQ (.max xb), fixB (explicitQ (corr xb)), fixB (implicitQ (corr xb)),
   fixB (implicitQ xb), {items := [xa,corr xb], keys := ["a","b"]},
   {items := [xa, .windowAvg xb]}, {items := [xa, .windowAvg (.max xb)]},
   {items := [.count], filter := corr xb}, {items := [.count,xb], filter := corr xb},
   {items := [xa,corr xb]}, {items := [xa,scalarMax xb]}] ++ orderPairs

def corpus : List (String × Nat × Nat) :=
  caseList.map fun q => (sql q, (legacy q).toNat, (reference q).toNat)

def dump : IO Unit :=
  for (statement,old,current) in corpus do
    IO.println s!"{old}\t{current}\t{statement}"

end EngineeringCorrelated
