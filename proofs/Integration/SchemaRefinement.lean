import SQLRepresentation
import IntegrationBase
set_option autoImplicit false

namespace SelectSQL
open AbstractAC Guarantees

inductive Engine where
  | sqlite | mysql
  deriving DecidableEq, Repr

inductive Column where
  | x | y
  deriving DecidableEq, Repr

def Expr.column : Expr → Column
  | .y => .y
  | _ => .x

def Column.field : Column → Expr
  | .x => .x
  | .y => .y

/-- t.id and u.id are fixed sources. The other columns belong to u.
    lookup is a declared authorization for this particular edge. -/
structure Base where
  columns : List Column
  lookup : Bool
  signedX : Bool
  idKey : Bool
  fromId : List Column

/-- The catalog carries a vetted non-null unique key on u.id and the
    columns generated from u.id. Visibility covers both function lists. -/
structure Snapshot where
  base : Base
  indexes : Option Bool
  generated : Option (List Column)
  visible : Bool
  stored : Option (List String)
  loaded : Option (List String)
  config : SchemaDefaults.Dialect

inductive Fault where
  | source | unknown (c : Column) | grouping (c : Column) | routine
  deriving DecidableEq, Repr

inductive Op where
  | add | bind (c : Column) | cast
  deriving DecidableEq, Repr

/- Declarative obligations refer only to facts from the original snapshot.
   In particular, a missing field of the catalog is not negative evidence. -/
def Strict (s : Snapshot) : Prop :=
  (s.config.mode = none ∧ s.config.profileStrict = true) ∨
    ∃ names, s.config.mode = some names ∧ "ONLY_FULL_GROUP_BY" ∈ names

def Determined (s : Snapshot) (c : Column) : Prop :=
  s.base.idKey = true ∨ c ∈ s.base.fromId ∨
    ∃ k xs, s.indexes = some k ∧ s.generated = some xs ∧ (k = true ∨ c ∈ xs)

def Absent (s : Snapshot) : Prop :=
  s.visible = true ∧ ∃ a b, s.stored = some a ∧ s.loaded = some b ∧
    "F_SQLFIX" ∉ a ∧ "F_SQLFIX" ∉ b

def FaultAt (d : Engine) (s : Snapshot) (q : Query) : Fault → Prop
  | .source => q.joined = false
  | .unknown c => c = q.field.column ∧ c ∉ s.base.columns
  | .grouping c => c = q.field.column ∧ d = .mysql ∧ q.grouped = true ∧
      Strict s ∧ ¬Determined s c
  | .routine => d = .mysql ∧ q.field = .routineX ∧ Absent s

def Grant (b : Base) (q : Query) : Op → Prop
  | .add => q.joined = false ∧ b.lookup = true
  | .bind c => (q.field = .x ∨ q.field = .y) ∧ q.field.column ∉ b.columns ∧ c ∈ b.columns
  | .cast => b.signedX = true ∧ .x ∈ b.columns

/- Implementation. The enriched view is used for diagnosis only. -/
def enrich (b : Base) (idx : Bool) (gs : List Column) :=
  {b with idKey := b.idKey || idx, fromId := b.fromId ++ gs}

def allow (b : Base) (q : Query) : Op → Bool
  | .add => !q.joined && b.lookup
  | .bind c => (q.field == .x || q.field == .y) &&
      !(b.columns.contains q.field.column) && b.columns.contains c
  | .cast => b.signedX && b.columns.contains .x

def report (d : Engine) (b : Base) (strict : Bool) (functions : Option (List String))
    (q : Query) : List Fault :=
  let c := q.field.column
  (if q.joined then [] else [.source]) ++
  (if b.columns.contains c then [] else [.unknown c]) ++
  (if d == .mysql && q.grouped && strict && !(b.idKey || b.fromId.contains c)
   then [.grouping c] else []) ++
  (if d == .mysql && MySQLDiagnostics.missing (q.field == .routineX) true functions "F_SQLFIX"
   then [.routine] else [])

def setup (d : Engine) (s : Snapshot) : Setup Base Bool (List Column) Query Fault Op where
  schema := ⟨s.base,⟨s.indexes,s.generated,SchemaDefaults.available s.visible s.stored s.loaded⟩⟩
  config := s.config
  derive := enrich
  analyze b strict funcs q := if inDomain q then some (report d b strict funcs q) else none
  allow := allow

def view (d : Engine) (s : Snapshot) :=
  SchemaDefaults.diagnosticView enrich (setup d s).schema

def analyze (d : Engine) (s : Snapshot) :=
  report d (view d s) (SchemaDefaults.strict s.config)
    (SchemaDefaults.available s.visible s.stored s.loaded)

theorem strict_iff (s : Snapshot) : SchemaDefaults.strict s.config = true ↔ Strict s := by
  unfold Strict SchemaDefaults.strict
  cases s.config.mode <;> simp

theorem columns_eq (d : Engine) (s : Snapshot) : (view d s).columns = s.base.columns := by
  unfold view setup SchemaDefaults.diagnosticView
  dsimp
  cases s.indexes <;> cases s.generated <;> rfl

theorem determined_iff (d : Engine) (s : Snapshot) (c : Column) :
    ((view d s).idKey || (view d s).fromId.contains c) = true ↔ Determined s c := by
  unfold view setup SchemaDefaults.diagnosticView Determined
  dsimp
  cases s.indexes <;> cases s.generated <;> simp [enrich]
  tauto

theorem diagnostics (d : Engine) (s : Snapshot) (q : Query) (f : Fault) :
    f ∈ analyze d s q ↔ FaultAt d s q f := by
  simp only [analyze, report, List.mem_append, List.mem_ite_nil_left,
    List.mem_ite_nil_right, List.mem_singleton, columns_eq, Bool.and_eq_true,
    beq_iff_eq, strict_iff, SchemaDefaults.report_iff]
  have det := determined_iff d s q.field.column
  simp only [Bool.or_eq_true, List.contains_iff_mem] at det
  cases f <;> simp [FaultAt, Absent, and_assoc]
  · constructor
    · rintro ⟨h,rfl⟩; exact ⟨rfl,h⟩
    · rintro ⟨rfl,h⟩; exact ⟨h,rfl⟩
  · rename_i c
    by_cases he : c = q.field.column
    · simp [he, ←det]
    · simp [he]

theorem authorization (b : Base) (q : Query) (o : Op) :
    allow b q o = true ↔ Grant b q o := by cases o <;> simp [allow,Grant,and_assoc]

inductive Slot where
  | source | field | predicate | group
  deriving DecidableEq

abbrev Value := Sum Expr (Sum Bool (Option String))

def read (q : Query) : Slot → Value
  | .field => .inl q.field
  | .source => .inr (.inl q.joined)
  | .predicate => .inr (.inr q.predicate)
  | .group => .inr (.inl q.grouped)

def contract (b : Base) : Contract Query Op Slot Value where
  read := read
  grant := Grant b
  writable _ o l := (o = .add ∧ l = .source) ∨ (o ≠ .add ∧ l = .field)
  effect x o y := match o with
    | .add => x.joined = false ∧ y.joined = true
    | .bind c => x.joined = true ∧ y.field = c.field
    | .cast => x.joined = true ∧ x.field = .x ∧ y.field = .signedX
  keep _ o y := match o with
    | .add => y.joined = true
    | .bind c => y.field.column = c
    | .cast => y.field = .signedX

def checks (b : Base) : LocalChecks Query Op Slot where
  changes x y := [Slot.source,.field,.predicate,.group].filter fun l => match l with
    | .source => x.joined != y.joined
    | .field => x.field != y.field
    | .predicate => x.predicate != y.predicate
    | .group => x.grouped != y.grouped
  granted := allow b
  writes _ o l := l == (if o == .add then .source else .field)
  applyOK x o y := match o with
    | .add => !x.joined && y.joined
    | .bind c => x.joined && y.field == c.field
    | .cast => x.joined && x.field == .x && y.field == .signedX
  holds _ o y := match o with
    | .add => y.joined
    | .bind c => y.field.column == c
    | .cast => y.field == .signedX

theorem rules (b : Base) : RuleLaws (contract b) (checks b) where
  separates := by
    rintro ⟨e,j,w,g⟩ ⟨e',j',w',g'⟩ h
    have he := h .field
    have hj := h .source
    have hw := h .predicate
    have hg := h .group
    simp only [contract, read, Sum.inr.injEq, Sum.inl.injEq] at he hj hw hg
    cases he; cases hj; cases hw; cases hg; rfl
  diff := by intro x y l; cases l <;> simp [checks,contract,read]
  menu := authorization b
  mask := by intro q o l; cases o <;> cases l <;> simp [checks,contract]
  action := by intro q o t; cases o <;> simp [checks,contract,and_assoc]
  post := by intro q o t; cases o <;> simp [checks,contract]

end SelectSQL
