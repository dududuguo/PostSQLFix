import Std

/-!
Predicate-site model for repair/alignment.py::_predicate_alignment.
The SQL parser is represented by a decomposition into a prefix, the
bound input token, and a suffix. There is one failing comparison in
each fixture. Other predicates are supported and do not remove any
witness. A comparison in a subquery is outside the writable site.
Only the static-valid fragment is generated. The multi-edit loop and
rollback are separate from this model.

The two rows of t(id INT,a TEXT,b TEXT,old TEXT) are
(1,'needle','none','none'), (2,'none','needle','none').
The only row of u(id INT,c TEXT) is (2,'none').
All fixture data and SQL tokens are ASCII. Numeric coercion below is
restricted to the text literal '9' and the predicate >1.
-/
set_option autoImplicit false
namespace EngineeringAlignmentFrame

inductive Cell where
  | number (n : Int)
  | text (s : String)
  deriving Repr, DecidableEq

structure Row where
  id : Int
  a : String
  b : String
  oldValue : String
  deriving Repr, DecidableEq

def base : List Row := [⟨1,"needle","none","none"⟩,⟨2,"none","needle","none"⟩]
def joined := base.filter (·.id == 2)

inductive Source where
  | physical | innerJoin | cte | chain | star | chainStar | derivedStar
  | subset | hidden | renamed | numeric | unionRows
  deriving Repr, DecidableEq

inductive Field where
  | a | b | id | old | c | marker | display | wrong
  deriving Repr, DecidableEq

def Field.label : Field → String
  | .a => "a" | .b => "b" | .id => "id" | .old => "old" | .c => "c"
  | .marker => "marker" | .display => "display_name" | .wrong => "wrong"

structure Ref where
  role : String
  field : Field
  deriving Repr, DecidableEq

def Ref.name (r : Ref) := r.role ++ "." ++ r.field.label
def x (f : Field) : Ref := ⟨"x",f⟩
def y (f : Field) : Ref := ⟨"y",f⟩

/-- The order is canonical by role, then case-folded exported name. In
particular a source's hidden input columns cannot be candidates. -/
def exports (src : Source) : List Ref :=
  match src with
  | .subset => [x .b, x .id, x .old]
  | .hidden => [x .id, x .old]
  | .renamed => [x .display, x .id, x .marker]
  | .numeric => [x .a, x .id, x .wrong]
  | .innerJoin => [x .a, x .b, x .id, x .old, y .c, y .id]
  | _ => [x .a, x .b, x .id, x .old]

def cell (src : Source) (r : Row) (ref : Ref) : Cell :=
  match ref.field with
  | .a => .text (if src == .numeric then "9" else r.a)
  | .display => .text r.a
  | .b => .text r.b
  | .id => .number r.id
  | .wrong => .number (r.id - 2)
  | .old | .marker => .text r.oldValue
  | .c => .text "none"

inductive Comparison where
  | equal | different | like | notLike | member | notMember
  | between | absent | greater | isNull
  deriving Repr, DecidableEq

def Comparison.sql : Comparison → String
  | .equal => "='needle'" | .different => "<>'none'"
  | .like => " LIKE 'nee%'" | .notLike => " NOT LIKE 'no%'"
  | .member => " IN ('needle','absent')" | .notMember => " NOT IN ('none','absent')"
  | .between => " BETWEEN 'na' AND 'nf'" | .absent => "='absent'"
  | .greater => ">1" | .isNull => " IS NULL"

def matchesValue : Comparison → Cell → Bool
  | .equal, .text s => s == "needle"
  | .different, .text s => s != "none"
  | .like, .text s => s.startsWith "nee"
  | .notLike, .text s => !(s.startsWith "no")
  | .member, .text s => ["needle","absent"].contains s
  | .notMember, .text s => !(["none","absent"].contains s)
  | .between, .text s => decide ("na" ≤ s ∧ s ≤ "nf")
  | .absent, .text s => s == "absent"
  | .greater, .number n => decide (n > 1)
  | .greater, .text s => s == "9"
  | _, _ => false

inductive Site where
  | outer | inner
  deriving Repr, DecidableEq

structure Frame where
  source : Source
  before : String
  target : Ref := x .old
  cmp : Comparison := .equal
  after : String := ""
  site : Site := .outer
  qualified : Bool := true
  trivia : String := ""
  deriving Repr, DecidableEq

def Frame.input (f : Frame) : String :=
  (if f.qualified then f.target.role ++ "." ++ f.trivia else "") ++ f.target.field.label

def Frame.rest (f : Frame) : String := f.cmp.sql ++ f.after

def Frame.sql (f : Frame) := f.before ++ f.input ++ f.rest

def wildcard : Source → Bool
  | .star | .chainStar | .derivedStar => true
  | _ => false

def derived : Source → Bool
  | .physical | .innerJoin => false
  | _ => true

def compatible (strict : Bool) (f : Frame) (c : Ref) : Bool :=
  let numeric := c.field == .id || c.field == .wrong
  (!strict && derived f.source) || f.cmp == .isNull || numeric == (f.cmp == .greater)

/-- The old Table shortcut ran its probe on one occurrence even when
the outer FROM was a join. Base-table rows can then be false witnesses. -/
def rowsFor (strict : Bool) (src : Source) (role : String) : List Row :=
  match src with
  | .innerJoin => if strict || role == "y" then joined else base
  | .subset => joined
  | .unionRows => base ++ base
  | _ => base

def supports (strict : Bool) (f : Frame) (c : Ref) : Bool :=
  (rowsFor strict f.source c.role).any (fun r => matchesValue f.cmp (cell f.source r c))

def eligible (strict : Bool) (f : Frame) (c : Ref) : Bool :=
  c != f.target && compatible strict f c && supports strict f c

def choose (strict : Bool) (f : Frame) : Option Ref := do
  if f.site != .outer || (!strict && wildcard f.source) then none
  else if supports strict f f.target then none
  else (exports f.source).find? (eligible strict f)

/-- The legacy program may provisionally choose a value that has no row
in the real input. Its final execution check then retains the original. -/
def finalChoice (strict : Bool) (f : Frame) : Option Ref := do
  let c ← choose strict f
  if supports true f c then some c else none

def replacement (strict : Bool) (f : Frame) (c : Ref) : String :=
  "`" ++ c.role ++ "`." ++ (if strict then f.trivia else "") ++ "`" ++ c.field.label ++ "`"

def render (strict : Bool) (f : Frame) : String :=
  match finalChoice strict f with
  | none => f.sql
  | some c => f.before ++ replacement strict f c ++ f.rest

theorem protectedText (f : Frame) (c : Ref) (h : finalChoice true f = some c) :
    render true f = f.before ++ replacement true f c ++ f.cmp.sql ++ f.after := by
  simp [render,h,Frame.rest,String.append_assoc]

theorem skipNested (f : Frame) (h : f.site = .inner) :
    render true f = f.sql := by
  simp [render,finalChoice,choose,h]

theorem supportedChoice (f : Frame) (c : Ref) (h : choose true f = some c) :
    c ∈ exports f.source ∧ c ≠ f.target ∧ compatible true f c = true ∧
    supports true f c = true := by
  unfold choose at h
  split at h
  · contradiction
  split at h
  · contradiction
  have mem := List.mem_of_find?_eq_some h
  have good := List.find?_some h
  simp [eligible] at good
  exact ⟨mem,good.1.1,good.1.2,good.2⟩

theorem strictChoiceSurvives (f : Frame) : finalChoice true f = choose true f := by
  cases h : choose true f with
  | none => simp [finalChoice,h]
  | some c => simp [finalChoice,h,(supportedChoice f c h).2.2.2]

def direct : Frame := {source := .physical, before := "SELECT x.id FROM t x WHERE "}
def joinQ : Frame := {source := .innerJoin, before := "SELECT x.id FROM t x JOIN u y ON y.id=x.id WHERE "}
def numericQ : Frame := {
  source := .numeric, target := x .wrong, cmp := .greater,
  before := "WITH c AS (SELECT '9' AS a,x.id,x.id-2 AS wrong FROM t x) SELECT x.id FROM c x WHERE " }
def commented : Frame := {direct with trivia := "/*keep*/"}
def stars : Frame := {
  source := .chainStar,
  before := "WITH c AS (SELECT x.* FROM t x), d AS (SELECT x.* FROM c x) SELECT x.id FROM d x WHERE " }

theorem falseWitness :
    choose false joinQ = some (x .a) ∧ finalChoice false joinQ = none ∧
    finalChoice true joinQ = some (x .b) := by decide +kernel

theorem falseOriginalSupport :
    supports false {joinQ with target := x .a} (x .a) = true ∧
    supports true {joinQ with target := x .a} (x .a) = false ∧
    finalChoice true {joinQ with target := x .a} = some (x .b) := by decide +kernel

theorem lostType :
    finalChoice false numericQ = some (x .a) ∧
    finalChoice true numericQ = some (x .id) := by decide +kernel

theorem missingStar :
    finalChoice false stars = none ∧ finalChoice true stars = some (x .a) := by decide +kernel

#guard render true commented == "SELECT x.id FROM t x WHERE `x`./*keep*/`a`='needle'"
#guard render false commented == "SELECT x.id FROM t x WHERE `x`.`a`='needle'"
#guard finalChoice true {direct with cmp := .absent} == none
#guard finalChoice true {direct with site := .inner} == none

def projectionCases : List Frame := [
  stars,
  { source := .star, before := "WITH c AS (SELECT * FROM t) SELECT x.id FROM c x WHERE " },
  { source := .derivedStar, before := "SELECT x.id FROM (SELECT x.* FROM t x) x WHERE " },
  { source := .cte, before := "WITH c AS (SELECT x.id,x.a,x.b,x.old FROM t x) SELECT x.id FROM c x WHERE " },
  { source := .chain,
    before := "WITH c AS (SELECT x.id,x.a,x.b,x.old FROM t x WHERE x.old='none'), d AS (SELECT x.id,x.a,x.b,x.old FROM c x) SELECT x.id FROM d x WHERE " },
  { source := .subset, before := "WITH c AS (SELECT x.id,x.old,x.b FROM t x WHERE x.id=2) SELECT x.id FROM c x WHERE " },
  { source := .hidden, before := "WITH c AS (SELECT x.id,x.old FROM t x) SELECT x.id FROM c x WHERE " },
  { source := .renamed, target := x .marker,
    before := "WITH c AS (SELECT x.id,x.a AS display_name,x.old AS marker FROM t x) SELECT x.id FROM c x WHERE " },
  { source := .unionRows,
    before := "WITH c AS (SELECT id,a,b,old FROM t UNION ALL SELECT id,a,b,old FROM t) SELECT x.id FROM c x WHERE " },
  numericQ ]

def boundaryCases : List Frame := [
  commented,
  {direct with qualified := false},
  {direct with before := "SELECT x.old FROM t x WHERE 'x.old'='x.old' AND ", after := " ORDER BY x.old"},
  {direct with before := "SELECT x.old FROM t x WHERE ", after := " AND x.old='none' ORDER BY x.old"},
  {direct with before := "SELECT x.old FROM t x WHERE ",
               after := " AND EXISTS(SELECT 1 FROM t x WHERE x.old='none') ORDER BY x.old"},
  {direct with site := .inner, before := "SELECT x.id FROM t x WHERE EXISTS(SELECT 1 FROM t x WHERE ", after := ")"},
  {direct with site := .inner, before := "WITH c AS (SELECT x.id FROM t x WHERE ", after := ") SELECT * FROM c"},
  {joinQ with target := x .a} ]

def corpus : List Frame :=
  let ops := [Comparison.equal,.different,.like,.notLike,.member,.notMember,.between,.isNull,.absent]
  ops.map (fun cmp => {direct with cmp}) ++ ops.map (fun cmp => {joinQ with cmp}) ++
  projectionCases ++ boundaryCases

#guard corpus.all (fun f => !supports true f f.target)

/-- TSV: original and expected target, start offset, exclusive end offset, SQL.
A dash denotes unchanged SQL. All span offsets refer to the input. -/
def dump : IO Unit :=
  for f in corpus do
    let old := ((finalChoice false f).map Ref.name).getD "-"
    let current := ((finalChoice true f).map Ref.name).getD "-"
    let start := f.before.length
    IO.println s!"{old}\t{current}\t{start}\t{start + f.input.length}\t{f.sql}"

/-- Exact byte-oriented regression variant for the MySQL quoting convention. -/
def dumpExact : IO Unit :=
  for f in corpus do
    IO.println s!"{render false f}\t{render true f}\t{f.sql}"

end EngineeringAlignmentFrame
