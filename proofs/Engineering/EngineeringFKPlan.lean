import Proofs.ScopeCTE.Scope

/-! One added INNER JOIN, multiple diagnosed references in one role.
The external catalog may witness a full single-column foreign key to a
unique non-PK column. Bag preservation of a LEFT lookup is a separate
obligation. Here the only guarantee is the structural operator contract.
A nonterminal edit cannot renumber existing source roles. -/
set_option autoImplicit false
namespace EngineeringFKPlan
open PostSQLFix.ScopeCTE.Scope

inductive KeyEvidence where
  | primary | uniqueKey | component | unknown
  deriving DecidableEq, Repr

inductive Placement where
  | suffix | beforeInner | beforeLeft | beforeAnchor
  deriving DecidableEq, Repr

inductive Shape where
  | qualified | bare | batch | swapped | stale | extra
  deriving DecidableEq, Repr

structure Input where
  key : KeyEvidence := .primary
  place : Placement := .suffix
  shape : Shape := .qualified
  terminal : Bool := true
  equality : Bool := true
  inner : Bool := true
  captured : Bool := false
  deriving Repr

def target : Source := ⟨2,["id","t_uuid","c","cost","marker"]⟩
def row : Block := [("x",⟨0,["id","uuid","b"]⟩),("z",⟨1,["id","e"]⟩),("y",target)]
def bare (xs : Block) (n : String) : Bool :=
  let providers := xs.filter fun p => p.2.columns.contains n
  providers.map Prod.fst == ["y"] && resolve "y" n [xs] == .bound 2 n

def authority (i : Input) :=
  i.key == .primary || i.key == .uniqueKey

def placement (i : Input) :=
  -- The fixed v z ON x.id=z.id edge here is independent of y.
  -- EngineeringFKPlacement proves the general LEFT placement criterion.
  i.place == .suffix || (i.terminal && (i.place == .beforeInner || i.place == .beforeLeft))

def check (i : Input) :=
  authority i && placement i && i.equality && i.inner && !i.captured &&
    match i.shape with
    | .bare => bare row "c"
    | .qualified => resolve "y" "c" [row] == .bound 2 "c"
    | .batch => ["c","cost"].all fun n => resolve "y" n [row] == .bound 2 n
    | _ => false

def prior (i : Input) :=
  i.key == .primary && i.place == .suffix && i.equality && i.inner && i.shape == .qualified

theorem stableOrder (i : Input) (h : check i = true) (nonterminal : i.terminal = false) :
    i.place = .suffix := by
  simp [check,placement,nonterminal] at h
  exact h.1.1.1.1.2

theorem singleColumn (i : Input) (h : check i = true) :
    i.key = .primary ∨ i.key = .uniqueKey := by
  simp [check,authority] at h
  exact h.1.1.1.1.1

theorem bareUnambiguous (xs : Block) (n : String) (ok : bare xs n = true) :
    ((xs.filter fun p => p.2.columns.contains n).map Prod.fst = ["y"]) ∧
    resolve "y" n [xs] = .bound 2 n := by
  simpa [bare] using ok

theorem batchResolves :
    ∀ n ∈ ["c","cost"], resolve "y" n [row] = .bound 2 n := by
  intro n h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl <;> decide

def render (i : Input) : String × String :=
  let zz := if i.place == .beforeLeft then " LEFT JOIN v z ON x.id=z.id"
    else " JOIN v z ON x.id=z.id"
  let anchor := " FROM t x"
  let extra := (if i.inner then " JOIN" else " LEFT JOIN") ++
    " u y ON " ++ if i.equality then "x.uuid=y.t_uuid" else "x.b=y.t_uuid"
  let newFrom := match i.place with
    | .suffix => anchor ++ zz ++ extra
    | .beforeInner | .beforeLeft => anchor ++ extra ++ zz
    | .beforeAnchor => " FROM v z" ++ extra ++ " JOIN t x ON x.id=z.id"
  let initial := if i.place == .beforeAnchor then " FROM v z JOIN t x ON x.id=z.id" else anchor ++ zz
  let (a,b) := match i.shape with
    | .qualified => ("x.c","y.c")
    | .bare => ("c","c")
    | .batch => ("x.c,x.cost","y.c,y.cost")
    | .swapped => ("x.c,x.cost","y.cost,y.c")
    | .stale => ("x.c,x.c","y.c,x.c")
    | .extra => ("x.c,x.b","y.c,y.cost")
  let start := if i.captured then "SELECT 1 FROM w p WHERE EXISTS (SELECT " else "SELECT "
  let suffix := if i.captured then " WHERE marker>0)" else " WHERE x.b>0"
  (start ++ a ++ initial ++ suffix, start ++ b ++ newFrom ++ suffix)

def variants : List Input :=
  ([KeyEvidence.primary,.uniqueKey,.component,.unknown].flatMap fun key =>
    [Placement.suffix,.beforeInner,.beforeLeft,.beforeAnchor].flatMap fun place =>
      [Shape.qualified,.bare,.batch,.swapped,.stale,.extra].map fun shape =>
        ({key,place,shape} : Input))
  ++ [{terminal := false, place := .beforeInner}, {terminal := false}, {inner := false},
      {equality := false}, {captured := true}]

def keyTag : KeyEvidence → String
  | .primary => "pk" | .uniqueKey => "unique" | .component => "part" | .unknown => "unknown"

/-- ASCII fixture for MySQL lower_case_table_names = 1. The catalog
lookup normalizes the physical spelling, never the displayed alias. -/
def folded (source dest use : String) : Bool :=
  source.toLower == "t" && dest.toLower == "u" &&
  resolve use.toLower "c" [row] == .bound 2 "c"

theorem foldedOwner (a b u : String) (h : folded a b u = true) :
    a.toLower = "t" ∧ b.toLower = "u" ∧ resolve u.toLower "c" [row] = .bound 2 "c" := by
  simpa [folded,and_assoc] using h

def dump : IO Unit := do
  for i in variants do
    let (a,b) := render i
    IO.println (String.intercalate "\t" [keyTag i.key,toString i.terminal.toNat,
      toString (prior i).toNat,toString (check i).toNat,a,b])
  for table in ["T","t"] do
    for owner in ["x","X"] do
      for dst in ["u","U"] do
        for use in ["y","Y","z"] do
          let lhs := s!"SELECT {owner}.c FROM {table} {owner}"
          let rhs := s!"SELECT {use}.c FROM {table} {owner} JOIN {dst} y ON {owner}.uuid=y.t_uuid"
          IO.println (String.intercalate "\t" ["fold","1",toString (table == "t" && use == "y").toNat,
            toString (folded table dst use).toNat,lhs,rhs])

#guard check {key := .uniqueKey,shape := .batch}
#guard !check {key := .component}
#guard !check {place := .beforeInner,terminal := false}
#guard check {place := .beforeLeft}
#guard !check {place := .beforeLeft, terminal := false}
#guard !check {captured := true}
#guard !bare (("t",target)::row) "c"

end EngineeringFKPlan
