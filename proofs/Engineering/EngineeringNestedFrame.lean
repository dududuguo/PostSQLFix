import PostSQLFix

/-! Conservative extension of the paper's fixed-slot frame to grouped
MySQL projections. One position contains the window specification and
the other contains the unresolved local column. The protected context
retains the surrounding expression, projection, grouping and filter.
This is a syntactic operator contract, not a claim about intended results.
The CTE lift in Contracts.Lift has its own checker and a different shape. -/
set_option autoImplicit false
namespace EngineeringNestedFrame
open PostSQLFix

inductive Window where
  | missing | global | grouped | other | ordered | removed
  deriving DecidableEq, Repr

structure Block where
  window : Window := .missing
  col : String := "t.b"
  inner : String := "COUNT(t.a)"
  outer : String := "SUM"
  slot : String := "t.b"
  aliasName : String := "n"
  add : Nat := 1
  limit : Nat := 10
  deriving DecidableEq, Repr

inductive Edit where
  | window (w : Window) | bind
  deriving DecidableEq, Repr

inductive Site where
  | suffix | column | context
  deriving DecidableEq, Repr

inductive Val where
  | window (w : Window) | column (c : String) | context (q : Block)
  deriving DecidableEq

def erased (q : Block) := {q with window := .missing, col := ""}

def slot (q : Block) : Site → Val
  | .suffix => .window q.window
  | .column => .column q.col
  | .context => .context (erased q)

def enabled (q : Block) : Edit → Bool
  | .window w => q.window == .missing && (w == .global || w == .grouped)
  | .bind => q.col == "t.zz"

def edit (q : Block) : Edit → Block
  | .window w => {q with window := w}
  | .bind => {q with col := "t.b"}

def target : Edit → Site
  | .window _ => .suffix
  | .bind => .column

def slots : Slots Block Edit Site Val where
  read := slot
  applicable q e := enabled q e = true
  allowed _ e p := p = target e
  writes q e p v := p = target e ∧ v = slot (edit q e) p
  post q t e := slot t (target e) = slot (edit q e) (target e)

def recognizes (q t : Block) (e : Edit) : Bool :=
  enabled q e && decide (t = edit q e)

theorem fixedFrame (q t : Block) (e : Edit) (h : recognizes q t e = true) :
    SlotPlan slots q t {e} := by
  obtain ⟨ok, rfl⟩ := (show enabled q e = true ∧ t = edit q e by simpa [recognizes] using h)
  constructor
  · intro op mem
    obtain rfl := Finset.mem_singleton.mp mem
    exact ⟨ok,rfl,fun _ _ assigned => ⟨assigned.1,assigned.2.symm⟩⟩
  · intro p untouched
    have neq : p ≠ target e := fun eq =>
      untouched ⟨e,Finset.mem_singleton_self _,slot (edit q e) p,eq,rfl⟩
    cases e <;> cases p <;> simp_all [slots,target,edit,slot,erased]

theorem protectedSlots (q t : Block) (e : Edit) (h : recognizes q t e = true) :
    erased t = erased q := by
  have safe := (fixedFrame q t e h).2 .context
  have untouched : ¬ Written slots q {e} .context := by
    rintro ⟨op, mem, _, same, _⟩
    cases op <;> cases same
  simpa [slots,slot] using safe untouched

def checked (q t : Block) : Bool :=
  [Edit.bind,.window .global,.window .grouped].any (recognizes q t)

theorem checkedPlan (q t : Block) (h : checked q t = true) :
    ∃ L : Finset Edit, L.Nonempty ∧ SlotPlan slots q t L ∧ erased q = erased t := by
  obtain ⟨e,_,ok⟩ := List.any_eq_true.mp h
  exact ⟨{e},Finset.singleton_nonempty _,fixedFrame q t e ok,(protectedSlots q t e ok).symm⟩

def render (q : Block) : String :=
  let suffix := match q.window with
    | .missing | .removed => ""
    | .global => " OVER ()"
    | .grouped => " OVER (PARTITION BY t.b)"
    | .other => " OVER (PARTITION BY t.a)"
    | .ordered => " OVER (ORDER BY t.b)"
  let value := if q.window == .removed then "0" else q.outer ++ "(" ++ q.inner ++ ")" ++ suffix
  s!"SELECT {q.slot}, {q.add}+{value} AS {q.aliasName}, {q.col} FROM t " ++
    s!"WHERE t.a>0 GROUP BY t.b LIMIT {q.limit}"

def output (accepted : Bool) (t : Block) :=
  if !accepted then "R" else if t.window == .missing || t.col == "t.zz" then "P" else "T"

def cases (q : Block) : List (String × Block) :=
  let good := {q with window := Window.global}
  [("global",good),("group",{q with window := .grouped}),("constant",{q with window := .removed}),
   ("other-key",{q with window := .other}),("order",{q with window := .ordered}),
   ("limit",{good with limit := 1}),("math",{good with add := 2}),("output",{good with aliasName := "m"}),
   ("neighbor",{good with slot := "1"}),("inner",{good with inner := "MIN(t.b)"}),
   ("outer",{good with outer := "MAX"})] ++
    if q.col == "t.zz" then
      [("binding",{q with col := "t.b"}),("binding-plus",{good with col := "t.b"}),
       ("bind-neighbor",{q with col := "t.b",slot := "1"}),
       ("bind-math",{q with col := "t.b",add := 2}),
       ("bind-inner",{q with col := "t.b",inner := "MIN(t.b)"})] else []

/-- Old behavior on this generated domain. A missing binding used to
force a CTE witness, even for a projection containing several columns.
While nesting remained, only arity and non-projection slots were checked. -/
def legacy (q t : Block) :=
  q.limit == t.limit &&
    if q.col == "t.zz" then t.window == .missing && t.col != q.col
    -- PARTITION BY t.a introduces a non-grouped input. Descent already
    -- rejects this one-for-one exchange before dispatching the frame.
    else t.window != .missing && t.window != .other

def dump : IO Unit := do
  for outer in ["SUM","AVG","MIN","MAX"] do
    for col in ["t.b","t.zz"] do
      let q : Block := {outer := outer, col := col}
      for (name,t) in cases q do
        IO.println (String.intercalate "\t" [outer ++ "-" ++ col ++ "-" ++ name,
          output (legacy q t) t, output (checked q t) t, render q, render t])
  for (name,a,b) in [
    ("arithmetic","SELECT 1+SUM(COUNT(t.a)) FROM t","SELECT 0 FROM t"),
    ("neighbor","SELECT MAX(AVG(t.a)), t.b FROM t","SELECT 0,t.b FROM t")] do
    IO.println (String.intercalate "\t" [name,"T","R",a,b])

#guard checked {} {window := .global}
#guard checked {col := "t.zz"} {}
#guard !checked {col := "t.zz"} {window := .global}
#guard !checked {} {window := .removed}
#guard !checked {} {window := .ordered}
#guard !checked {} {window := .grouped,slot := "0"}
#guard !checked {col := "t.zz"} {slot := "0"}

end EngineeringNestedFrame
