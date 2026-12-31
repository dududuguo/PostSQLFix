import Std
import Lean.Data.Json

/-!
Deterministic replay of per-function Python control observations.
A node is indexed by its program counter. Its edge labels stand for
observations supplied by the instrumented Python evaluator. This file
checks that the labels form a path in the supplied graph. It does not
establish that the graph faithfully compiles Python or that event labels
agree with the semantics of the branch predicates.
-/
set_option autoImplicit false
namespace EngineeringControl

structure Node where
  edges : List (Nat × Nat) -- (observed label, successor pc)
  deriving Repr, DecidableEq

abbrev Program := Array Node

/-- A label cannot have two different destinations within a single node.
Identical copies of an edge have no effect. Even unreachable edges are checked. -/
def wellFormed (p : Program) : Bool :=
  p.all fun node => node.edges.all fun e =>
    decide (e.2 < p.size) && node.edges.lookup e.1 == some e.2

def step (p : Program) (pc label : Nat) : Option Nat := do
  let node ← p[pc]?
  let dst ← node.edges.lookup label
  if dst < p.size then some dst else none

/-- Empty paths do not access a node. The public acceptance checks also
require that both endpoints are actual nodes, even for an empty path. -/
def replay (p : Program) (start : Nat) (events : List Nat) : Option Nat :=
  match events with
  | [] => some start
  | e :: es => (step p start e).bind (fun next => replay p next es)

def ready (p : Program) (start terminal : Nat) : Bool :=
  wellFormed p && decide (start < p.size) && decide (terminal < p.size)

def accepts (p : Program) (start terminal : Nat) (events : List Nat) : Bool :=
  ready p start terminal && replay p start events == some terminal

/-- Check graph and endpoints once, including for an empty test set. -/
def acceptsAll (p : Program) (start terminal : Nat) (traces : List (List Nat)) : Bool :=
  ready p start terminal && traces.all (fun es => replay p start es == some terminal)

/-- Independent path semantics based on edge membership, without lookup. -/
def Edge (p : Program) (pc label dst : Nat) : Prop :=
  ∃ n, p[pc]? = some n ∧ (label,dst) ∈ n.edges

inductive Path (p : Program) : Nat → List Nat → Nat → Prop
  | nil (pc : Nat) : Path p pc [] pc
  | cons {pc label mid es terminal} : Edge p pc label mid → Path p mid es terminal →
      Path p pc (label :: es) terminal

theorem declared {p : Program} (wf : wellFormed p = true)
    {pc label dst : Nat} (edge : Edge p pc label dst) :
    dst < p.size ∧ step p pc label = some dst := by
  obtain ⟨n,h,mem⟩ := edge
  obtain ⟨bound,eq⟩ := Array.getElem?_eq_some_iff.mp h
  have nh := Array.all_eq_true.mp wf pc bound
  rw [eq] at nh
  have info := List.all_eq_true.mp nh (label,dst) mem
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at info
  exact ⟨info.1, by simp [step,h,info.2,info.1]⟩

theorem deterministic {p : Program} (wf : wellFormed p = true)
    {pc label a b : Nat} (ha : Edge p pc label a) (hb : Edge p pc label b) :
    a = b := by
  exact Option.some.inj ((declared wf ha).2.symm.trans (declared wf hb).2)

theorem conflict {p : Program} {pc label a b : Nat}
    (ha : Edge p pc label a) (hb : Edge p pc label b) (diff : a ≠ b) :
    wellFormed p = false := by
  cases h : wellFormed p with
  | false => rfl
  | true => exact False.elim (diff (deterministic h ha hb))

theorem edgeOfStep {p : Program} {pc label dst : Nat} (h : step p pc label = some dst) :
    Edge p pc label dst := by
  cases a : p[pc]? with
  | none => simp [step,a] at h
  | some node =>
    cases b : node.edges.lookup label with
    | none => simp [step,a,b] at h
    | some v =>
      by_cases hv : v < p.size
      · simp [step,a,b,hv] at h
        subst v
        obtain ⟨l,r,split,_⟩ := List.lookup_eq_some_iff.mp b
        exact ⟨node,a,by simp [split]⟩
      · simp [step,a,b,hv] at h

theorem pathOfReplay (p : Program) (start terminal : Nat) (events : List Nat)
    (h : replay p start events = some terminal) : Path p start events terminal := by
  induction events generalizing start with
  | nil =>
    simp [replay] at h
    exact h ▸ Path.nil start
  | cons e es ih =>
    cases he : step p start e with
    | none => simp [replay,he] at h
    | some mid =>
      simp [replay,he] at h
      exact Path.cons (edgeOfStep he) (ih mid h)

theorem replayOfPath {p : Program} (wf : wellFormed p = true)
    {start terminal : Nat} {events : List Nat} (h : Path p start events terminal) :
    replay p start events = some terminal := by
  induction h with
  | nil => rfl
  | cons edge _ ih => simp [replay,(declared wf edge).2,ih]

theorem acceptsIff (p : Program) (start terminal : Nat) (events : List Nat) :
    accepts p start terminal events = true ↔
    wellFormed p = true ∧ start < p.size ∧ terminal < p.size ∧ Path p start events terminal := by
  simp only [accepts,ready,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]
  constructor
  · rintro ⟨⟨⟨wf,s⟩,t⟩,h⟩
    exact ⟨wf,s,t,pathOfReplay p start terminal events h⟩
  · rintro ⟨wf,s,t,h⟩
    exact ⟨⟨⟨wf,s⟩,t⟩,replayOfPath wf h⟩

theorem replayAppend (p : Program) (start : Nat) (xs ys : List Nat) :
    replay p start (xs ++ ys) = (replay p start xs).bind (fun mid => replay p mid ys) := by
  induction xs generalizing start with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append,replay]
    cases step p start x <;> simp [ih]

theorem badBranch (p : Program) (start : Nat) (xs : List Nat) (mid label : Nat)
    (arrive : replay p start xs = some mid) (absent : ¬ ∃ dst, Edge p mid label dst)
    (ys : List Nat) : replay p start (xs ++ label :: ys) = none := by
  rw [replayAppend,arrive]
  have noStep : step p mid label = none := by
    cases h : step p mid label with
    | none => rfl
    | some dst => exact False.elim (absent ⟨dst,edgeOfStep h⟩)
  simp [replay,noStep]

theorem acceptsAllIff (p : Program) (start terminal : Nat) (traces : List (List Nat)) :
    acceptsAll p start terminal traces = true ↔
    ready p start terminal = true ∧ ∀ es ∈ traces, accepts p start terminal es = true := by
  simp only [acceptsAll,accepts,Bool.and_eq_true,List.all_eq_true]
  constructor
  · rintro ⟨r,h⟩
    exact ⟨r,fun es m => ⟨r,h es m⟩⟩
  · rintro ⟨r,h⟩
    exact ⟨r,fun es m => (h es m).2⟩

theorem batchEquiv (p : Program) (start terminal : Nat)
    (r : ready p start terminal = true) (traces : List (List Nat)) :
    acceptsAll p start terminal traces = traces.all (accepts p start terminal) := by
  change acceptsAll p start terminal traces =
    traces.all (fun es => accepts p start terminal es)
  simp [acceptsAll,accepts,r]

def loop : Program := #[⟨[(0,1),(1,2)]⟩,⟨[(2,0)]⟩,⟨[]⟩]
#guard acceptsAll loop 0 2 [[1],[0,2,1],[0,2,0,2,1]]
#guard !(acceptsAll loop 0 2 [[1],[0,1,2]])
#guard !(accepts loop 0 2 [1,0])
#guard !(accepts loop 0 2 [0,2])
#guard accepts loop 0 0 []
#guard replay loop 0 [0,2,1] == some 2
#guard replay loop 3 [0] == none
#guard replay loop 0 [0,1] == none
#guard !(accepts loop 3 3 [])
#guard !(wellFormed #[⟨[(0,1),(0,0)]⟩,⟨[]⟩])
#guard !(wellFormed #[⟨[(1,1)]⟩])
#guard !(acceptsAll #[] 0 0 [])
#guard wellFormed #[⟨[(0,0),(0,0)]⟩]

/-- Each graph is compiled before running the tests. The entry and exit
of each activation are explicit, including suspension and resumption. -/
structure Wire where
  name : String
  nodes : Array (List (Nat × Nat))
  traces : List (List Nat)
  deriving Lean.FromJson

def Wire.graph (w : Wire) : Program := w.nodes.map Node.mk
def Wire.ok (w : Wire) := acceptsAll w.graph 0 1 w.traces

theorem observedPath (w : Wire) (ok : w.ok = true)
    (es : List Nat) (obs : es ∈ w.traces) : Path w.graph 0 es 1 := by
  have pair := (acceptsAllIff _ _ _ _).mp ok
  exact ((acceptsIff _ _ _ _).mp (pair.2 es obs)).2.2.2

def checkFile (path : System.FilePath) : IO Unit := do
  let rows ← IO.FS.lines path
  let mut total := 0
  for row in rows do
    let w : Wire ← IO.ofExcept (Lean.Json.parse row >>= Lean.fromJson?)
    if !w.ok then throw (IO.userError ("Invalid control trace in " ++ w.name))
    total := total + w.traces.length
  if rows.isEmpty || total == 0 then throw (IO.userError "Missing control traces")
  IO.println s!"Checked {rows.size} graphs and {total} unique traces"

end EngineeringControl
