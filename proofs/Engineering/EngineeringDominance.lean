import Std
import Lean.Data.Json

/-! A cut certificate for mandatory checks. The supplied graph includes
    conditional successors, jumps, loops and table-based exception handlers.
    Tests need not visit an edge for the cut to cover it. Vertex numbers and
    the mapping of guard outcomes to Python instructions come from the adapter.
    No Python or SQL expression semantics are assumed here. -/
set_option autoImplicit false
namespace EngineeringDominance

abbrev Edge := Nat × Nat

structure Claim where
  label : String
  start : Nat
  goal : Nat
  required : List Edge
  marked : Array Bool
  route : List Nat
  deriving Lean.FromJson

structure Graph where
  name : String
  size : Nat
  edges : List Edge
  checks : List Claim
  deriving Lean.FromJson

def mark (c : Claim) (i : Nat) := c.marked[i]?.getD false

def separates (g : Graph) (c : Claim) : Bool :=
  mark c c.start && !mark c c.goal &&
  g.edges.all fun e => !mark c e.1 || mark c e.2 || c.required.contains e

inductive Walk (edges : List Edge) : Nat → List Edge → Nat → Prop where
  | nil (i : Nat) : Walk edges i [] i
  | cons {a b z : Nat} {es : List Edge} (step : (a,b) ∈ edges)
      (rest : Walk edges b es z) : Walk edges a ((a,b) :: es) z

theorem crossing (g : Graph) (c : Claim) (cert : separates g c = true)
    {a b : Nat} {es : List Edge} (path : Walk g.edges a es b)
    (left : mark c a = true) (right : mark c b = false) :
    ∃ e ∈ es, e ∈ c.required := by
  simp only [separates,Bool.and_eq_true,List.all_eq_true] at cert
  induction path with
  | nil => simp_all
  | @cons x y z tail step _ ih =>
    cases h : mark c y with
    | false =>
      have cut := cert.2 (x,y) step
      simp [left,h] at cut
      exact ⟨(x,y),by simp,cut⟩
    | true =>
      obtain ⟨e,he,req⟩ := ih h right
      exact ⟨e,List.mem_cons_of_mem _ he,req⟩

def routeOK (edges : List Edge) (goal : Nat) : Nat → List Nat → Bool
  | a, [] => a == goal
  | a, b :: bs => edges.contains (a,b) && routeOK edges goal b bs

theorem realizable (edges : List Edge) (goal a : Nat) (xs : List Nat)
    (ok : routeOK edges goal a xs = true) :
    ∃ es, Walk edges a es goal := by
  induction xs generalizing a with
  | nil =>
    simp [routeOK] at ok
    exact ⟨[],ok ▸ Walk.nil a⟩
  | cons b tail ih =>
    simp [routeOK] at ok
    obtain ⟨es,h⟩ := ih _ ok.2
    exact ⟨(a,b)::es,Walk.cons ok.1 h⟩

def check (g : Graph) (c : Claim) : Bool :=
  decide (c.start < g.size ∧ c.goal < g.size ∧ c.marked.size = g.size) &&
  c.required.all g.edges.contains && separates g c &&
  routeOK g.edges c.goal c.start c.route

/-- Also require a start-to-goal path in the structural graph, so a missing
    commit site or disconnected graph cannot establish a vacuous result. -/
theorem mandatory (g : Graph) (c : Claim) (ok : check g c = true) :
    (∃ es, Walk g.edges c.start es c.goal) ∧
    ∀ es, Walk g.edges c.start es c.goal → ∃ e ∈ es, e ∈ c.required := by
  simp only [check,Bool.and_eq_true] at ok
  refine ⟨realizable _ _ _ _ ok.2,?_⟩
  have cert := ok.1.2
  simp only [separates,Bool.and_eq_true,Bool.not_eq_true'] at cert
  exact fun _ path => crossing g c ok.1.2 path cert.1.1 cert.1.2

theorem directBypass (g : Graph) (c : Claim) (ok : check g c = true)
    (link : (c.start,c.goal) ∈ g.edges) : (c.start,c.goal) ∈ c.required := by
  obtain ⟨e,he,h⟩ := (mandatory g c ok).2 _ (Walk.cons link (Walk.nil c.goal))
  have eq := List.mem_singleton.mp he
  exact eq ▸ h

def exampleCut : Claim := ⟨"gate",0,2,[(1,2)],#[true,true,false],[1,2]⟩
def loop : Graph := ⟨"loop",3,[(0,1),(1,0),(1,2)],[exampleCut]⟩
#guard check loop exampleCut
#guard !check {loop with edges := (0,2)::loop.edges} exampleCut
#guard !check {loop with edges := [(0,1),(1,0)]} exampleCut
#guard !check loop {exampleCut with required := []}

def validate (g : Graph) : Bool :=
  !g.checks.isEmpty &&
  g.edges.all (fun e => e.1 < g.size && e.2 < g.size) &&
  g.checks.all fun c =>
    check g c && !check {g with edges := (c.start,c.goal)::g.edges} c

def checkFile (file : System.FilePath) : IO Unit := do
  let mut count := 0
  for line in ← IO.FS.lines file do
    let .ok g := Lean.Json.parse line >>= Lean.fromJson? (α := Graph)
      | throw (IO.userError "Malformed graph")
    if !validate g then throw (IO.userError s!"Unchecked cut in {g.name}")
    count := count + g.checks.length
  if count == 0 then throw (IO.userError "No cut claims")
  IO.println s!"Checked {count} mandatory cuts and {count} bypass controls"

end EngineeringDominance
