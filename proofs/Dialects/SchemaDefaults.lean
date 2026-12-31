import MySQLDiagnostics
set_option autoImplicit false

/- The schema stores evidence. Session switches belong to the dialect.
   The base schema (including original FK authority) is preserved separately
   from determinants inferred solely for grouping diagnostics. -/
namespace SchemaDefaults

structure Catalog (I G : Type) where
  indexes : Option I
  generated : Option G
  functions : Option (List String)

structure Dialect where
  mode : Option (List String)
  profileStrict : Bool

def strict (d : Dialect) : Bool :=
  match d.mode with
  | none => d.profileStrict
  | some names => names.contains "ONLY_FULL_GROUP_BY"

theorem session_wins (p : Bool) (xs : List String) :
    strict ⟨some xs,p⟩ = true ↔ "ONLY_FULL_GROUP_BY" ∈ xs := by simp [strict]

theorem unknown_mode (p : Bool) : strict ⟨none,p⟩ = p := rfl

/-- The server can hide routines from a limited user. Failure to enumerate
    loadable functions or stored functions leaves the namespace open. -/
def available (visible : Bool) (stored loaded : Option (List String)) :=
  if visible then do
    let a ← stored
    let b ← loaded
    pure (a ++ b)
  else none

theorem report_iff (bare foreignName visible : Bool)
    (stored loaded : Option (List String)) (name : String) :
    MySQLDiagnostics.missing bare foreignName (available visible stored loaded) name = true ↔
      bare = true ∧ foreignName = true ∧ visible = true ∧
      ∃ a b, stored = some a ∧ loaded = some b ∧ name ∉ a ∧ name ∉ b := by
  rw [MySQLDiagnostics.missing_iff]
  cases visible <;> cases stored <;> cases loaded <;>
    simp [available]

variable {B I G K : Type}

structure Schema (B I G : Type) where
  base : B
  facts : Catalog I G

def diagnosticView (derive : B → I → G → B) (s : Schema B I G) :=
  match s.facts.indexes, s.facts.generated with
  | some i, some g => derive s.base i g
  | _, _ => s.base

theorem incomplete (derive : B → I → G → B) (s : Schema B I G)
    (h : s.facts.indexes = none ∨ s.facts.generated = none) :
    diagnosticView derive s = s.base := by
  rcases h with h|h
  · simp [diagnosticView, h]
  · cases hx : s.facts.indexes <;> simp [diagnosticView, hx, h]

/-- The old explicit-catalog route materializes the two fields in sequence. -/
def legacy (derive : B → I → G → B) (b : B) (c : Catalog I G) : B :=
  ((do
    let i ← c.indexes
    let g ← c.generated
    pure (derive b i g)) : Option B).getD b

theorem sameValidation (derive : B → I → G → B) (b : B) (c : Catalog I G)
    (check : B → Bool → Option (List String) → K) (d : Dialect) :
    check (diagnosticView derive ⟨b,c⟩) (strict d) c.functions =
    check (legacy derive b c) (strict d) c.functions := by
  obtain ⟨i,g,f⟩ := c
  cases i <;> cases g <;> rfl

/-- A complete catalog can change the report but a missing routine must
    never become actionable merely because the connection was restricted. -/
theorem offline (derive : B → I → G → B) (b : B) (p : Bool)
    (check : B → Bool → Option (List String) → K) :
    check (diagnosticView derive ⟨b,⟨none,none,none⟩⟩) (strict ⟨none,p⟩) none =
    check b p none := rfl

/-- Each call starts from the original profile, even after a mode override. -/
def configure (profile : Bool) (session : Option (List String)) : Dialect :=
  ⟨session, profile⟩

theorem isolation (p : Bool) (a b : Option (List String)) :
    strict (configure (configure p a).profileStrict b) = strict (configure p b) := rfl

/-- The planning service sees only the original grants at every proposal.
    The two branches can reach different diagnostic conclusions. -/
def checkPlan (allowed : B → K → Bool) (s : Schema B I G) (plan : List K) :=
  plan.all (allowed s.base)

theorem no_new_authority (allowed : B → K → Bool) (b : B) (c : Catalog I G)
    (plan : List K) :
    checkPlan allowed ⟨b,c⟩ plan = true ↔ ∀ op ∈ plan, allowed b op = true := by
  simp [checkPlan]

/-- A concrete counterexample to sharing the augmented grouping view with
    the lookup planner. Both views have the same declared FK. -/
def grant (keys : List String) (col : String) := keys.contains col
def facts : Catalog (List String) Unit := ⟨some ["uuid"], some (), none⟩
def derived (ks more : List String) (_ : Unit) := ks ++ more
theorem lookup_leak :
    checkPlan grant ⟨[],facts⟩ ["uuid"] = false ∧
    grant (diagnosticView derived ⟨[],facts⟩) "uuid" = true := by decide

#guard !strict ⟨some [],true⟩
#guard strict ⟨none,true⟩
#guard available true (some []) (some []) == some []
#guard available false (some []) (some []) == none
#print axioms report_iff
#print axioms session_wins
#print axioms incomplete
#print axioms sameValidation
#print axioms offline
#print axioms isolation
#print axioms no_new_authority
#print axioms lookup_leak
end SchemaDefaults
