import PostSQLFix

/-!
R1/R2 instance, independent of the author's proofs.
The fixed query shape is
  SELECT x, y FROM floors AS f JOIN buildings AS b ON f.building_id = b.id WHERE z > n
where x, y and z stand for column references. Role identifiers are normalized.
The JOIN is fixed and well bound. Only the three variable references are checked.
The sole operator changes the qualifier of all occurrences of one invalid reference.
-/
set_option autoImplicit false
namespace PostSQLFix.Binding

inductive Role where
  | floor | building
  deriving DecidableEq, Repr

structure Ref where
  qualifier : Option Role
  column : String
  deriving DecidableEq, Repr

structure Query where
  first : Ref
  second : Ref
  filterCol : Ref
  threshold : Nat
  deriving DecidableEq, Repr

inductive Site where
  | first | second | filterCol
  deriving DecidableEq, Repr

def atSite (q : Query) : Site → Ref
  | .first => q.first
  | .second => q.second
  | .filterCol => q.filterCol

-- Independent declarative interpretation of the fixed schema.
def Exposes (r : Role) (name : String) : Prop :=
  match r with
  | .floor => name = "id" ∨ name = "building_id" ∨ name = "floor_no"
  | .building => name = "id" ∨ name = "name"

def Resolves (x : Ref) (r : Role) : Prop :=
  (x.qualifier = none ∨ x.qualifier = some r) ∧ Exposes r x.column

def Bound (x : Ref) : Prop := ∃! r, Resolves x r

def Occurs (q : Query) (x : Ref) : Prop := ∃ i, atSite q i = x

-- Computation uses a catalog and counts visible owners.
def columns : Role → List String
  | .floor => ["id", "building_id", "floor_no"]
  | .building => ["id", "name"]

def roles : List Role := [.floor, .building]

def owners (x : Ref) : List Role :=
  roles.filter fun r =>
    (x.qualifier == none || x.qualifier == some r) && (columns r).contains x.column

def refs (q : Query) : List Ref := [q.first, q.second, q.filterCol]

inductive Key where
  | unbound (x : Ref)
  deriving DecidableEq, Repr

def invalid (q : Query) : List Ref :=
  (refs q).filter fun x => (owners x).length != 1

def violations (q : Query) : Finset Key :=
  ((invalid q).map Key.unbound).toFinset

structure Edit where
  source : Ref
  owner : Role
  deriving DecidableEq, Repr

def target (e : Edit) : Ref := ⟨some e.owner, e.source.column⟩

def choices (q : Query) : List Edit :=
  (invalid q).flatMap fun x =>
    (roles.filter fun r => (columns r).contains x.column).map fun r => ⟨x, r⟩

def rebind (e : Edit) (x : Ref) : Ref := if x = e.source then target e else x

def applyEdit (q : Query) (e : Edit) : Query :=
  ⟨rebind e q.first, rebind e q.second, rebind e q.filterCol, q.threshold⟩

def plans (q : Query) : List (Finset Edit) := (choices q).map fun e => {e}

-- Hint may only change enumeration order. The checker compares the whole query.
def environment : Env Query Key Edit Bool where
  analyze q := some (violations q)
  candidateOps q := (choices q).toFinset
  enumerate q _ reverse := if reverse then (plans q).reverse else plans q
  planCheck q t L := (choices q).any fun e => L == {e} && applyEdit q e == t

-- The relation uses scope, resolution and positions, without calling the checker.
def Applicable (q : Query) (e : Edit) : Prop :=
  Occurs q e.source ∧ ¬ Bound e.source ∧ Exposes e.owner e.source.column

def LocalPost (q t : Query) (e : Edit) : Prop :=
  ∀ i, atSite q i = e.source →
    atSite t i = target e ∧ Bound (atSite t i)

def PlanRel (q t : Query) (L : Finset Edit) : Prop :=
  ∃ e, L = {e} ∧ Applicable q e ∧ LocalPost q t e ∧
    (∀ i, atSite q i ≠ e.source → atSite t i = atSite q i) ∧
    t.threshold = q.threshold

def specification : Spec Query Key Edit Site where
  obligation _ _ := True  -- all three sites are mandatory for every query
  holds q i := Bound (atSite q i)
  key q i := .unbound (atSite q i)
  planRel := PlanRel

inductive Pos where
  | ref (i : Site) | threshold
  deriving DecidableEq, Repr

inductive Value where
  | ref (x : Ref) | literal (n : Nat)
  deriving DecidableEq, Repr

def read (q : Query) : Pos → Value
  | .ref i => .ref (atSite q i)
  | .threshold => .literal q.threshold

def slots : Slots Query Edit Pos Value where
  read := read
  allowed q e p := ∃ i, p = .ref i ∧ atSite q i = e.source ∧ ¬ Bound (atSite q i)
  writes q e p v := ∃ i, p = .ref i ∧ atSite q i = e.source ∧ v = .ref (target e)
  applicable := Applicable
  post := LocalPost

-- Multiple sites with the same unresolved request count as one semantic fault.
def faults : FaultDomain Query Key Ref where
  present q x := Occurs q x ∧ ¬ Bound x
  identity := Key.unbound

def original : Query :=
  ⟨⟨some .floor, "name"⟩, ⟨some .floor, "id"⟩, ⟨some .floor, "id"⟩, 1⟩

def repaired : Query := {original with first := ⟨some .building, "name"⟩}
def overreach : Query := {repaired with threshold := 2}

-- Concrete proof targets. None of these declarations asserts a proof.
def R1 : Prop := ∀ x, (owners x).length = 1 ↔ Bound x
def Detection : Prop :=
  ∀ q x, Key.unbound x ∈ violations q ↔ Occurs q x ∧ ¬ Bound x
def Candidates : Prop := ∀ q e, e ∈ choices q ↔ Applicable q e
def R2 : Prop := ∀ q e, Applicable q e →
  PlanRel q (applyEdit q e) {e} ∧
  violations (applyEdit q e) = (violations q).erase (.unbound e.source)
def Frame : Prop := ∀ q t L, PlanRel q t L → SlotPlan slots q t L
def ReadExt : Prop := ∀ q t, (∀ p, read q p = read t p) → q = t
def ExamplePair : Prop :=
  WitnessPair environment specification slots original repaired overreach false .threshold

def LocalTargets : Prop :=
  R1 ∧ Detection ∧ Candidates ∧ R2 ∧ Frame ∧ ReadExt ∧ ExamplePair ∧
  A1 environment specification ∧ P2 environment specification ∧
  SearchComplete environment specification ∧ IdentityAdequate environment faults

def Fragment : Prop := FragmentTargets environment specification slots
def Paper : Prop := PaperTargets environment specification faults slots

/-- Public consequence: no A1 or P2 hypotheses remain in this statement. -/
def CleanBindings : Prop :=
  ∀ (K : Nat) (q : Query) (P : Proposer Query Key Edit Bool) z,
    run environment K q P = some z → z.tag = .clean →
    ∀ i, Bound (atSite z.last.state.q i)

def Acceptance : Prop := LocalTargets ∧ Paper ∧ CleanBindings

end PostSQLFix.Binding
