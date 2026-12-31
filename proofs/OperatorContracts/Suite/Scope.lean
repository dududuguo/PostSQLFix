import Lean
import PostSQLFix
set_option autoImplicit false
namespace Suite
open Lean

/- Names have already been normalized under the session's comparison mode.
   A binding's identity includes its physical/derived origin AND its role.
   A lexical level is ordered after ON-prefix and LATERAL visibility filtering. -/
structure Ref where
  role : String
  col : String
  deriving Repr, DecidableEq, FromJson, ToJson
structure Source where
  role : String
  cols : List String
  origin : String
  deriving Repr, DecidableEq, FromJson, ToJson
abbrev Level := List Source
abbrev Chain := List Level
def provides (s : Source) (r : Ref) : Bool :=
  (r.role == "" || s.role == r.role) && s.cols.contains r.col
def names (ss : Level) (r : Ref) : Bool :=
  ss.any fun s => if r.role == "" then s.cols.contains r.col else s.role == r.role

inductive Result where
  | absent
  | hidden (depth : Nat)
  | ambiguous (depth : Nat)
  | found (depth : Nat) (s : Source)
  deriving DecidableEq, Repr

def atLevel (ss : Level) (r : Ref) (d : Nat) : Result :=
  match ss.filter (fun s => provides s r) with
  | [] => .hidden d
  | [s] => .found d s
  | _ => .ambiguous d

def search (r : Ref) (d : Nat) : Chain → Result
  | [] => .absent
  | ss::rest => if names ss r then atLevel ss r d else search r (d+1) rest
def resolve (cs : Chain) (r : Ref) := search r 0 cs

def Exposes (s : Source) (r : Ref) : Prop :=
  (r.role = "" ∨ s.role = r.role) ∧ r.col ∈ s.cols
def Claims (ss : Level) (r : Ref) : Prop :=
  ∃ s ∈ ss, (r.role = "" ∧ r.col ∈ s.cols) ∨ (r.role ≠ "" ∧ s.role = r.role)
def Nearest (cs : Chain) (r : Ref) (d : Nat) (ss : Level) : Prop :=
  cs[d]? = some ss ∧ Claims ss r ∧ ∀ inner ∈ cs.take d, ¬ Claims inner r
def UniqueAt (ss : Level) (r : Ref) (s : Source) : Prop :=
  s ∈ ss ∧ Exposes s r ∧ ∀ t ∈ ss, Exposes t r → t = s

def common (ss : Level) (cols : List String) : Level :=
  ss.filter fun s => cols.all s.cols.contains
def choose (ss : Level) (cols : List String) : Option Source :=
  if cols.isEmpty then none else match common ss cols with
  | [s] => some s
  | _ => none
def Covers (s : Source) (cols : List String) := ∀ c ∈ cols, c ∈ s.cols

/-- A new role must not change any previously resolved read, including an
    unqualified correlated reference captured by the new inner source. -/
def extend (s : Source) : Chain → Chain
  | [] => [[s]]
  | ss::rest => (s::ss)::rest
def captureFree (cs : Chain) (s : Source) (reads : List Ref) : Bool :=
  reads.all fun r => match resolve cs r with
  | .found d a => resolve (extend s cs) r == .found d a
  | _ => true

structure ScopeTargets : Prop where
  exposure : ∀ s r, provides s r = true ↔ Exposes s r
  claims : ∀ ss r, names ss r = true ↔ Claims ss r
  exact : ∀ cs r d s, (∀ l ∈ cs, l.Nodup) →
    (resolve cs r = .found d s ↔ ∃ l, Nearest cs r d l ∧ UniqueAt l r s)
  absent : ∀ cs r, resolve cs r = .absent ↔ ∀ l ∈ cs, ¬ Claims l r
  shadow : ∀ l cs r, Claims l r → resolve (l::cs) r = atLevel l r 0
  missingField : ∀ l cs r, Claims l r → (∀ s ∈ l, ¬ Exposes s r) →
    resolve (l::cs) r = .hidden 0
  noOuterFallback : ∀ l cs r d s, Claims l r → resolve (l::cs) r = .found d s → d = 0
  irrelevantTail : ∀ cs r d s tail, resolve cs r = .found d s →
    resolve (cs ++ tail) r = .found d s
  prefilter : ∀ l cs r d s, ¬ Claims l r →
    (resolve (l::cs) r = .found (d+1) s ↔ resolve cs r = .found d s)
  capture : ∀ cs s rs, captureFree cs s rs = true ↔
    ∀ r ∈ rs, ∀ d a, resolve cs r = .found d a → resolve (extend s cs) r = .found d a
  captureWitness : ∀ l cs r d a s, ¬ Claims l r → Exposes s r →
    resolve (l::cs) r = .found (d+1) a → captureFree (l::cs) s [r] = false
  candidates : ∀ l cols s, s ∈ common l cols ↔ s ∈ l ∧ Covers s cols
  uniqueOwner : ∀ l cols s, l.Nodup → (choose l cols = some s ↔
    cols ≠ [] ∧ s ∈ l ∧ Covers s cols ∧ ∀ t ∈ l, Covers t cols → t = s)
  narrowing : ∀ l cols extra s, s ∈ common l (cols ++ extra) → s ∈ common l cols
  stability : ∀ l cols extra s, choose l cols = some s → Covers s extra →
    choose l (cols ++ extra) = some s
  order : ∀ l a b, a.Perm b → choose l a = choose l b
  noGuess : ∀ l cols x y, x ∈ common l cols → y ∈ common l cols → x ≠ y →
    choose l cols = none

end Suite
