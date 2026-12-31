import Std

/-!
Projection of MySQL 8 recursive UNION checks in bindings.scope_sources and
mysql_exports._inputs / _projection / inspect_exports. This fixture contains
one left-associated CTE q. The leftmost SELECT is a nonrecursive anchor
of width two, with either q(a,b) or two explicitly named anchor columns.
Only direct self references are modeled. Every recursive SELECT has
WHERE FALSE. No claim is made about the termination of SQL recursion.

The old code could read a not-yet-visited producer when expanding a star.
The reference semantics supplies the established anchor interface at each
self reference, without unrolling any SQL branch. It also checks anchor
order, reference multiplicity and UNION mode order independently.
-/
set_option autoImplicit false
namespace EngineeringRecursiveUnion

inductive Body where
  | seed (n : Nat)
  | step (n : Nat)
  | short
  | wide
  | star (extra : Bool)
  | aliasStar (extra : Bool)
  | bareStar
  | twice
  deriving DecidableEq, Repr

structure Arm where
  body : Body
  distinct : Bool := false
  deriving DecidableEq, Repr

def Body.refs : Body → Nat
  | .seed _ => 0
  | .twice => 2
  | _ => 1

def recursive (a : Arm) := a.body.refs != 0

/-- Projected slots before applying the CTE header. A qualified wildcard,
an alias-qualified wildcard, and a bare wildcard all read the sole input
in the modeled single-reference branches. Each ordinary item has width 1. -/
def raw (self : Option Nat) : Body → Option Nat
  | .short => some 1
  | .wide => some 3
  | .star extra | .aliasStar extra => self.map (· + extra.toNat)
  | .bareStar => self
  | _ => some 2

def mismatch (anchor : Nat) (input : Option Nat) (a : Arm) : Bool :=
  match raw input a.body with
  | none => false
  | some w => w != anchor

/-- SQLGlot resolves q to the outermost UNION's left operand. With
postorder traversal its output is present in the cache only for the
last right operand. For earlier arms, _inputs returned UNKNOWN. The
comparison against the left width was then skipped. -/
def legacyArity (anchor : Nat) : List Arm → Bool
  | [] => false
  | a :: rest =>
    let cached := if rest.isEmpty then some anchor else none
    mismatch anchor cached a || legacyArity anchor rest

/-- The leftmost anchor fixes the output width of every UNION prefix. -/
def arity (anchor : Nat) (xs : List Arm) : Bool :=
  xs.any (mismatch anchor (some anchor))

def misplaced (first later : Arm → Bool) : List Arm → Bool
  | [] => false
  | a :: rest =>
    (first a && rest.any later) || misplaced first later rest

def lateSeed := misplaced recursive (fun a => !recursive a)
def repeated (xs : List Arm) := xs.any (fun a => a.body.refs > 1)
def mixed := misplaced (fun a => recursive a && a.distinct)
  (fun a => recursive a && !a.distinct)

/-- Mask bits 1, 2, 4 and 8 denote MySQL 1222, 3574, 3577 and 1235,
respectively. All dump cases have at most one class of defect. -/
def legacy (xs : List Arm) := (legacyArity 2 xs).toNat
def reference (xs : List Arm) :=
  (arity 2 xs).toNat + 2 * (lateSeed xs).toNat +
  4 * (repeated xs).toNat + 8 * (mixed xs).toNat

/-- The observer knows every non-wildcard width independently of the
recursive producer. Only an interior wildcard can escape the old test. -/
def needsSource : Body → Bool
  | .star _ | .aliasStar _ | .bareStar => true
  | _ => false

def hidden (n : Nat) : List Arm → Bool
  | [] => false
  | a :: rest =>
    (!rest.isEmpty && needsSource a.body && mismatch n (some n) a) || hidden n rest

theorem arity_difference (n : Nat) (xs : List Arm) :
    arity n xs = (legacyArity n xs || hidden n xs) := by
  unfold arity
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    rw [List.any_cons, ih, legacyArity, hidden]
    cases a with
    | mk b mode =>
      cases rest with
      | nil => simp [Bool.or_assoc]
      | cons y ys =>
        cases b <;> simp [needsSource, mismatch, raw, Bool.or_comm, Bool.or_assoc]

theorem arity_exact (n : Nat) (xs : List Arm) :
    arity n xs = false ↔ ∀ a ∈ xs, raw (some n) a.body = some n := by
  simp only [arity, List.any_eq_false]
  apply forall_congr'
  intro a
  apply forall_congr'
  intro _
  have h : ∃ w, raw (some n) a.body = some w := by
    cases a.body <;> simp [raw]
  obtain ⟨w, hw⟩ := h
  simp [mismatch, hw]

/-- Structural precedence depends only on the order of SQL branches. -/
inductive Earlier (x y : Arm) : List Arm → Prop
  | here {tail} : y ∈ tail → Earlier x y (x :: tail)
  | skip {a tail} : Earlier x y tail → Earlier x y (a :: tail)

theorem misplaced_exact (f g : Arm → Bool) (xs : List Arm) :
    misplaced f g xs = true ↔ ∃ x y, Earlier x y xs ∧ f x = true ∧ g y = true := by
  induction xs with
  | nil =>
    constructor
    · simp [misplaced]
    · rintro ⟨_,_,h,_⟩
      cases h
  | cons a rest ih =>
    rw [misplaced, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true, ih]
    constructor
    · rintro (⟨hf,y,hy,hg⟩ | ⟨x,y,hxy,hf,hg⟩)
      · exact ⟨a,y,.here hy,hf,hg⟩
      · exact ⟨x,y,.skip hxy,hf,hg⟩
    · rintro ⟨x,y,hxy,hf,hg⟩
      cases hxy with
      | here hy => exact .inl ⟨hf,y,hy,hg⟩
      | skip prior => exact .inr ⟨x,y,prior,hf,hg⟩

def Legal (xs : List Arm) : Prop :=
  (∀ a ∈ xs, raw (some 2) a.body = some 2) ∧
  (∀ a ∈ xs, a.body.refs ≤ 1) ∧
  ∀ x y, Earlier x y xs → recursive x = true →
    recursive y = true ∧ (x.distinct = true → y.distinct = true)

private theorem zero_iff (xs : List Arm) : reference xs = 0 ↔
    arity 2 xs = false ∧ repeated xs = false ∧
    lateSeed xs = false ∧ mixed xs = false := by
  unfold reference
  cases arity 2 xs <;> cases repeated xs <;> cases lateSeed xs <;> cases mixed xs <;> decide

theorem reference_exact (xs : List Arm) :
    reference xs = 0 ↔ Legal xs := by
  rw [zero_iff, arity_exact]
  have rep : repeated xs = false ↔ ∀ a ∈ xs, a.body.refs ≤ 1 := by
    simp [repeated, List.any_eq_false]
  rw [rep]
  unfold Legal lateSeed mixed
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · rintro ⟨seed,mode⟩ x y prior hx
    have hy : recursive y = true := by
      apply Classical.byContradiction
      intro bad
      have f := (misplaced_exact recursive (fun a => !recursive a) xs).mpr
        ⟨x,y,prior,hx,by simp [bad]⟩
      simp [seed] at f
    refine ⟨hy,fun hd => ?_⟩
    apply Classical.byContradiction
    intro bad
    have f := (misplaced_exact (fun a => recursive a && a.distinct)
      (fun a => recursive a && !a.distinct) xs).mpr
      ⟨x,y,prior,by simp [hx,hd],by simp [hy,bad]⟩
    simp [mode] at f
  · intro h
    constructor
    · apply Bool.eq_false_iff.mpr
      intro failure
      obtain ⟨x,y,hxy,hx,hy⟩ := (misplaced_exact _ _ _).mp failure
      simp [(h x y hxy hx).1] at hy
    · apply Bool.eq_false_iff.mpr
      intro failure
      obtain ⟨x,y,hxy,hx,hy⟩ := (misplaced_exact _ _ _).mp failure
      obtain ⟨hr,hd⟩ := Bool.and_eq_true_iff.mp hx
      simp [(h x y hxy hr).2 hd] at hy

def Body.sql : Body → String
  | .seed n => s!"SELECT {n},{n}"
  | .step n => s!"SELECT q.a+{n},q.b FROM q WHERE FALSE"
  | .short => "SELECT q.a FROM q WHERE FALSE"
  | .wide => "SELECT q.a,q.b,3 FROM q WHERE FALSE"
  | .star extra => "SELECT q.*" ++ (if extra then ",3" else "") ++ " FROM q WHERE FALSE"
  | .aliasStar extra => "SELECT x.*" ++ (if extra then ",3" else "") ++ " FROM q AS x WHERE FALSE"
  | .bareStar => "SELECT * FROM q WHERE FALSE"
  | .twice => "SELECT q.a+1,q.b FROM q JOIN q AS q2 ON q.a=q2.a WHERE FALSE"

def Arm.sql (a : Arm) :=
  (if a.distinct then " UNION DISTINCT " else " UNION ALL ") ++ a.body.sql

def sql (header : Bool) (arms : List Arm) :=
  (if header then "WITH RECURSIVE q(a,b) AS (SELECT 1,1"
   else "WITH RECURSIVE q AS (SELECT 1 AS a,1 AS b") ++
  String.join (arms.map Arm.sql) ++ ") SELECT * FROM q"

def allRows (b : Body) : Arm := ⟨b,false⟩
def uniqueRows (b : Body) : Arm := ⟨b,true⟩
private def s := allRows (.step 1)
private def t := allRows (.step 2)
private def seed := allRows (.seed 2)
private def d := uniqueRows (.step 1)

def widths : List (String × List Arm) :=
  [("qualified",.star true),("alias",.aliasStar true),("same",.star false),
   ("same-alias",.aliasStar false),("bare",.bareStar),("wide",.wide),("short",.short)].flatMap
    fun (label,(b : Body)) =>
      let a := allRows b
      [(label ++ "-only",[a]),(label ++ "-first",[a,t]),
       (label ++ "-last",[s,a]),(label ++ "-four",[s,a,t]),
       (label ++ "-five",[seed,s,a,t]),(label ++ "-multi",[seed,a,t,a])]

def boundaries : List (String × List Arm) :=
  [("two-seeds",[seed,s]),("three-seeds",[seed,allRows (.seed 3),t]),
   ("late",[s,seed]),("middle",[s,seed,t]),("late-four",[seed,s,t,seed]),
   ("double-first",[allRows .twice,t]),("double-last",[s,allRows .twice]),
   ("double-only",[allRows .twice]),("multi-valid",[s,t,s,t]),
   ("all-distinct",[d,uniqueRows (.step 2)]),
   ("last-distinct",[s,uniqueRows (.step 2)]),
   ("bad-mix",[d,t]),("late-mix",[s,d,t]),("multi-mix",[seed,s,d,t])]

def corpus := [true,false].flatMap fun header =>
  (widths ++ boundaries).map fun (label,xs) =>
    ((if header then "declared-" else "inferred-") ++ label,
      legacy xs, reference xs, sql header xs)

def dump : IO Unit := do
  for (label,old,new,statement) in corpus do
    IO.println s!"{label}\t{old}\t{new}\t{statement}"

theorem middle_counterexample :
    let wide := allRows (.star true)
    legacy [wide,t] = 0 ∧ legacy [t,wide] = 1 ∧
    reference [wide,t] = 1 ∧ reference [t,wide] = 1 := by decide

#guard reference [seed,s,t] == 0
#guard reference [s,t,seed] == 2
#guard reference [s,allRows .twice] == 4
#guard reference [s,d,t] == 8
#guard reference [s,t,d] == 0
#guard reference [s,allRows (.aliasStar true),t] == 1
#guard corpus.length == 112

end EngineeringRecursiveUnion
