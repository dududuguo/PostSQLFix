import Std
namespace WindowTotals

/- The reference is a row report with whole-input reductions. It does not
   assign a meaning to a MySQL query that fails to compile. The operator is
   unavailable unless a fresh 1140 selects exactly one ungrouped row report.
   Scalars and existing analytic outputs are opaque to the transformation. -/

structure Receipt where
  database : String
  role : String
  field : String
  ordinal : Nat
  detail : String
  deriving DecidableEq

structure Site where
  block : List Nat
  position : Nat
  role : String
  field : String
  rowWindow : Bool
  grouped : Bool
  having : Bool
  distinct : Bool
  localReads : Bool
  supported : Bool
  count : Nat
  deriving DecidableEq

def identifies (d : Receipt) (s : Site) : Bool :=
  s.position + 1 == d.ordinal && s.role == d.role && s.field == d.field

def eligible (s : Site) : Bool :=
  s.rowWindow && !s.grouped && !s.having && !s.distinct && s.localReads && s.supported &&
  s.count > 0

-- Disambiguate *before* testing support. An unsupported matching site in a
-- second block must not turn an ambiguous receipt into a unique one.
def grant (clean : Bool) (old current : Receipt) (sites : List Site) : Option Site :=
  if clean && old == current then
    match sites.filter (identifies current) with
    | [s] => if eligible s then some s else none
    | _ => none
  else none

theorem exactGrant (clean : Bool) (old current : Receipt) (sites : List Site) (s : Site) :
    grant clean old current sites = some s ↔
    clean = true ∧ old = current ∧ sites.filter (identifies current) = [s] ∧ eligible s = true := by
  unfold grant
  split
  · rename_i ok
    obtain ⟨a,b⟩ : clean = true ∧ old = current := by simpa using ok
    subst old
    cases sites.filter (identifies current) with
    | nil => simp
    | cons y ys =>
      cases ys with
      | nil =>
        by_cases h : eligible y = true
        · simp [a,h]
          intro hy
          exact hy ▸ h
        · simp [a,h]
          intro hy
          subst s
          simpa using h
      | cons => simp
  · rename_i no
    simp at no
    simp only [reduceCtorEq, false_iff]
    exact fun h => no h.1 h.2.1

theorem onlyOne {clean : Bool} {old current : Receipt} {sites : List Site} {s : Site}
    (ok : grant clean old current sites = some s) :
    s ∈ sites ∧ s.position + 1 = current.ordinal ∧ s.role = current.role ∧ s.field = current.field := by
  have xs := ((exactGrant clean old current sites s).mp ok).2.2.1
  have hit : s ∈ sites.filter (identifies current) := by simp [xs]
  obtain ⟨member, facts⟩ := List.mem_filter.mp hit
  simp [identifies] at facts
  exact ⟨member, facts.1.1, facts.1.2, facts.2⟩

theorem noStaticOverride (a b : Receipt) (xs : List Site) :
    grant false a b xs = none := rfl

theorem noStale {a b : Receipt} (ne : a ≠ b) (xs : List Site) :
    grant true a b xs = none := by simp [grant,ne]

theorem noAmbiguity (a : Receipt) (xs : List Site)
    (amb : 2 ≤ (xs.filter (identifies a)).length) : grant true a a xs = none := by
  simp only [grant,beq_self_eq_true,Bool.and_self,if_true]
  cases h : xs.filter (identifies a) with
  | nil => rfl
  | cons x tail =>
    cases tail with
    | nil => simp [h] at amb
    | cons => rfl

theorem noGrouping {s : Site} (ok : eligible s = true) :
    s.rowWindow = true ∧ s.grouped = false ∧ s.having = false ∧ s.distinct = false ∧
    s.localReads = true ∧ s.supported = true ∧ 0 < s.count := by
  simpa [eligible, and_assoc] using ok

inductive Expr (K : Type) where
  | read (k : K)
  | analytic (k : K)
  | reduce (k : K)
  | global (k : K)
  | scalar (op : K) (a b : Expr K)
  deriving DecidableEq

variable {K R V : Type}

structure Eval (K R V : Type) where
  read : R → K → V
  analytic : List R → Nat → K → V
  reduce : List R → K → V
  scalar : K → V → V → V

def lower : Expr K → Expr K
  | .reduce k => .global k
  | .scalar f a b => .scalar f (lower a) (lower b)
  | t => t

def run (db : Eval K R V) (xs : List R) (r : R × Nat) : Expr K → V
  | .read k => db.read r.1 k
  | .analytic k => db.analytic xs r.2 k
  | .reduce k => db.reduce xs k
  | .global k => db.reduce xs k
  | .scalar f a b => db.scalar f (run db xs r a) (run db xs r b)

theorem stable (e : Expr K) : lower (lower e) = lower e := by
  induction e <;> simp_all [lower]

theorem unchanged (db : Eval K R V) (xs : List R) (r : R × Nat) (e : Expr K) :
    run db xs r (lower e) = run db xs r e := by
  induction e <;> simp_all [run,lower]

def report (db : Eval K R V) (xs : List R) (out : List (Expr K)) :=
  xs.zipIdx.map fun r => out.map (run db xs r)

theorem reportRows (db : Eval K R V) (xs : List R) (out : List (Expr K)) :
    report db xs (out.map lower) = report db xs out := by
  simp [report, List.map_map, Function.comp_def, unchanged]

theorem noCollapse (db : Eval K R V) (xs : List R) (out : List (Expr K)) :
    (report db xs (out.map lower)).length = xs.length := by simp [report]

theorem empty (db : Eval K R V) (out : List (Expr K)) :
    report db [] (out.map lower) = [] := rfl

private def sample : Eval Nat Nat Nat :=
  ⟨fun r _ => r, fun _ i _ => i + 1, fun xs _ => xs.length, fun _ a b => a+b⟩

theorem multiplicity :
    report sample [3,3,4] (([.read 0,.analytic 1,.reduce 2] : List (Expr Nat)).map lower) =
    [[3,1,3],[3,2,3],[4,3,3]] := by rfl

theorem wrongPartition :
    report sample [3,3,4] (([.read 0,.reduce 2] : List (Expr Nat)).map lower) ≠ [[3,2],[3,2],[4,1]] := by decide

#print axioms exactGrant
#print axioms onlyOne
#print axioms noStaticOverride
#print axioms noStale
#print axioms noAmbiguity
#print axioms noGrouping
#print axioms stable
#print axioms unchanged
#print axioms reportRows
#print axioms noCollapse
#print axioms empty
#print axioms multiplicity
#print axioms wrongPartition
end WindowTotals
