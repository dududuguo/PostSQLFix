import Std

namespace FieldLookup

-- For each physical source row, count matches of the entire ON tuple.
def joined (xs : List Nat) := (xs.map (fun n => max 1 n)).sum

theorem noFanout (xs : List Nat) :
    joined xs = xs.length ↔ ∀ n ∈ xs, n ≤ 1 := by
  have lower (ys : List Nat) : ys.length ≤ joined ys := by
    induction ys with
    | nil => simp [joined]
    | cons a ys ih =>
      change ys.length + 1 ≤ max 1 a + joined ys
      omega
  induction xs with
  | nil => simp [joined]
  | cons a xs ih =>
    have := lower xs
    have step : joined (a :: xs) = max 1 a + joined xs := by simp [joined]
    simp only [step, List.length_cons, List.forall_mem_cons, ← ih]
    omega

structure Evidence where
  rows : Nat
  joinedRows : Nat
  hits : Nat
  populated : Nat
  conflicts : Nat

def valid (e : Evidence) : Bool :=
  0 < e.populated && e.populated ≤ e.hits && e.hits ≤ e.rows &&
  e.joinedRows == e.rows && e.conflicts == 0

theorem counts (e : Evidence) :
    valid e ↔ 0 < e.populated ∧ e.populated ≤ e.hits ∧ e.hits ≤ e.rows ∧
      e.joinedRows = e.rows ∧ e.conflicts = 0 := by simp [valid, and_assoc]

theorem safe (e : Evidence) (xs : List Nat) (h : valid e)
    (r : e.rows = xs.length) (j : e.joinedRows = joined xs) :
    ∀ n ∈ xs, n ≤ 1 := (noFanout xs).mp (j.symm.trans (((counts e).mp h).2.2.2.1.trans r))

structure Plan where
  evidence : Evidence
  canonical : Bool
  inOn : Bool
  exactField : Bool
  owned : Bool
  fresh : Bool

def listed (p : Plan) := valid p.evidence && p.exactField && p.owned && p.fresh
def direct (xs : List Plan) :=
  match xs with
  | [p] => listed p && p.canonical && !p.inOn && p.evidence.populated == p.evidence.rows
  | _ => false

theorem exclusive (xs : List Plan) :
    direct xs ↔ ∃ p, xs = [p] ∧ listed p ∧ p.canonical ∧ p.inOn = false ∧
      p.evidence.populated = p.evidence.rows := by
  match xs with
  | [] => simp [direct]
  | [_] => simp [direct, and_assoc]
  | _ :: _ :: _ => simp [direct]

theorem complete (p : Plan) (h : direct [p]) :
    p.evidence.hits = p.evidence.rows ∧ p.evidence.conflicts = 0 := by
  simp [direct, listed, counts, and_assoc] at h
  omega

-- An inner reference owned by its own block cannot be captured.
def reserve (localName descendantOwner : Bool) := localName || !descendantOwner
theorem independent (l d : Bool) :
    reserve l d = false ↔ l = false ∧ d = true := by simp [reserve]

#print axioms noFanout
#print axioms counts
#print axioms safe
#print axioms exclusive
#print axioms complete
#print axioms independent

-- Only the fallback menu competes with existing late-stage branches.
def fallback (paired closing : Bool) (options : List Plan) :=
  if paired || closing then [] else options

theorem noDisplacement (paired closing : Bool) (options : List Plan) (p : Plan) :
    p ∈ fallback paired closing options ↔
    paired = false ∧ closing = false ∧ p ∈ options := by
  cases paired <;> cases closing <;> simp [fallback]

#print axioms noDisplacement
end FieldLookup
