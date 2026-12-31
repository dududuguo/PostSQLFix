import Std
namespace ProjectionDemand

-- A node consists of a query block and a normalized name. A physical
-- provider or an existing output stops the search. An inner projection
-- may forward a field through a unique input. Fuel bounds malformed graphs.
abbrev Slot := Nat × Nat
inductive Source where
  | base (token : Nat)
  | pass (input : Slot)
  deriving Repr, DecidableEq

def route (parents : Slot → List Source) : Nat → Slot → Option (List Slot × Nat)
  | 0, _ => none
  | n+1, s =>
    match parents s with
    | [.base v] => some ([s],v)
    | [.pass t] => (route parents n t).map fun p => (s::p.1,p.2)
    | _ => none

inductive Path (p : Slot → List Source) : Slot → List Slot → Nat → Prop where
  | here (s : Slot) (v : Nat) (unique : p s = [.base v]) : Path p s [s] v
  | step (s t : Slot) (xs : List Slot) (v : Nat) (unique : p s = [.pass t])
      (next : Path p t xs v) : Path p s (s::xs) v

variable {p : Slot → List Source} {s : Slot} {xs : List Slot} {v n : Nat}

theorem sound (h : route p n s = some (xs,v)) : Path p s xs v := by
  induction n generalizing s xs with
  | zero => simp [route] at h
  | succ n ih =>
    rw [route] at h
    split at h
    · simp at h
      obtain ⟨rfl,rfl⟩ := h
      exact .here _ _ ‹_›
    · rename_i t edge
      cases a : route p n t with
      | none => simp [a] at h
      | some pair =>
        obtain ⟨rest,u⟩ := pair
        simp [a] at h
        obtain ⟨rfl,rfl⟩ := h
        exact .step _ _ _ _ edge (ih a)
    · contradiction

theorem complete (h : Path p s xs v) (enough : xs.length ≤ n) :
    route p n s = some (xs,v) := by
  induction h generalizing n with
  | here s v edge =>
    cases n with
    | zero => simp at enough
    | succ => simp [route,edge]
  | step s t ys v edge next ih =>
    cases n with
    | zero => simp at enough
    | succ n =>
      have shorter : ys.length ≤ n := by simpa using enough
      simp [route,edge,ih shorter]

theorem uniqueRoute {ys : List Slot} {w : Nat}
    (left : Path p s xs v) (right : Path p s ys w) : xs = ys ∧ v = w := by
  have h := complete left (n := max xs.length ys.length) (by omega)
  have g := complete right (n := max xs.length ys.length) (by omega)
  simpa using h.symm.trans g

theorem ambiguous (h : (p s).length > 1) : route p n s = none := by
  cases n with
  | zero => rfl
  | succ =>
    rw [route]
    split <;> simp_all

-- Reads include their position in the syntax tree. Visible sources for
-- a bare name include the ancestors from which a new field could capture it.
structure Read where
  position : Nat
  visible : List Slot
  deriving DecidableEq

def touches (writes : List Slot) (r : Read) : Prop := ∃ s ∈ writes, s ∈ r.visible
def covers (writes : List Slot) (uses targets : List Read) :=
  ∀ r ∈ uses, touches writes r ↔ r ∈ targets

theorem noCapture (xs : List Slot) (allReads targets : List Read) (r : Read)
    (ok : covers xs allReads targets) (existsRead : r ∈ allReads) (old : r ∉ targets)
    (w : Slot) (added : w ∈ xs) : w ∉ r.visible := by
  intro h
  exact old ((ok r existsRead).mp ⟨w,added,h⟩)

-- A bare read can be diagnosed in two scopes at once. Account for the
-- whole batch before deciding whether it has exactly one new provider.
def providers (writes : List Slot) (r : Read) :=
  r.visible.filter (fun name => writes.contains name)

theorem soleProvider {writes : List Slot} {r : Read} {localSlot : Slot}
    (one : providers writes r = [localSlot]) (v : Slot)
    (reachable : v ∈ r.visible) (added : v ∈ writes) : v = localSlot := by
  have member : v ∈ providers writes r := by simp [providers,reachable,added]
  simpa [one] using member

theorem competingWrites :
    let r : Read := ⟨1,[(2,0),(3,0)]⟩
    providers [(2,0)] r = [(2,0)] ∧ providers [(2,0),(3,0)] r ≠ [(2,0)] := by decide

theorem batch (a b : List Slot) (reads u v : List Read)
    (left : covers a reads u) (right : covers b reads v) :
    covers (a++b) reads (u++v) := by
  intro r hr
  rw [List.mem_append, ←left r hr, ←right r hr]
  simp only [touches, List.mem_append]
  grind

-- A closed SELECT block exports a longer row. Erasing the added field
-- restores the old projection, preserving duplicates, order and NULL values.
variable {A B K : Type}
def extend (rows : List A) (f : A → B) : List (A × B) := rows.map fun a => (a,f a)

theorem restore (rows : List A) (f : A → B) :
    (extend rows f).map Prod.fst = rows := by
  simp [extend,List.map_map,Function.comp_def]

theorem bag (rows : List A) (f : A → B) : (extend rows f).length = rows.length := by
  simp [extend]

-- Either a directly projected value or a key already in GROUP BY is
-- determined by its existing key. For DISTINCT use the whole output as key.
def determined (rows : List A) (key : A → K) (field : A → B) :=
  ∀ x ∈ rows, ∀ y ∈ rows, key x = key y → field x = field y

theorem witnessed (rows : List A) (key : A → K) (project : K → B) :
    determined rows key (project ∘ key) := by
  intro x _ y _ h
  simp [h]

theorem classes (rows : List A) (key : A → K) (field : A → B) (x y : A)
    (hx : x ∈ rows) (hy : y ∈ rows) (fd : determined rows key field) :
    (key x,field x) = (key y,field y) ↔ key x = key y := by
  simp only [Prod.mk.injEq]
  exact ⟨And.left, fun h => ⟨h,fd x hx y hy h⟩⟩

theorem distinctCounterexample :
    let data : List (Nat × Option Nat) := [(0,none),(0,some 1)]
    (data.map Prod.fst).eraseDups.length = 1 ∧ data.eraseDups.length = 2 := by decide

theorem cycle (s : Slot) : route (fun _ => [.pass s]) n s = none := by
  induction n with
  | zero => rfl
  | succ n ih => simp [route,ih]

-- An affected equality must relate the newly joined role to a different
-- role visible in this chain. Track role positions even for self-joins.
def anchored (fresh a b : Nat) (visible : List Nat) : Prop :=
  a ≠ b ∧ a ∈ visible ∧ b ∈ visible ∧ (fresh = a ∨ fresh = b)

theorem otherSide {a b fresh : Nat} {names : List Nat}
    (h : anchored fresh a b names) :
    ∃ t ∈ names, t ≠ fresh ∧ ((fresh,t) = (a,b) ∨ (t,fresh) = (a,b)) := by
  obtain ⟨ne,visA,visB,rfl|rfl⟩ := h
  · exact ⟨b,visB,Ne.symm ne,Or.inl rfl⟩
  · exact ⟨a,visA,ne,Or.inr rfl⟩

-- An existing conjunct may witness the connection independently of a
-- missing column used only as a filter in the remaining ON condition.
theorem conjunct (anchor extra : Bool) (kept : (anchor && extra) = true) :
    anchor = true := (Bool.and_eq_true_iff.mp kept).1

theorem disjunctionDoesNotWitness :
    ∃ a b : Bool, (a || b) = true ∧ a = false := ⟨false,true,rfl,rfl⟩

-- Forwarding a genuine field does not deduplicate matching rows or
-- change the comparison. This law does not assume that a join is 1:1.
theorem joinPairs (left : List A) (right : List B) (f : A → K) (test : K → B → Bool) :
    (extend left f).flatMap (fun p => (right.filter (test p.2)).map (Prod.mk p.1)) =
      left.flatMap (fun x => (right.filter (test (f x))).map (Prod.mk x)) := by
  induction left with
  | nil => rfl
  | cons x xs ih => simp [extend] at ih ⊢; exact ih

#print axioms sound
#print axioms complete
#print axioms uniqueRoute
#print axioms ambiguous
#print axioms noCapture
#print axioms soleProvider
#print axioms competingWrites
#print axioms batch
#print axioms restore
#print axioms bag
#print axioms witnessed
#print axioms classes
#print axioms distinctCounterexample
#print axioms cycle
#print axioms otherSide
#print axioms conjunct
#print axioms disjunctionDoesNotWitness
#print axioms joinPairs
end ProjectionDemand
