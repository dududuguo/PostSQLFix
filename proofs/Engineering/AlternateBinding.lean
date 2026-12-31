import Std
namespace AlternateBinding

-- A menu was available for a link by a single identifier. The optional
-- fallback must independently address the same read, using different keys.
structure Route where
  block : Nat
  role : Nat
  attr : Nat
  table : Nat
  keys : List (Nat × Nat)
  deriving DecidableEq

def compatible (a b : Route) :=
  a.block == b.block && a.role == b.role && a.attr == b.attr &&
  a.table == b.table && a.keys != b.keys

def alternate (menu : List Route) (r : Route) (profiled selected : Bool) :=
  profiled && selected && !menu.isEmpty && menu.all (fun p => compatible p r)

theorem authorized (menu : List Route) (r : Route) (fresh selected : Bool)
    (h : alternate menu r fresh selected) :
    fresh ∧ selected ∧ menu ≠ [] ∧ ∀ p ∈ menu,
    p.block = r.block ∧ p.role = r.role ∧ p.attr = r.attr ∧ p.table = r.table ∧ p.keys ≠ r.keys := by
  simpa [alternate,compatible,List.all_eq_true,and_assoc] using h

theorem distinct (menu : List Route) (r : Route) (fresh selected : Bool)
    (h : alternate menu r fresh selected) : r ∉ menu := by
  intro hr
  exact ((authorized _ _ _ _ h).2.2.2 r hr).2.2.2.2 rfl

theorem noAuto (menu : List Route) (r : Route) (fresh : Bool) :
    alternate menu r fresh false = false := by simp [alternate]

-- Agreement of two optional lookups requires the same right identity at
-- EVERY input position. Identical hit counts alone are insufficient.
def reads (value : Nat → Option Nat) (ys : List (Option Nat)) :=
  ys.map fun y => y.bind value

theorem agreement (v : Nat → Option Nat) (a b : List (Option Nat))
    (agree : ∀ i : Nat, a[i]? = b[i]?) : reads v a = reads v b := by
  have h : a = b := List.ext_getElem? agree
  rw [h]

theorem countNotEnough :
    let xs := [some 5, none]
    let ys := [none, some 5]
    xs.countP Option.isSome = ys.countP Option.isSome ∧ reads some xs ≠ reads some ys := by decide

-- A configured suffix is a local projection. A delimiter-free suffix is
-- recovered verbatim, including leading zeroes. No numeric coercion.
def suffix (text : List Char) : List Char :=
  text.foldl (fun acc c => if c = '.' then [] else acc ++ [c]) []

theorem suffixExact (pre s : List Char) (h : '.' ∉ s) :
    suffix (pre ++ ['.'] ++ s) = s := by
  have go (a b : List Char) (ok : '.' ∉ b) :
      b.foldl (fun acc c => if c = '.' then [] else acc ++ [c]) a = a ++ b := by
    induction b generalizing a with
    | nil => simp
    | cons x xs ih =>
      have neq : x ≠ '.' := by intro hc; simp [hc] at ok
      have rest : '.' ∉ xs := fun hm => ok (List.mem_cons_of_mem _ hm)
      simp [neq, ih _ rest]
  simp [suffix,List.foldl_append,go _ s h]

theorem rowLocal (records : List (Nat × List Char)) :
    (records.map (fun r => (r,suffix r.2))).map Prod.fst = records := by
  simp [Function.comp_def]

#print axioms authorized
#print axioms distinct
#print axioms noAuto
#print axioms agreement
#print axioms countNotEnough
#print axioms suffixExact
#print axioms rowLocal
-- Legacy choices are consumed first. The different-key route is generated
-- lazily only once, on a still failing and non-exhausted state.
def fallback (declined published offered : Bool) (left : Nat) :=
  declined && !published && !offered && left > 0
theorem fallbackOnly (d p o : Bool) (n : Nat) :
    fallback d p o n ↔ d ∧ p = false ∧ o = false ∧ 0 < n := by
  simp [fallback,and_assoc]
#print axioms fallbackOnly
end AlternateBinding
