import Suite.Boundary
set_option autoImplicit false
namespace Suite.Bag

/- A template for a trusted relationship witness. The left row is the
   entire preceding FROM prefix. Null comparisons evaluate to UNKNOWN.
   Comparison is to an independently specified relation, never to an
   ill-bound original query. Output rows retain duplicates and order. -/
inductive Tri where
  | yes | no | unknown
  deriving DecidableEq, Repr

def sqlEq {K : Type} [DecidableEq K] : Option K → Option K → Tri
  | some a, some b => if a = b then .yes else .no
  | _, _ => .unknown

def keep (v : Tri) := v == .yes
def sqlAnd : Tri → Tri → Tri
  | .no, _ | _, .no => .no
  | .yes, .yes => .yes
  | _, _ => .unknown

variable {L R : Type}
abbrev Pred (L R : Type) := L → R → Tri
def hits (p : Pred L R) (l : L) (rs : List R) :=
  rs.filter fun r => keep (p l r)
def one (outer : Bool) (p : Pred L R) (rs : List R) (l : L) : List (L × Option R) :=
  let ys := hits p l rs
  if outer && ys.isEmpty then [(l,none)] else ys.map fun r => (l,some r)
def run (outer : Bool) (p : Pred L R) (ls : List L) (rs : List R) :=
  ls.flatMap (one outer p rs)
def same (p q : Pred L R) (ls : List L) (rs : List R) :=
  ls.all fun l => rs.all fun r => keep (p l r) == keep (q l r)
def preserving (outer : Bool) (p : Pred L R) (ls : List L) (rs : List R) :=
  ls.all fun l =>
    let n := (hits p l rs).length
    if outer then decide (n ≤ 1) else n == 1

/-- A chain may depend on the full preceding row. Its intermediate row
    type is a list of optional right rows, newest first. -/
abbrev Row (R : Type) := List (Option R)
structure Hop (R : Type) where
  outer : Bool
  pred : Pred (Row R) R
  right : List R
def advance (h : Hop R) (xs : List (Row R)) :=
  (run h.outer h.pred xs h.right).map fun (r,y) => y::r
def chain (xs : List (Row R)) (hs : List (Hop R)) := hs.foldl (fun ys h => advance h ys) xs
def safeChain : List (Row R) → List (Hop R) → Bool
  | _, [] => true
  | xs, h::hs => preserving h.outer h.pred xs h.right && safeChain (advance h xs) hs

/-- A finite table of trusted predicates is supplied by the domain owner.
    A token alone does not prove agreement with the intended relationship. -/
structure Test (L R : Type) where
  label : Permit
  expected : Pred L R
  actual : Pred L R
  left : List L
  right : List R
def evidenceOK (e : Test L R) :=
  same e.expected e.actual e.left e.right &&
  e.left.any fun l => e.right.any fun r => keep (e.expected l r)
def certified (qs : List (Test L R)) :=
  (qs.map Test.label).filter fun label =>
    qs.all fun e => e.label != label || evidenceOK e

structure Targets : Prop where
  nullLeft : ∀ {K : Type} [DecidableEq K] (v : Option K), sqlEq none v = .unknown
  nullRight : ∀ {K : Type} [DecidableEq K] (v : Option K), sqlEq v none = .unknown
  conjunct : ∀ a b, keep (sqlAnd a b) = (keep a && keep b)
  comparison : ∀ {L R} (p q : Pred L R) ls rs, same p q ls rs = true ↔
    ∀ l ∈ ls, ∀ r ∈ rs, (p l r = .yes ↔ q l r = .yes)
  frame : ∀ {L R} (p q f : Pred L R) ls rs, same p q ls rs →
    same (fun l r => sqlAnd (p l r) (f l r)) (fun l r => sqlAnd (q l r) (f l r)) ls rs
  bagEqual : ∀ {L R} (p q : Pred L R) outer ls rs, same p q ls rs →
    run outer p ls rs = run outer q ls rs
  distinguish : ∀ {L R} (p q : Pred L R) ls rs outer, same p q ls rs = false →
    ∃ l ∈ ls, ∃ r ∈ rs, run outer p [l] [r] ≠ run outer q [l] [r]
  preserveIff : ∀ {L R} (p : Pred L R) outer ls rs, preserving outer p ls rs = true ↔
    ∀ l ∈ ls, (one outer p rs l).map Prod.fst = [l]
  preserve : ∀ {L R} (p : Pred L R) outer ls rs, preserving outer p ls rs →
    (run outer p ls rs).map Prod.fst = ls
  outerExact : ∀ {L R} (p : Pred L R) ls rs, preserving true p ls rs = true ↔
    (run true p ls rs).length = ls.length
  postFilter : ∀ {L R} (p : Pred L R) outer ls rs (f : L → Bool), preserving outer p ls rs →
    ((run outer p ls rs).filter fun v => f v.1).map Prod.fst = ls.filter f
  commuteSuffix : ∀ {R} (h g : Hop R) xs hs, h.outer = g.outer → h.right = g.right →
    same h.pred g.pred xs h.right → chain xs (h::hs) = chain xs (g::hs)
  chainBag : ∀ {R} (xs : List (Row R)) hs, safeChain xs hs →
    (chain xs hs).map (List.drop hs.length) = xs
  order : ∀ {R} (xs : List (Row R)) hs gs,
    chain xs (hs ++ gs) = chain (chain xs hs) gs
  evidence : ∀ {L R} (qs : List (Test L R)) t, t ∈ certified qs ↔
    (∃ e ∈ qs, e.label = t) ∧ ∀ e ∈ qs, e.label = t →
      (∃ l ∈ e.left, ∃ r ∈ e.right, e.expected l r = .yes) ∧
      (∀ l ∈ e.left, ∀ r ∈ e.right, e.expected l r = .yes ↔ e.actual l r = .yes)
  noEmpty : ∀ {L R} (qs : List (Test L R)) e, e ∈ qs →
    (∀ l ∈ e.left, ∀ r ∈ e.right, e.actual l r ≠ .yes) → e.label ∉ certified qs
  conflict : ∀ {L R} (qs : List (Test L R)) e, e ∈ qs →
    same e.expected e.actual e.left e.right = false → e.label ∉ certified qs
  appendVeto : ∀ {L R} (qs more : List (Test L R)) e, e ∈ qs →
    e.label ∉ certified qs → e.label ∉ certified (qs ++ more)
  authorized : ∀ {L R} (qs : List (Test L R)) db ss l,
    redirect db (certified qs) ss l → ∃ e ∈ qs, e.label.snapshot = db ∧
      e.label.block = l.block ∧ e.label.ordinal = l.ordinal ∧
      ∀ outer, run outer e.expected e.left e.right = run outer e.actual e.left e.right
  cardinalityIsWeak : ∃ p q : Pred Nat Nat, preserving false p [0] [1,2] ∧
    preserving false q [0] [1,2] ∧ run false p [0] [1,2] ≠ run false q [0] [1,2]
end Suite.Bag
