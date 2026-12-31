import PostSQLFix

/-! Bag semantics of a single LEFT JOIN. Each list entry is an occurrence.
    Keys are already normalized for the chosen comparison and collation.
    No assumption that the database declares a foreign key. -/
set_option autoImplicit false
namespace PostSQLFix.Contracts.Lookup

variable {L R K : Type} [DecidableEq K]

/-- SQL equality in an ON predicate. FALSE and UNKNOWN both reject the pair. -/
def hit (x y : Option K) : Bool :=
  match x, y with
  | some a, some b => decide (a = b)
  | _, _ => false

def matching (rk : R → Option K) (rs : List R) (x : Option K) :=
  rs.filter (fun r => hit x (rk r))

def extend (l : L) (xs : List R) : List (L × Option R) :=
  match xs with
  | [] => [(l, none)]
  | r :: rest => (r :: rest).map (fun y => (l, some y))

def leftJoin (lk : L → Option K) (rk : R → Option K)
    (ls : List L) (rs : List R) : List (L × Option R) :=
  ls.flatMap fun l => extend l (matching rk rs (lk l))

/-- Independent catalog condition. NULL keys do not participate. -/
def Unique (rk : R → Option K) (rs : List R) : Prop :=
  (rs.filterMap rk).Nodup

/-- Snapshot check counts occurrences, not distinct right rows. -/
def safe (lk : L → Option K) (rk : R → Option K) (ls : List L) (rs : List R) : Bool :=
  ls.all fun l => decide ((matching rk rs (lk l)).length ≤ 1)

def NullNeverMatches : Prop :=
  ∀ (rk : R → Option K) rs, matching rk rs none = []

def UniqueSufficient : Prop :=
  ∀ (lk : L → Option K) (rk : R → Option K) ls rs,
    Unique rk rs → safe lk rk ls rs = true

/-- For this fixed snapshot only, uniqueness is needed on reachable keys. -/
def ExactCardinality : Prop :=
  ∀ (lk : L → Option K) (rk : R → Option K) ls rs,
    (safe lk rk ls rs = true ↔ (leftJoin lk rk ls rs).length = ls.length)

def PreserveLeftBag : Prop :=
  ∀ (lk : L → Option K) (rk : R → Option K) ls rs,
    safe lk rk ls rs = true → (leftJoin lk rk ls rs).map Prod.fst = ls

/-- Filters here can inspect the old row only. Right-dependent filters can
    remove unmatched rows, so there is no analogous unconditional theorem. -/
def PreserveFilteredBag : Prop :=
  ∀ (lk : L → Option K) (rk : R → Option K) ls rs (p : L → Bool),
    safe lk rk ls rs = true →
    ((leftJoin lk rk ls rs).filter (fun x => p x.1)).map Prod.fst = ls.filter p

/-- Is uniqueness necessary when preservation is required on every left input? -/
def UniformCriterion : Prop :=
  ∀ (rk : R → Option K) rs,
    Unique rk rs ↔ ∀ ls : List (Option K), (leftJoin id rk ls rs).map Prod.fst = ls

def Counterexamples : Prop :=
  let one : List (Option Nat) := [some 1]
  let dup := one ++ one
  let nulls : List (Option Nat) := [none, none]
  (leftJoin id id one dup).length = 2 ∧
  safe id id [some 2] dup = true ∧ ¬ Unique id dup ∧
  Unique id nulls ∧ leftJoin id id [none] nulls = [(none, none)] ∧
  ((leftJoin id id one nulls).filter (fun x => x.2.isSome)).isEmpty = true

def Targets : Prop :=
  (∀ {L R K : Type} [DecidableEq K],
    NullNeverMatches (R := R) (K := K) ∧
    UniqueSufficient (L := L) (R := R) (K := K) ∧
    ExactCardinality (L := L) (R := R) (K := K) ∧
    PreserveLeftBag (L := L) (R := R) (K := K) ∧
    PreserveFilteredBag (L := L) (R := R) (K := K) ∧
    UniformCriterion (R := R) (K := K)) ∧ Counterexamples

end PostSQLFix.Contracts.Lookup
