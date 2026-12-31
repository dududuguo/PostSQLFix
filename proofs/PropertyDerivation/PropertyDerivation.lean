import PlanRealization

/-!
Backward derivation for a finite, positive property language. A slot names an
editable occurrence or a read-only observation. Its replacement value fixes
an operator instance. The input is a property, a valuation and permissions,
with no list of repairs and no enumeration of the powerset of operators.
-/
set_option autoImplicit false
namespace PostSQLFix.Derivation

inductive Goal (K A : Type) where
  | yes | no
  | eq (slot : K) (value : A)
  | both (left right : Goal K A)
  | either (left right : Goal K A)
  deriving DecidableEq, Repr

variable {K A : Type}
abbrev Store (K A : Type) := K → A
abbrev Edit (K A : Type) := K × A
abbrev Row (K A : Type) := Finset (Edit K A)
abbrev Permit (K A : Type) := K → A → Bool

/-- Forward meaning. It mentions neither an edit nor an enumeration. -/
def Holds (s : Store K A) : Goal K A → Prop
  | .yes => True
  | .no => False
  | .eq k a => s k = a
  | .both l r => Holds s l ∧ Holds s r
  | .either l r => Holds s l ∨ Holds s r

def someOf {T : Type} (xs : List T) (f : T → Goal K A) : Goal K A :=
  xs.foldr (fun x rest => .either (f x) rest) .no

def allOf {T : Type} (xs : List T) (f : T → Goal K A) : Goal K A :=
  xs.foldr (fun x rest => .both (f x) rest) .yes

theorem holds_some {T : Type} (s : Store K A) (xs : List T) (f : T → Goal K A) :
    Holds s (someOf xs f) ↔ ∃ x ∈ xs, Holds s (f x) := by
  induction xs <;> simp_all [someOf,Holds]

theorem holds_all {T : Type} (s : Store K A) (xs : List T) (f : T → Goal K A) :
    Holds s (allOf xs f) ↔ ∀ x ∈ xs, Holds s (f x) := by
  induction xs <;> simp_all [allOf,Holds]

def Extends (s : Store K A) (r : Row K A) := ∀ e ∈ r, s e.1 = e.2

def Diff (s t : Store K A) (p : Row K A) :=
  ∀ e, e ∈ p ↔ t e.1 = e.2 ∧ s e.1 ≠ e.2

def Allowed (can : Permit K A) (p : Row K A) := ∀ e ∈ p, can e.1 e.2 = true

/-- Independent specification using a post-state with precisely these writes.
    Supersets that break a read are not solutions. -/
def Solution (s : Store K A) (can : Permit K A) (g : Goal K A) (p : Row K A) :=
  ¬Holds s g ∧ Allowed can p ∧ ∃ t, Diff s t p ∧ Holds t g

variable [DecidableEq K] [DecidableEq A]

def satisfied (s : Store K A) : Goal K A → Bool
  | .yes => true
  | .no => false
  | .eq k a => decide (s k = a)
  | .both l r => satisfied s l && satisfied s r
  | .either l r => satisfied s l || satisfied s r

omit [DecidableEq K] in
theorem satisfied_iff (s : Store K A) (g : Goal K A) : satisfied s g = true ↔ Holds s g := by
  induction g <;> simp_all [satisfied,Holds]

def compatible (r : Row K A) : Bool :=
  decide (∀ e ∈ r, ∀ f ∈ r, e.1 = f.1 → e.2 = f.2)

def joinRows (left right : Finset (Row K A)) : Finset (Row K A) :=
  (left.biUnion fun l => right.image fun r => l ∪ r).filter (compatible · = true)

/-- Keep satisfied equalities as constraints until the WHOLE goal has been
    inverted. Otherwise a later replacement could destroy their truth. -/
def rows : Goal K A → Finset (Row K A)
  | .yes => {∅}
  | .no => ∅
  | .eq k a => {{(k,a)}}
  | .either l r => rows l ∪ rows r
  | .both l r => joinRows (rows l) (rows r)

def writes (s : Store K A) (r : Row K A) : Row K A :=
  r.filter fun e => s e.1 ≠ e.2

def derive (s : Store K A) (can : Permit K A) (g : Goal K A) : Finset (Row K A) :=
  if satisfied s g then ∅ else
    ((rows g).image (writes s)).filter (fun p => ∀ e ∈ p, can e.1 e.2 = true)

def minimal (plans : Finset (Row K A)) :=
  plans.filter (fun p => ∀ q ∈ plans, ¬ q ⊂ p)

def Minimal (s : Store K A) (can : Permit K A) (g : Goal K A) (p : Row K A) :=
  Solution s can g p ∧ ∀ q, Solution s can g q → ¬q ⊂ p

omit [DecidableEq K] [DecidableEq A] in
private theorem extend_union (s : Store K A) (x y : Row K A) [DecidableEq (Edit K A)] :
    Extends s (x ∪ y) ↔ Extends s x ∧ Extends s y := by
  simp [Extends,or_imp,forall_and]

private theorem consistent {s : Store K A} {r : Row K A}
    (e : Extends s r) : compatible r = true := by
  rw [compatible,decide_eq_true_eq]
  intro x hx y hy eq
  rw [← e x hx,eq,e y hy]

theorem rows_exact (s : Store K A) (g : Goal K A) :
    Holds s g ↔ ∃ r ∈ rows g, Extends s r := by
  induction g with
  | yes | no | eq => simp [Holds,rows,Extends]
  | either l r il ir => simp [Holds,il,ir,rows,or_and_right,exists_or]
  | both l r il ir =>
    rw [Holds,il,ir,rows]
    constructor
    · rintro ⟨⟨x,hx,sx⟩,⟨y,hy,sy⟩⟩
      have agree := (extend_union s x y).mpr ⟨sx,sy⟩
      exact ⟨x ∪ y,Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr
        ⟨x,hx,Finset.mem_image.mpr ⟨y,hy,rfl⟩⟩,consistent agree⟩,agree⟩
    · rintro ⟨z,hz,sz⟩
      obtain ⟨x,hx,h⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hz).1
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp h
      exact ⟨⟨x,hx,((extend_union s x y).mp sz).1⟩,⟨y,hy,((extend_union s x y).mp sz).2⟩⟩

theorem rows_consistent (g : Goal K A) {r : Row K A} (h : r ∈ rows g) :
    compatible r = true := by
  induction g with
  | yes | eq => simp [rows] at h; subst r; simp [compatible]
  | no => simp [rows] at h
  | both => exact (Finset.mem_filter.mp h).2
  | either l t il it => exact (Finset.mem_union.mp h).elim il it

/-- A compatible row has a completion agreeing with the old value
    everywhere outside that row. Choice occurs only in this existence proof. -/
private theorem completion (s : Store K A) (r : Row K A) (ok : compatible r = true) :
    ∃ t, Diff s t (writes s r) ∧ Extends t r := by
  classical
  rw [compatible,decide_eq_true_eq] at ok
  let t := fun k => if h : ∃ a, (k,a) ∈ r then h.choose else s k
  have ex : Extends t r := by
    rintro ⟨k,a⟩ ha
    have h : ∃ a, (k,a) ∈ r := ⟨a,ha⟩
    simpa [t,h] using ok _ h.choose_spec _ ha rfl
  refine ⟨t,?_,ex⟩
  rintro ⟨k,a⟩
  rw [writes,Finset.mem_filter]
  constructor
  · rintro ⟨e,n⟩; exact ⟨ex _ e,n⟩
  · rintro ⟨eq,n⟩
    refine ⟨?_,n⟩
    change t k = a at eq
    subst a
    by_cases h : ∃ a, (k,a) ∈ r
    · simpa [t,h] using h.choose_spec
    · exact False.elim (n (by simp [t,h]))

theorem derived (s : Store K A) (can : Permit K A) (g : Goal K A) (p : Row K A) :
    p ∈ derive s can g ↔ ¬Holds s g ∧ Allowed can p ∧ ∃ r ∈ rows g, writes s r = p := by
  rw [derive]
  split
  next good => simp [(satisfied_iff ..).mp good]
  next bad =>
    have neg := mt (satisfied_iff s g).mpr bad
    simp [neg,Allowed,and_comm]

theorem sound {s : Store K A} {can : Permit K A} {g : Goal K A} {p : Row K A}
    (h : p ∈ derive s can g) : Solution s can g p := by
  obtain ⟨bad,ok,r,hr,rfl⟩ := (derived ..).mp h
  obtain ⟨t,d,ht⟩ := completion s r (rows_consistent g hr)
  exact ⟨bad,ok,t,d,(rows_exact ..).mpr ⟨r,hr,ht⟩⟩

theorem covers {s : Store K A} {can : Permit K A} {g : Goal K A} {p : Row K A}
    (h : Solution s can g p) : ∃ q ∈ derive s can g, q ⊆ p := by
  obtain ⟨bad,ok,t,d,post⟩ := h
  obtain ⟨r,hr,reads⟩ := (rows_exact ..).mp post
  have sub : writes s r ⊆ p := by
    intro e he
    obtain ⟨hm,ne⟩ := Finset.mem_filter.mp he
    exact (d e).mpr ⟨reads _ hm,ne⟩
  exact ⟨_,(derived ..).mpr ⟨bad,fun e he => ok _ (sub he),r,hr,rfl⟩,sub⟩

theorem minimal_exact (s : Store K A) (can : Permit K A) (g : Goal K A) (p : Row K A) :
    p ∈ minimal (derive s can g) ↔ Minimal s can g p := by
  rw [minimal,Finset.mem_filter]
  constructor
  · rintro ⟨h, small⟩
    refine ⟨sound h,?_⟩
    intro q sol lt
    obtain ⟨u,mem,sub⟩ := covers sol
    exact small u mem ⟨sub.trans lt.1,fun rev => lt.2 (rev.trans sub)⟩
  · rintro ⟨sln,small⟩
    obtain ⟨u,mem,sub⟩ := covers sln
    have eq : u = p := Finset.Subset.antisymm sub (by
      by_contra rev
      exact small u (sound mem) ⟨sub,rev⟩)
    exact ⟨eq ▸ mem,fun _ hm => small _ (sound hm)⟩

theorem exists_iff (s : Store K A) (can : Permit K A) (g : Goal K A) :
    (derive s can g).Nonempty ↔ ∃ p, Solution s can g p :=
  ⟨fun ⟨p,hp⟩ => ⟨p,sound hp⟩,fun ⟨_,sol⟩ => by
    obtain ⟨q,hq,_⟩ := covers sol
    exact ⟨q,hq⟩⟩

/-- A singleton result is tested against the independent forward meaning,
    with no need for powerset enumeration. -/
theorem singleton_iff (s : Store K A) (can : Permit K A) (g : Goal K A) (e : Edit K A) :
    {e} ∈ derive s can g ↔ Solution s can g {e} := by
  refine ⟨sound,fun sln => ?_⟩
  obtain ⟨q,hq,sub⟩ := covers sln
  obtain ⟨bad,_,t,d,holds⟩ := sound hq
  have ne : q ≠ ∅ := by
    intro empty
    have same : s = t := by
      funext k
      by_contra diff
      have hm := (d (k,t k)).mpr ⟨rfl,diff⟩
      simp [empty] at hm
    exact bad (same.symm ▸ holds)
  obtain ⟨a,ha⟩ := Finset.nonempty_iff_ne_empty.mpr ne
  have eq := Finset.mem_singleton.mp (sub ha)
  have rev : ({e} : Row K A) ⊆ q := Finset.singleton_subset_iff.mpr (eq ▸ ha)
  exact Finset.Subset.antisymm sub rev ▸ hq

#check holds_some
#print axioms holds_some
#check holds_all
#print axioms holds_all
#check satisfied_iff
#print axioms satisfied_iff
#check rows_exact
#print axioms rows_exact
#check rows_consistent
#print axioms rows_consistent
#check derived
#print axioms derived
#check sound
#print axioms sound
#check covers
#print axioms covers
#check minimal_exact
#print axioms minimal_exact
#check exists_iff
#print axioms exists_iff
#check singleton_iff
#print axioms singleton_iff

/-- Match a tuple against a finite relation. Site values, rather than
    edit constructors, are the entries of the relation. -/
def tupleOf (ks : List K) (t : Store K A) := allOf ks (fun k => Goal.eq k (t k))

def table {T : Type} (ks : List K) (catalog : List T) (values : T → Store K A) :=
  someOf catalog (fun witness => tupleOf ks (values witness))

def record (ks : List K) (t : Store K A) : Row K A :=
  (ks.map fun k => (k,t k)).toFinset

theorem record_mem (ks : List K) (t : Store K A) (e : Edit K A) :
    e ∈ record ks t ↔ e.1 ∈ ks ∧ t e.1 = e.2 := by
  rcases e with ⟨k,v⟩
  simp [record]

theorem tuple_rows (ks : List K) (t : Store K A) :
    rows (tupleOf ks t) = {record ks t} := by
  induction ks with
  | nil => simp [tupleOf,allOf,rows,record]
  | cons k ks ih =>
    have same : compatible (insert (k,t k) (record ks t)) = true := by
      apply consistent (s := t)
      intro e mem
      rcases Finset.mem_insert.mp mem with rfl|h
      · rfl
      · exact ((record_mem _ _ _).mp h).2
    change rows (.both (.eq k (t k)) (tupleOf ks t)) = _
    have r : record (k::ks) t = insert (k,t k) (record ks t) := by simp [record]
    simp [rows,ih,joinRows,r,same]

omit [DecidableEq K] [DecidableEq A] in
theorem table_iff {T : Type} (ks : List K) (ts : List T) (v : T → Store K A) (s : Store K A) :
    Holds s (table ks ts v) ↔ ∃ t ∈ ts, ∀ k ∈ ks, s k = v t k := by
  simp [table,holds_some,tupleOf,holds_all,Holds]

theorem table_rows {T : Type} (ks : List K) (ts : List T) (v : T → Store K A) (r : Row K A) :
    r ∈ rows (table ks ts v) ↔ ∃ t ∈ ts, record ks (v t) = r := by
  induction ts with
  | nil => simp [table,someOf,rows]
  | cons t ts ih =>
    change r ∈ rows (.either (tupleOf ks (v t)) (table ks ts v)) ↔ _
    simp [rows,tuple_rows,ih,eq_comm (a := r)]

theorem table_edits {T : Type} (ks : List K) (ts : List T) (v : T → Store K A)
    (s : Store K A) (can : Permit K A) (p : Row K A) :
    p ∈ derive s can (table ks ts v) ↔ ¬Holds s (table ks ts v) ∧ Allowed can p ∧
      ∃ t ∈ ts, writes s (record ks (v t)) = p := by
  rw [derived]
  simp only [table_rows]
  constructor
  · rintro ⟨bad,ok,r,⟨t,ht,rfl⟩,rfl⟩; exact ⟨bad,ok,t,ht,rfl⟩
  · rintro ⟨bad,ok,t,ht,rfl⟩; exact ⟨bad,ok,_,⟨t,ht,rfl⟩,rfl⟩

/-- The basis computed *after* composing constraints must be used locally.
    A larger permitted solution may still be needed by a separate contract. -/
theorem witness_coverage (s : Store K A) (can : Permit K A) (g : Goal K A)
    {p : Row K A} (h : Solution s can g p) :
    ∃ small ∈ minimal (derive s can g), small ⊆ p := by
  induction p using Finset.strongInductionOn with
  | _ p ih =>
    by_cases least : Minimal s can g p
    · exact ⟨p,(minimal_exact ..).mpr least,Finset.Subset.refl p⟩
    obtain ⟨q,hq,sub⟩ : ∃ q, Solution s can g q ∧ q ⊂ p := by
      by_contra! none
      exact least ⟨h,none⟩
    obtain ⟨u,hu,us⟩ := ih q sub hq
    exact ⟨u,hu,us.trans sub.1⟩

#check record_mem
#print axioms record_mem
#check tuple_rows
#print axioms tuple_rows
#check table_iff
#print axioms table_iff
#check table_rows
#print axioms table_rows
#check table_edits
#print axioms table_edits
#check witness_coverage
#print axioms witness_coverage

/-- For a full tuple relation, there is no projection loss. -/
theorem table_exact {T : Type} (ks : List K) (ts : List T) (v : T → Store K A)
    (all : ∀ k, k ∈ ks) (s : Store K A) (can : Permit K A) (p : Row K A) :
    p ∈ derive s can (table ks ts v) ↔ Solution s can (table ks ts v) p := by
  refine ⟨sound,?_⟩
  rintro ⟨bad,ok,t,d,h⟩
  obtain ⟨a,ha,reads⟩ := (table_iff ..).mp h
  apply (table_edits ..).mpr
  refine ⟨bad,ok,a,ha,?_⟩
  ext e
  rw [writes,Finset.mem_filter,record_mem,d e,reads e.1 (all _),and_iff_right (all _)]

omit [DecidableEq K] [DecidableEq A] in
theorem diff_unique {p : Row K A} {s x y : Store K A}
    (a : Diff s x p) (b : Diff s y p) : x = y := by
  funext k
  by_cases same : s k = x k
  · by_contra ne
    have miss : s k ≠ y k := fun e => ne (same.symm.trans e)
    exact ne ((a _).mp ((b (k,y k)).mpr ⟨rfl,miss⟩)).1
  · exact ((b _).mp ((a (k,x k)).mpr ⟨rfl,same⟩)).1.symm

theorem target_iff {T : Type} (ks : List K) (ts : List T) (v : T → Store K A)
    (all : ∀ k, k ∈ ks) (s t : Store K A) (can : Permit K A) {p : Row K A} (d : Diff s t p) :
    p ∈ derive s can (table ks ts v) ↔
      ¬Holds s (table ks ts v) ∧ Allowed can p ∧ Holds t (table ks ts v) := by
  rw [table_exact _ _ _ all]
  constructor
  · rintro ⟨bad,ok,u,h,post⟩
    exact ⟨bad,ok,diff_unique h d ▸ post⟩
  · rintro ⟨bad,ok,post⟩
    exact ⟨bad,ok,t,d,post⟩

#check table_exact
#print axioms table_exact
#check diff_unique
#print axioms diff_unique
#check target_iff
#print axioms target_iff

end PostSQLFix.Derivation
