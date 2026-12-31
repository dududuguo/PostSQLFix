import DeriveRelations

/- Structural cases. The checkers used as specifications are from the
   existing property libraries. The inverse takes only facts and rights. -/
set_option autoImplicit false
namespace PostSQLFix.Derivation

namespace Grouping
open PropertyOptions.Group

def flags (keys : Finset Attr) (c : Attr) := decide (c ∈ keys)
def required (q : Block) (reads : List Attr) : Goal Attr Bool :=
  if q.hasAgg = true ∨ q.keys ≠ ∅ then tupleOf reads (fun _ => true) else .yes

def plans (q : Block) (reads : List Attr) :=
  derive (flags q.keys) (fun _ b => b) (required q reads)

theorem forward (q : Block) (reads : List Attr)
    (sites : ∀ c, c ∈ reads ↔ c ∈ q.projection ∨ c ∈ q.having) :
    Holds (flags q.keys) (required q reads) ↔ ∀ c, holds q c := by
  by_cases active : q.hasAgg = true ∨ q.keys ≠ ∅
  · simp [required,active,tupleOf,holds_all,Holds,flags,holds,sites]
  · simp [required,active,Holds,holds]

/-- Repeated SELECT and HAVING reads share one insertion. An inactive
    grouping requirement or an already satisfied one emits no change. -/
theorem keys_exact (q : Block) (reads : List Attr)
    (sites : ∀ c, c ∈ reads ↔ c ∈ q.projection ∨ c ∈ q.having) (p : Row Attr Bool) :
    p ∈ plans q reads ↔ (¬∀ c, holds q c) ∧ p = (options q).image (fun c => (c,true)) := by
  rw [plans,derived,forward q reads sites]
  by_cases good : ∀ c, holds q c
  · simp [good]
  have active : q.hasAgg = true ∨ q.keys ≠ ∅ := by
    by_contra bad
    exact good (by simp [holds,bad])
  have same : writes (flags q.keys) (record reads fun _ => true) =
      (options q).image (fun c => (c,true)) := by
    ext ⟨k,v⟩
    cases v <;> simp [writes,record_mem,flags,options,active,PropertyOptions.additions,sites]
  simp only [required,active,if_true,tuple_rows,Finset.mem_singleton,exists_eq_left,same]
  constructor
  · rintro ⟨bad,_,eq⟩; exact ⟨bad,eq.symm⟩
  · rintro ⟨bad,rfl⟩
    exact ⟨bad,by simp [Allowed],rfl⟩

end Grouping

namespace Lifting
open PropertyOptions.Lift
open Contracts.Lift (Col)

/-- A normalized interface around one nested aggregate. An edit to the
    producer and an edit to a consumer cannot choose names independently. -/
inductive Slot | mode | body | keys | exposed | producer | consumer
  deriving DecidableEq, Repr
inductive Value
  | absent | mode (m : Mode) | body (b : Body)
  | columns (xs : Finset Col) | name (n : Names)
  deriving DecidableEq

def fields := [Slot.mode,.body,.keys,.exposed,.producer,.consumer]
def start (b : Body) (g : Finset Col) : Store Slot Value
  | .body => .body b
  | .keys => .columns g
  | .exposed => .columns ∅
  | _ => .absent

def viewPlan (p : Plan) : Store Slot Value
  | .mode => .mode p.mode
  | .body => .body p.body
  | .keys => .columns p.keys
  | .exposed => .columns p.exposed
  | .producer => .name p.produces
  | .consumer => .name p.reads

def layout (b : Body) (g : Finset Col) (x : Mode × Names) : Store Slot Value
  | .mode => .mode x.1
  | .body => .body b
  | .keys => .columns (g ∪ free b)
  | .exposed => .columns (free b)
  | .producer | .consumer => .name x.2

def choices (b : Body) (pool : List Names) :=
  (pool.filter (available b)).flatMap fun n => [(Mode.cte,n),(.subquery,n)]

def shape (b : Body) (g : Finset Col) (pool : List Names) :=
  table fields (choices b pool) (layout b g)

theorem forward (b : Body) (g : Finset Col) (pool : List Names) (p : Plan) :
    Holds (viewPlan p) (shape b g pool) ↔ legal b g pool.toFinset p := by
  have required (x : Mode × Names) : (∀ k ∈ fields, viewPlan p k = layout b g x k) ↔
      p = build b g x.1 x.2 := by
    have same : g ∪ PropertyOptions.additions g (free b) = g ∪ free b := by
      ext; simp [PropertyOptions.additions]
    cases p
    simp [fields,viewPlan,layout,build,Plan.mk.injEq,same]
  rw [shape,table_iff,← PropertyOptions.Lift.exact b g pool.toFinset p]
  simp only [required,choices,List.mem_flatMap,List.mem_filter,List.mem_cons,List.not_mem_nil,
    or_false,options,Finset.mem_union,Finset.mem_image,Finset.mem_filter,List.mem_toFinset]
  constructor
  · rintro ⟨x,⟨n,ok,rfl|rfl⟩,rfl⟩
    · exact Or.inl ⟨n,ok,rfl⟩
    · exact Or.inr ⟨n,ok,rfl⟩
  · rintro (⟨n,ok,rfl⟩|⟨n,ok,rfl⟩)
    · exact ⟨_,⟨n,ok,Or.inl rfl⟩,rfl⟩
    · exact ⟨_,⟨n,ok,Or.inr rfl⟩,rfl⟩

def unchangedBody : Permit Slot Value := fun k _ => k != Slot.body
def patch (b : Body) (g : Finset Col) (p : Plan) :=
  writes (start b g) (record fields (viewPlan p))

theorem exact (b : Body) (g : Finset Col) (pool : List Names) (p : Plan) :
    patch b g p ∈ derive (start b g) unchangedBody (shape b g pool) ↔
      legal b g pool.toFinset p := by
  have all : ∀ k, k ∈ fields := by intro k; cases k <;> simp [fields]
  have diff : Diff (start b g) (viewPlan p) (patch b g p) := by
    intro e; simp [patch,writes,record_mem,all]
  have bad : ¬Holds (start b g) (shape b g pool) := by
    rw [shape,table_iff]
    rintro ⟨x,_,h⟩
    have no := h .mode (all _)
    cases no
  rw [shape,target_iff _ _ _ all _ _ _ diff]
  change (¬Holds (start b g) (shape b g pool) ∧ Allowed unchangedBody (patch b g p) ∧
    Holds (viewPlan p) (shape b g pool)) ↔ _
  rw [forward]
  refine ⟨fun h => h.2.2,fun valid => ⟨bad,?_,valid⟩⟩
  intro e he
  have keep : p.body = b := valid.2.2.2.2.2.2.2.1
  obtain ⟨eq,ne⟩ := (diff e).mp he
  simp only [unchangedBody,bne_iff_ne]
  intro moved
  apply ne
  rw [← eq,moved]; simp [start,viewPlan,keep]

end Lifting

#check Grouping.forward
#print axioms Grouping.forward
#check Grouping.keys_exact
#print axioms Grouping.keys_exact
#check Lifting.forward
#print axioms Lifting.forward
#check Lifting.exact
#print axioms Lifting.exact

end PostSQLFix.Derivation
