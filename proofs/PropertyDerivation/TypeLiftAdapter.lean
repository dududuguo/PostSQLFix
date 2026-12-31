import DeriveStructure
set_option autoImplicit false
namespace PostSQLFix.Derivation.MySQL
open PropertyOptions.Types

/- Keep an entire accepted row until authorization. An omitted cast is
   allowed only when the original argument can be used unchanged. -/
def rows (s : Sig) (accepted : List Sig) (templates : List Template) (casts : Finset String) :=
  if s ∈ accepted then [] else
  (Typing.signatures s accepted templates).filter fun w => s.ty == w.2 || decide (w.2 ∈ casts)

theorem row_exact (s : Sig) (a : List Sig) (ts : List Template) (cs : Finset String)
    (p : Finset Typing.Instance) :
    (∃ w ∈ rows s a ts cs, Pair.changes (none,s.ty) w = p) ↔ p ∈ Typing.candidates s a ts cs := by
  rw [Typing.exact]
  by_cases good : s ∈ a
  · simp [rows,good]
  rw [rows, if_neg good]
  simp only [List.mem_filter,Typing.member,Bool.or_eq_true,beq_iff_eq,
             decide_eq_true_eq,good,not_false_eq_true,true_and]
  constructor
  · rintro ⟨⟨r,t⟩,⟨h,cast⟩,rfl⟩
    refine ⟨?_,_,h,rfl⟩
    cases r <;> by_cases eq : s.ty = t <;> simp_all [Pair.changes,Typing.allowed]
  · rintro ⟨can,w,h,rfl⟩
    refine ⟨w,⟨h,?_⟩,rfl⟩
    by_cases eq : s.ty = w.2
    · exact Or.inl eq
    · have mem : Sum.inr w.2 ∈ Pair.changes (none,s.ty) w := by simp [Pair.changes,eq]
      exact Or.inr (of_decide_eq_true (can _ mem))

/-- Duplicate catalog rows are harmless. Different renderer IDs remain distinct. -/
def sole {α : Type} [DecidableEq α] : List α → Option α
  | [] => none
  | h::t => if t.all (· == h) then some h else none

theorem unique_row {α : Type} [DecidableEq α] (xs : List α) (x : α) :
    sole xs = some x ↔ x ∈ xs ∧ ∀ y ∈ xs, y = x := by
  cases xs with
  | nil => simp [sole]
  | cons h t =>
    simp only [sole,List.all_eq_true,beq_iff_eq]
    constructor
    · split
      · next all => rintro eq; cases eq; simpa using all
      · simp
    · rintro ⟨_,all⟩
      have eq := all h (by simp)
      subst h
      rw [if_pos (fun y hy => all y (List.mem_cons_of_mem _ hy))]

namespace Lift
open PropertyOptions.Lift
open Contracts.Lift (Col)

theorem same_keys (b : Body) (g : Finset Col) (n : Names) :
    (build b g .subquery n).keys = g ↔ free b ⊆ g := by
  have eq : (build b g .subquery n).keys = g ∪ free b := by
    ext; simp [build, PropertyOptions.additions]
  rw [eq, Finset.union_eq_left]

/-- SQL emits a derived source only, never inventing a new grouping key.
    The caller has already excluded names occupied in the enclosing SQL. -/
def names (b : Body) (g : Finset Col) (pool : List Names) :=
  if free b ⊆ g then pool.filter (available b) else []

theorem subquery_exact (b : Body) (g : Finset Col) (pool : List Names) (p : Plan) :
    (∃ n ∈ names b g pool, build b g .subquery n = p) ↔
    Lifting.patch b g p ∈ derive (Lifting.start b g) Lifting.unchangedBody (Lifting.shape b g pool)
    ∧ p.mode = .subquery ∧ p.keys = g := by
  rw [Lifting.exact,← PropertyOptions.Lift.exact b g pool.toFinset p]
  simp only [PropertyOptions.Lift.options,Finset.mem_union,Finset.mem_image,Finset.mem_filter,List.mem_toFinset]
  constructor
  · rintro ⟨n,ok,rfl⟩
    by_cases h : free b ⊆ g
    · rw [names,if_pos h,List.mem_filter] at ok
      exact ⟨Or.inr ⟨n,ok,rfl⟩,rfl,(same_keys ..).mpr h⟩
    · simp [names,h] at ok
  · rintro ⟨(⟨n,_,rfl⟩|⟨n,ok,rfl⟩),mode,keys⟩
    · cases mode
    · exact ⟨n,by rw [names,if_pos ((same_keys ..).mp keys),List.mem_filter]; exact ok,rfl⟩

theorem no_split (b : Body) (g : Finset Col) (n : Names) :
    let p := build b g .subquery n
    p.reads = p.produces ∧ p.exposed = free b ∧ p.body = b := by
  exact ⟨rfl,rfl,rfl⟩

end Lift

private def typeVectors : IO Unit := do
  let s : Sig := ⟨"f","num",([],["path"])⟩
  let tmpl : Template := ⟨"A","g",(["unit"],[])⟩
  let alt : Template := {tmpl with id := "B"}
  let targets := [s,{s with ty := "json"},⟨"g","num",tmpl.rest⟩,⟨"g","json",tmpl.rest⟩,
                  ⟨"f","json",(["path"],[])⟩,⟨"g","json",([],["unit"])⟩]
  for i in [:64] do
    for j in [:8] do
      let a := targets.zipIdx.filterMap fun z => if i.testBit z.2 then some z.1 else none
      let ts := ([tmpl,alt].zipIdx.filter fun z => j.testBit z.2).map Prod.fst
      let cs : Finset String := if j.testBit 2 then {"json"} else ∅
      let picked := (rows s a ts cs).map fun r =>
        (r.1.map Template.id |>.getD "-") ++ "/" ++ r.2
      IO.println s!"typed {i} {j} {String.intercalate "," picked}."

open PropertyOptions.Lift Contracts.Lift in
private def liftVectors : IO Unit := do
  let a : Col := ⟨.left,"k"⟩
  let v : Col := ⟨.right,"v"⟩
  for i in [:4] do
    for j in [:4] do
      let cols (n : Nat) := ([a,v].zipIdx.filter fun z => n.testBit z.2).map Prod.fst
      let b : Body := ⟨⟨"s","t",.inner,"id","id",[]⟩,(.sum,v),[("add",cols i)],(.avg,"out")⟩
      let pool := [("s","x"),("t","x"),("","x"),("z",""),("z","k"),("z","v"),("u","y")]
      let out := (Lift.names b (cols j).toFinset pool).map fun n => n.1 ++ "/" ++ n.2
      IO.println s!"lifting {i} {j} {String.intercalate "," out}."

#check row_exact
#print axioms row_exact
#check unique_row
#print axioms unique_row
#check Lift.same_keys
#print axioms Lift.same_keys
#check Lift.subquery_exact
#print axioms Lift.subquery_exact
#check Lift.no_split
#print axioms Lift.no_split
#eval typeVectors
#eval liftVectors
end PostSQLFix.Derivation.MySQL
