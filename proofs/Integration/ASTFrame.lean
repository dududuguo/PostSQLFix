import StructuralRefinement

set_option autoImplicit false

/- Slots are addressed by the SQLGlot argument path, including list indices
   and query-block boundaries. A slot may contain a whole authorized subtree
   (e.g. a JOIN chain). An absent subtree has an empty token sequence. -/
namespace Structural.AST
open AbstractAC

abbrev Path := List (String × Option Nat)
abbrev Tokens := List String
abbrev Cell := Path × Tokens
abbrev Tree := List Cell

structure Edit where
  rule : String
  index : Nat
  path : Path
  expected : Tokens
  replacement : Tokens
  deriving DecidableEq

def contract : Contract Tree Edit Nat (Option Cell) where
  read q l := q[l]?
  grant q o := q[o.index]? = some (o.path,o.expected) ∧ o.expected ≠ o.replacement
  writable _ o l := l = o.index
  effect q o t := q[o.index]? = some (o.path,o.expected) ∧ t[o.index]? = some (o.path,o.replacement)
  keep _ o t := t[o.index]? = some (o.path,o.replacement)

/-- Compare every slot. An unmatched suffix is itself a difference. -/
def diff (q t : Tree) :=
  (List.range (max q.length t.length)).filter (fun l => q[l]? != t[l]?)

def checks : LocalChecks Tree Edit Nat where
  changes := diff
  granted q o := o.expected != o.replacement && q[o.index]? == some (o.path,o.expected)
  writes _ o l := o.index == l
  applyOK q o t :=
    q[o.index]? == some (o.path,o.expected) && t[o.index]? == some (o.path,o.replacement)
  holds _ o t := t[o.index]? == some (o.path,o.replacement)

theorem diff_iff (q t : Tree) (l : Nat) : l ∈ diff q t ↔ q[l]? ≠ t[l]? := by
  simp only [diff,List.mem_filter,List.mem_range,bne_iff_ne]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  by_contra e
  have lim := Nat.le_of_not_gt e
  exact h ((List.getElem?_eq_none ((le_max_left _ _).trans lim)).trans
    (List.getElem?_eq_none ((le_max_right _ _).trans lim)).symm)

theorem laws : RuleLaws contract checks where
  separates := fun _ _ => List.ext_getElem?
  diff := diff_iff
  menu := by intro q o; simp [contract,checks,and_comm]
  mask := by intro q o l; simp only [contract,checks,beq_iff_eq]; exact eq_comm
  action := by intro q o t; simp [contract,checks]
  post := by intro q o t; simp [contract,checks]

/-- The operational walk has a finite, source-derived permission relation.
    Any different cell needs its exact index and both values. -/
def compare (q t : Tree) (allowed : Nat → Cell → Cell → Bool) :=
  (diff q t).all fun l =>
    match q[l]?,t[l]? with
    | some a,some b => a.1 == b.1 && allowed l a b
    | _,_ => false

theorem compare_iff (q t : Tree) (allowed : Nat → Cell → Cell → Bool) :
    compare q t allowed = true ↔
      ∀ l, q[l]? ≠ t[l]? → ∃ a b, q[l]? = some a ∧ t[l]? = some b ∧
        a.1 = b.1 ∧ allowed l a b = true := by
  simp only [compare,List.all_eq_true,diff_iff]
  apply forall_congr'
  intro l
  apply forall_congr'
  intro _
  cases q[l]? <;> cases t[l]? <;> simp

variable {F K D : Type} [DecidableEq K] [DecidableEq F]
variable (s : Schema Tree F Edit Nat K) (rows : List (String × Tree)) (x : Job Tree)
variable (ev : DialectAcceptance.Evidence D) (log : SelectSQL.Log D)

def covers (p : Plan Tree Edit) (l : Nat) (before after : Cell) : Bool :=
  p.any fun a => a.op.index == l && (a.op.path,a.op.expected) == before &&
    (a.op.path,a.op.replacement) == after

omit [DecidableEq F] in
theorem plan_delta (k : Guarantees.Kernel) (q t : Tree) (p : Plan Tree Edit)
    (ok : Check.plan (check s checks) q t p = true) : compare q t (covers p) = true := by
  have comp := k.composition _ _ _ _ _ _ (ruleRefinement s laws)
  have legal := (comp.exactPlan _ _ _).mp ok
  apply (compare_iff ..).mpr
  intro l h
  obtain ⟨pre,a,rest,eq,w,_,last⟩ := comp.netFrame _ _ _ ok l h
  have localOK := legal.2.2.1 pre a rest eq
  have old : q[a.op.index]? = some (a.op.path,a.op.expected) := localOK.1.1.1
  have new : t[a.op.index]? = some (a.op.path,a.op.replacement) := by
    have hw : l = a.op.index := w.1
    subst l
    exact last.symm.trans localOK.2.1.2
  have hw : l = a.op.index := w.1
  subst l
  refine ⟨_,_,old,new,rfl,List.any_eq_true.mpr ⟨a,by rw [eq]; simp,?_⟩⟩
  simp

/-- No rule, adapter, completeness or parser-law premise remains at this
    boundary. Parsed trees and schema observations are the trusted inputs. -/
def AllTrees {D : Type} (driver : DialectAcceptance.Evidence D) : Prop :=
  ∀ {F K : Type} [DecidableEq K] [DecidableEq F]
    (s : Schema Tree F Edit Nat K) (rows : List (String × Tree)) (x : Job Tree)
    (log : SelectSQL.Log D), Verified s (observations rows) x contract checks driver log

theorem allTrees (generic : All ev) : AllTrees ev :=
  fun s rows x log => generic s (observations rows) x contract checks log laws

/-- No constant, operator or subtree can change without a committed grant.
    Both parse observations may come from outside Lean. -/
theorem protected_slot (h : AllTrees ev) (xs : List (Offer Tree F Edit)) (sql : String)
    (ok : run s (observations rows) x contract checks ev log xs = some sql)
    (l : Nat) (locked : ∀ q o, Granted s q o → ¬Writable s q o l) :
    ∃ t, (sql,t) ∈ rows ∧ x.root[l]? = t[l]? := by
  obtain ⟨_,_,_,q,es,_,parsed,_,frame,_⟩ :=
    ((h s rows x log).publish xs sql ok).1
  refine ⟨q,parsed.1,?_⟩
  by_contra diff
  obtain ⟨a,_,op,_,_,_,grant,_,write⟩ := frame l diff
  exact locked _ _ grant write

end Structural.AST
