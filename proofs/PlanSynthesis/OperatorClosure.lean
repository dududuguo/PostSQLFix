import PropertyOptions
import BindingOptions
import Proofs.Ext.Targets
import Proofs.Contracts.Batch

/-!
Completeness relative to the paper's edit scopes. An operator step here is
a structural edit. Only results about gate include the frozen acceptance
test. No result assumes a fair proposer or a successful database execution.

To replay, use the pinned v4.29.1 environment of the already built
dialect/postsqlfix_statements project. Compile BindingOptions.lean and
PropertyOptions.lean with lean -o into a separate output directory, add
that directory to LEAN_PATH and check this file with -DwarningAsError=true.
-/
set_option autoImplicit false
namespace PostSQLFix.OperatorClosure

/-- With one outstanding violation, the current gate has no intermediate
commit. A passing plan for a clean candidate suffices, for every history. -/
theorem last_error {Q Key Op Hint : Type} [DecidableEq Key] [DecidableEq Op]
    (e : Env Q Key Op Hint) (s : State Q Key) (t : Q) (h : Hint) (one : s.V.card = 1) :
    (∃ L u, gate e s (.candidate t h) = .accept L u) ↔
      e.analyze t = some ∅ ∧ ∃ L ∈ e.enumerate s.q t h, Pass e s.q t L := by
  constructor
  · rintro ⟨L,u,hg⟩
    obtain ⟨_,_,w,he,ha,lt,_,hm,hp,_⟩ := Proofs.gate_eq_accept e hg
    cases he
    have z : w = ∅ := Finset.card_eq_zero.mp (by omega)
    exact ⟨z ▸ ha, L,hm,hp⟩
  · rintro ⟨ha,hp⟩
    obtain ⟨L, hg⟩ := Proofs.gate_accepts_of e ha (by simp [one]) (by simp) hp
    exact ⟨L,_,hg⟩

namespace Grouping
open PropertyOptions.Group

/-- Only the diagnosed add_group operator, without changes to SELECT or HAVING. -/
inductive Steps (q : Block) : Nat → Block → Prop
  | start : Steps q 0 q
  | addKey {n : Nat} {u : Block} {k : Attr} :
      Steps q n u → k ∈ options u → Steps q (n+1) (add u k)

def put (q : Block) (s : Finset Attr) := {q with keys := q.keys ∪ s}

private theorem insert_eq (q : Block) (s : Finset Attr) (k : Attr) :
    put q (insert k s) = add (put q s) k := by
  simp [put, add, Finset.union_insert]

/-- Every subset of the initially missing keys is attainable. Each
remaining key stays enabled independently of which subset was chosen. -/
theorem realize (q : Block) (s : Finset Attr) (sub : s ⊆ options q) :
    Steps q s.card (put q s) ∧ options (put q s) = options q \ s := by
  induction s using Finset.induction_on with
  | empty => simpa [put] using (Steps.start (q := q))
  | @insert k s fresh ih =>
    obtain ⟨hstep, hleft⟩ := ih (fun _ hi => sub (Finset.mem_insert_of_mem hi))
    have hk : k ∈ options (put q s) := by
      rw [hleft, Finset.mem_sdiff]
      exact ⟨sub (Finset.mem_insert_self k s), fresh⟩
    rw [insert_eq, Finset.card_insert_of_notMem fresh]
    exact ⟨hstep.addKey hk, by rw [remaining _ _ hk, hleft, Finset.sdiff_insert]⟩

/-- No other state can be reached. Repeated uses of a key count once. -/
theorem reachable (q t : Block) (n : Nat) :
    Steps q n t ↔ ∃ s ⊆ options q, n = s.card ∧ t = put q s := by
  constructor
  · intro h
    induction h with
    | start => exact ⟨∅, by simp, by simp, by simp [put]⟩
    | @addKey n u k _ hk ih =>
      obtain ⟨s,hs,rfl,rfl⟩ := ih
      rw [(realize q s hs).2, Finset.mem_sdiff] at hk
      exact ⟨insert k s, Finset.insert_subset hk.1 hs,
        (Finset.card_insert_of_notMem hk.2).symm, (insert_eq q s k).symm⟩
  · rintro ⟨s,hs,rfl,rfl⟩
    exact (realize q s hs).1

/-- Closure under composing two legal batches, including the residual set. -/
theorem compose (q : Block) (s t : Finset Attr) (hs : s ⊆ options q)
    (ht : t ⊆ options (put q s)) :
    Disjoint s t ∧ s ∪ t ⊆ options q ∧ put (put q s) t = put q (s ∪ t) ∧
      options (put (put q s) t) = options q \ (s ∪ t) := by
  rw [(realize q s hs).2] at ht
  have h : s ∪ t ⊆ options q := Finset.union_subset hs
    (fun _ hmem => (Finset.mem_sdiff.mp (ht hmem)).1)
  have he : put (put q s) t = put q (s ∪ t) := by simp [put, Finset.union_assoc]
  exact ⟨Finset.disjoint_left.mpr fun _ a b => (Finset.mem_sdiff.mp (ht b)).2 a,
         h, he, he.symm ▸ (realize q (s ∪ t) h).2⟩

/-- Among all runs, characterize the clean endpoint by the original block
alone. This is uniqueness for the GROUP BY key set, not for SQL text. -/
theorem normal_form (q t : Block) (n : Nat) :
    (Steps q n t ∧ ∀ c, holds t c) ↔
      n = (options q).card ∧ t = put q (options q) := by
  have done_iff (u : Block) : (∀ c, holds u c) ↔ options u = ∅ := by
    by_cases active : u.hasAgg = true ∨ u.keys ≠ ∅
    · simp only [holds, active, true_implies, options, if_true, PropertyOptions.additions,
        Finset.sdiff_eq_empty_iff_subset, Finset.subset_iff, Finset.mem_union]
    · simp [options, holds, active]
  rw [done_iff, reachable]
  constructor
  · rintro ⟨⟨s,hs,rfl,rfl⟩,hc⟩
    rw [(realize q s hs).2, Finset.sdiff_eq_empty_iff_subset] at hc
    rw [Finset.Subset.antisymm hs hc]
    exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨⟨options q, Finset.Subset.rfl, rfl, rfl⟩,
      by rw [(realize q _ Finset.Subset.rfl).2]; simp⟩

/-- Closure of batches does not imply closure of singleton edits. -/
theorem not_single (q : Block) (many : 1 < (options q).card) :
    Steps q (options q).card (put q (options q)) ∧ ¬ Steps q 1 (put q (options q)) := by
  have done := (normal_form q (put q (options q)) (options q).card).mpr ⟨rfl, rfl⟩
  refine ⟨done.1, fun one => ?_⟩
  have h := ((normal_form q _ 1).mp ⟨one,done.2⟩).1
  omega

end Grouping

namespace Casts

/- One operator application, a fixed function, a finite set I of argument
positions. At each position the dialect permits a set of direct casts.
No cast chaining, changes of function, or insertion/deletion of arguments. -/
variable {I : Type} [Fintype I] [DecidableEq I]

def diff (s t : I → String) : Finset I := Finset.univ.filter fun i => s i ≠ t i
def write (s : I → String) (p : Finset I) (a : I → String) : I → String :=
  fun i => if i ∈ p then a i else s i

/-- Exactly which target signatures can be realized with at most w
simultaneous casts? w counts edited operands, not proposals. -/
theorem width (s t : I → String) (allowed : I → Finset String) (w : Nat) :
    (∃ (p : Finset I) (a : I → String), p.card ≤ w ∧
       (∀ i ∈ p, a i ∈ allowed i) ∧ write s p a = t) ↔
    (diff s t).card ≤ w ∧ ∀ i ∈ diff s t, t i ∈ allowed i := by
  constructor
  · rintro ⟨p,a,hp,ha,rfl⟩
    have sub : diff s (write s p a) ⊆ p := by
      intro i hi
      by_contra hn
      simp [diff, write, hn] at hi
    exact ⟨(Finset.card_le_card sub).trans hp, fun i h =>
      by simpa [write, sub h] using ha i (sub h)⟩
  · rintro ⟨hsize,hcast⟩
    refine ⟨diff s t,t,hsize,hcast,?_⟩
    funext i
    by_cases h : s i = t i <;> simp [write, diff, h]

/- A synthetic binary call with one accepted signature.
true and false index the first and second operand. This is a witness about
the rule R_gamma,3, not a claim about any database's built-in functions.
Both test environments use the unchanged gate, analyzer, and plan check. -/
namespace Pair
open PropertyOptions.Types
abbrev Args := Bool → String
def start : Args := fun _ => "text"
def goal : Args := fun i => if i then "numeric" else "integer"
def site (s : Args) (i : Bool) : Sig :=
  ⟨"f",s i,if i then ([],[s false]) else ([s true],[])⟩
def config (i : Bool) : Dialect := ⟨{site goal i}, {goal i}, ∅⟩

def issues (s : Args) : Finset Unit := if s = goal then ∅ else {()}

def raw (s : Args) : Finset Bool :=
  Finset.univ.filter fun i => s i ≠ goal i ∧ goal i ∈ (config i).casts

def alone (s : Args) : Finset Bool :=
  (raw s).filter fun i => Edit.cast (goal i) ∈ options (config i) (site s i)

def env (pool : Args → Finset Bool) : Env Args Unit Bool Unit where
  analyze q := some (issues q)
  candidateOps := pool
  enumerate s t _ := [diff s t]
  planCheck s t p := decide (write s p goal = t)

def initState : State Args Unit := ⟨start, issues start, ∅⟩

/-- Each operand can be cast, but neither cast alone resolves the call. -/
theorem no_intermediate :
    raw start = {true,false} ∧ alone start = ∅ ∧
    (∀ i, gate (env raw) initState (.candidate (write start {i} goal) ()) =
      .reject .noProgress) := by
  refine ⟨by decide, by decide, ?_⟩
  intro i
  cases i <;> decide

/-- Filtering by individual success loses a valid two-site plan.
Only the operator pool differs. Neither gate relaxes strict descent. -/
theorem joint :
    gate (env alone) initState (.candidate goal ()) = .reject .noPlan ∧
    gate (env raw) initState (.candidate goal ()) =
      .accept {true,false} ⟨goal,∅,{()}⟩ := by decide

end Pair
end Casts

namespace Source
open BindingOptions ScopeCTE.Scope

/-- An alias already owned in the current block cannot gain a column
by adding another source. A new, previously unavailable reference can
be supplied by the same extension. This is a structural composition,
not permission to commit the intermediate query. -/
theorem depends_on_join (b : Block) (outer : Context) (r t : Ref)
    (p : Path) (ps : List Path)
    (bad : ¬ Binds (b :: outer) r) (owned : hits b r.1 ≠ [])
    (absent : ¬ Binds (b :: outer) t) (fresh : hits b t.1 = [])
    (supplied : t ∈ exports p.added) :
    t ∉ (options b outer r ps).1 ∧ p ∉ (options b outer r ps).2 ∧
      t ∈ (options (b ++ p.added) outer r []).1 := by
  have stays : ¬ Binds ((b ++ p.added) :: outer) r :=
    fun h => owned (((append_iff b p.added outer r bad).mp h).1)
  rw [(options_exact _ _ _ _).1, (options_exact _ _ _ _).2,
      (options_exact _ _ _ _).1]
  exact ⟨fun h => absent h.2, fun h => stays h.2.2, stays,
         (append_iff b p.added outer t absent).mpr ⟨fresh,supplied⟩⟩

/-- With the column name fixed, no singleton works here. Both routes can
provide the target after insertion, even though neither qualifies alone. -/
theorem district :
    let openExample := options Example.orders [] Example.wrongOwner [Example.buyer,Example.seller]
    openExample.1.filter (fun t => t.2 == Example.wrongOwner.2) = [] ∧
    openExample.2 = [] ∧
    [Example.buyer,Example.seller].all (fun p =>
      (visible [Example.orders ++ p.added]).contains Example.wanted) = true := by
  decide
end Source

namespace Lift
open PostSQLFix.Contracts.Lift

/- A change to the left JOIN operand at the same witnessed site.
It must have its own authority. The lift never grants it. -/
def onInput (q : Nested) (k : String) : Nested := {q with src := {q.src with leftKey := k}}
def onOutput (t : Lifted) (k : String) : Lifted := {t with src := {t.src with leftKey := k}}

/-- The two structural operations commute. A lift-only checker still
rejects a net change to the original JOIN endpoint. -/
theorem frame (q : Nested) (t : Lifted) (k : String) (ok : check q t = true) :
    construct (onInput q k) t.cte t.exportName = onOutput t k ∧
    check (onInput q k) (onOutput t k) = true ∧
    (check q (onOutput t k) = true ↔ k = q.src.leftKey) := by
  have he := (Bool.and_eq_true _ _).mp ok
  have ht : construct q t.cte t.exportName = t := of_decide_eq_true he.2
  have hf := he.1
  refine ⟨?_, ?_, ?_⟩
  · exact congrArg (fun u => onOutput u k) ht
  · have hc : construct (onInput q k) t.cte t.exportName = onOutput t k :=
      congrArg (fun u => onOutput u k) ht
    exact (Bool.and_eq_true _ _).mpr ⟨hf, decide_eq_true hc⟩
  · have hold := (PostSQLFix.Contracts.Lift.Proofs.exactContract q t).mp ok
    rw [PostSQLFix.Contracts.Lift.Proofs.exactContract]
    simp only [Legal, onOutput] at hold ⊢
    have hs := hold.2.2.2.2.2.2.1
    rw [hs]
    constructor
    · rintro ⟨_,_,_,_,_,_,h,_⟩
      exact congrArg Support.leftKey h
    · rintro rfl
      simpa only [hs] using hold

/-- The two possible orders retire different keys first, then meet. -/
theorem example_path :
    before catalog sample = {Key.nesting,missing} ∧
    before catalog (onInput sample "account_id") = {Key.nesting} ∧
    after catalog good = {missing} ∧
    after catalog (onOutput good "account_id") = ∅ ∧
    check sample (onOutput good "account_id") = false ∧
    check (onInput sample "account_id") (onOutput good "account_id") = true := by
  decide
end Lift

#check last_error
#check Grouping.insert_eq
#check Grouping.realize
#check Grouping.reachable
#check Grouping.compose
#check Grouping.normal_form
#check Grouping.not_single
#check Casts.width
#check Casts.Pair.no_intermediate
#check Casts.Pair.joint
#check Source.depends_on_join
#check Source.district
#check Lift.frame
#check Lift.example_path
#print axioms last_error
#print axioms Grouping.insert_eq
#print axioms Grouping.realize
#print axioms Grouping.reachable
#print axioms Grouping.compose
#print axioms Grouping.normal_form
#print axioms Grouping.not_single
#print axioms Casts.width
#print axioms Casts.Pair.no_intermediate
#print axioms Casts.Pair.joint
#print axioms Source.depends_on_join
#print axioms Source.district
#print axioms Lift.frame
#print axioms Lift.example_path

-- Existing results for the fixed two-role, qualifier-only fragment.
#check PostSQLFix.Extensions.Binding.Proofs.solvability
#print axioms PostSQLFix.Extensions.Binding.Proofs.solvability
#check PostSQLFix.Extensions.Binding.Proofs.exactOutputs
#print axioms PostSQLFix.Extensions.Binding.Proofs.exactOutputs
#check PostSQLFix.Extensions.Binding.Proofs.ambiguityWitness
#print axioms PostSQLFix.Extensions.Binding.Proofs.ambiguityWitness
#check PostSQLFix.Contracts.Batch.Proofs.orderIndependent
#print axioms PostSQLFix.Contracts.Batch.Proofs.orderIndependent
#check PostSQLFix.Contracts.Batch.Proofs.factorization
#print axioms PostSQLFix.Contracts.Batch.Proofs.factorization

end PostSQLFix.OperatorClosure
