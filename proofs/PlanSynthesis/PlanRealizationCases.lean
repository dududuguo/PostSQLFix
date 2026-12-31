import PlanRealization
import AbstractWork.Mixed

/-!
One end-to-end instance using the independent, frozen Mixed specification.
These are small CQS observations, not a parser or an SQL execution model.
-/
set_option autoImplicit false
namespace PostSQLFix.PlanRealization.Cases
open AbstractAC AbstractAC.Mixed AbstractAC.Mixed.Op
open AbstractWork.MixedProof (localLaws)
open AbstractWork.Comp renaming Step → LocalStep
open AbstractAC.PlanSpec (last)
open PlanComposition (close)

def change (x : Query) : Op → Query
  | .add => {x with joined := true}
  | .bind => {x with expr := .bound}
  | .cast | .preexistingCast => {x with expr := .typed}
  | .redirect => {x with role := !x.role}

def rules : Generator Op Query Op where
  op := id
  needs
    | .add => ∅
    | .bind | .redirect => {{.add}}
    | .cast | .preexistingCast => {{.bind}}
  next x i := {change x i}

/-- Derive the result of a local action using its effect and its own frame. -/
theorem unique_step (root x y : Query) (i : Op) (step : LocalStep spec root x ⟨i,y⟩) :
    y = change x i := by
  obtain ⟨_,eff,frame,_⟩ := step
  have src := frame .source
  have owner := frame .owner
  have value := frame .value
  have pred := frame .predicate
  obtain ⟨joined,role,expr,filter⟩ := y
  cases i <;> simp [spec, Mixed.read,change] at eff src owner value pred ⊢ <;> try grind
  cases h : x.role <;> cases role <;> simp_all

theorem covers (root : Query) (U : Finset Op) : Covers spec rules root U := by
  intro i _ x y step
  exact Finset.mem_singleton.mpr (unique_step root x y i step)

theorem justified (U : Finset Op) : Justified spec rules q U := by
  have source : ∀ k ∈ U, ∀ x y, LocalStep spec q x ⟨k,y⟩ →
      ¬x.joined = true → y.joined = true → k ∈ ({add} : Finset Op) := by
    intro k _ x y st hx hy
    rw [unique_step q x y k st] at hy
    cases k <;> simp_all [change]
  have expr : ∀ k ∈ U, ∀ x y, LocalStep spec q x ⟨k,y⟩ →
      ¬x.expr = Expr.bound → y.expr = Expr.bound → k ∈ ({bind} : Finset Op) := by
    intro k _ x y st hx hy
    rw [unique_step q x y k st] at hy
    cases k <;> simp_all [change]
  intro i _ group hg
  cases i <;> simp [rules] at hg <;> subst group
  · exact ⟨fun x => x.joined = true, by decide, fun _ _ h => h.2.1.1,source⟩
  · exact ⟨fun x => x.expr = Expr.bound, by decide, fun _ _ h => h.2.1.1,expr⟩
  · exact ⟨fun x => x.joined = true, by decide, fun _ _ h => h.2.1.1,source⟩
  · exact ⟨fun x => x.expr = Expr.bound, by decide, fun _ _ h => h.2.1.1,expr⟩

def chain : Finset Op := {add,bind,Op.cast}
def path : Trace Op Query := [(add,j),(bind,b),(Op.cast,t)]
def reaches (x y : Query) : Final Query Op := fun p => last x p == y

theorem singletons_and_chain :
    possible rules checks q (reaches q t) {add} = false ∧
    possible rules checks q (reaches q t) {bind} = false ∧
    possible rules checks q (reaches q t) {Op.cast} = false ∧
    realize rules checks q chain = {path} := by
  decide

theorem exact_chain (w : Trace Op Query) :
    Realizes spec rules.op q t chain w ↔ w = path := by
  rw [← realization_exact (c := checks) localLaws (covers q chain)
    (justified chain) (Finset.Subset.refl _), singletons_and_chain.2.2.2,
    Finset.mem_singleton]
  exact and_iff_left_of_imp (by rintro rfl; rfl)

def targetTable := joint rules checks q chain [] (reaches q t)

/-- Only the joint plan reaches t. This is a final-state test, not a
    requirement that every prefix already be executable. -/
theorem joint_chain :
    targetTable.rows = {chain} ∧ close targetTable {bind} = some chain := by
  decide

theorem mixed_exact (S : Finset Op) :
    S ∈ targetTable.rows ↔ S ⊆ chain ∧ Feasible spec rules.op q [] (reaches q t) S :=
  joint_exact [] (reaches q t) localLaws (covers q chain) (justified chain)

/-- Both orders obey the prerequisites. Only one preserves the bound role,
    even though their final query and the chosen occurrences are identical. -/
def flipped := change j redirect
def beforeBind : Trace Op Query := [(add,j),(redirect,flipped),(bind,r)]
def afterBind : Trace Op Query := [(add,j),(bind,b),(redirect,r)]

theorem order_matters :
    ids beforeBind = ids afterBind ∧
    last q (script rules.op beforeBind) = last q (script rules.op afterBind) ∧
    Ready rules {add} bind ∧ Ready rules {add} redirect ∧
    realize rules checks q {add,bind,redirect} = {beforeBind} ∧
    Check.plan checks q r (script rules.op afterBind) = false := by
  decide

/-- The first operation can never create authority for preexistingCast. -/
theorem no_new_authority :
    realize rules checks q {add,bind,preexistingCast} = ∅ ∧
    Check.plan checks b t late = true := by
  decide

/-- Two occurrences of the same operator cannot be collapsed into one. -/
def twice : Generator Bool Query Op :=
  ⟨fun _ => redirect,fun _ => ∅,fun x _ => {change x redirect}⟩

theorem multiplicity :
    possible twice checks j (reaches j j) {true,false} = true ∧
    possible twice checks j (reaches j j) {true} = false ∧
    ([(true,flipped),(true,j)] : Trace Bool Query) ∉ realize twice checks j {true} := by
  decide

/-- An unjustified dependency can erase a legal trace. A generator with a
    missing local outcome loses the same trace even with valid dependencies. -/
def cyclic : Generator Op Query Op :=
  {rules with needs := fun i => if i == add then {{bind}} else rules.needs i}
def missingResult : Generator Op Query Op :=
  {rules with next := fun x i => if i == bind then ∅ else rules.next x i}

theorem two_losses :
    Realizes spec rules.op q t chain path ∧
    realize cyclic checks q chain = ∅ ∧ realize missingResult checks q chain = ∅ ∧
    ¬Justified spec cyclic q chain ∧ ¬Covers spec missingResult q chain := by
  have ok := (exact_chain path).mpr rfl
  have noCycle : realize cyclic checks q chain = ∅ := by decide
  have noResult : realize missingResult checks q chain = ∅ := by decide
  refine ⟨ok,noCycle,noResult,?_,?_⟩
  · intro hj
    have hit := complete localLaws (g := cyclic) (s := spec) (U := chain)
      (by exact covers q chain) hj (Finset.Subset.refl _) (w := path) (t := t) ok
    simp [noCycle] at hit
  · intro hc
    have hit := complete localLaws hc (by exact justified chain) (Finset.Subset.refl _)
      (w := path) (t := t) ok
    simp [noResult] at hit

/-- Two distinct supplier occurrences expose the same abstract source.
    The specification only tests visibility, not the meaning of an FK path. -/
def alternatives : Generator (Option Bool) Query Op where
  op i := if i.isSome then add else bind
  needs i := if i.isSome then ∅ else {{some true,some false}}
  next x i := {change x (if i.isSome then add else bind)}

def bothRoutes := joint alternatives checks q {none,some true,some false} [] (reaches q b)

theorem disjunctive :
    bothRoutes.rows = {{none,some true},{none,some false}} ∧
    close bothRoutes {none} = some {none} ∧
    possible alternatives checks q (reaches q b) {none} = false := by
  decide

/-- From b both actions are already enabled. Each ordering can separately
    witness one test. Conjoining two existential answers would be unsound. -/
def freeOrder : Generator Op Query Op := {rules with needs := fun _ => ∅}
def starts (i : Op) : Final Query Op := fun p => p.head?.map Atom.op == some i

theorem same_witness :
    possible freeOrder checks b (starts Op.cast) {Op.cast,redirect} = true ∧
    possible freeOrder checks b (starts redirect) {Op.cast,redirect} = true ∧
    possible freeOrder checks b (fun p => starts Op.cast p && starts redirect p)
      {Op.cast,redirect} = false := by
  decide

/-- Changing the goal changes what is forced. There is no hidden instruction
    to require the full repair when asking for an intermediate binding. -/
theorem intermediate_goal :
    close (joint rules checks q chain [] (reaches q b)) {bind} = some {add,bind} ∧
    close targetTable {bind} = some {add,bind,Op.cast} ∧
    close targetTable {redirect} = none := by
  decide

#check unique_step
#check covers
#check justified
#check singletons_and_chain
#check exact_chain
#check joint_chain
#check mixed_exact
#check order_matters
#check no_new_authority
#check multiplicity
#check two_losses
#check disjunctive
#check same_witness
#check intermediate_goal
#print axioms unique_step
#print axioms covers
#print axioms justified
#print axioms singletons_and_chain
#print axioms exact_chain
#print axioms joint_chain
#print axioms mixed_exact
#print axioms order_matters
#print axioms no_new_authority
#print axioms multiplicity
#print axioms two_losses
#print axioms disjunctive
#print axioms same_witness
#print axioms intermediate_goal

end PostSQLFix.PlanRealization.Cases
