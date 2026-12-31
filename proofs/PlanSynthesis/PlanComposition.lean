import OperatorClosure
import Mathlib.Data.Finset.Powerset

/-!
Plan composition at ONE committed state. U is the finite set of instances
authorized there, before testing any singleton for progress. Each Boolean
test observes the same proposed joint edit. Conflicts and preservation must
be included when relevant. A test can read the result of a different edit.
The powerset is a finite reference model, not a proposed search algorithm.
Build after BindingOptions, PropertyOptions, OperatorClosure with Lean 4.29.1.
-/
set_option autoImplicit false
namespace PostSQLFix.PlanComposition
variable {Op : Type} [DecidableEq Op]
abbrev Plan (Op : Type) := Finset Op
abbrev Test (Op : Type) := Plan Op → Bool

/-- Include an edit if it can change the test in SOME surrounding plan. -/
def depends (U : Plan Op) (test : Test Op) : Plan Op :=
  U.filter fun o => ∃ p ∈ U.powerset, test p ≠ test (insert o p)

/-- The smallest sufficient set of decisions. A conservative superset is safe. -/
theorem sufficient (U D : Plan Op) (test : Test Op) :
    depends U test ⊆ D ↔ ∀ p ⊆ U, test p = test (p ∩ D) := by
  constructor
  · intro h p
    induction p using Finset.strongInductionOn with
    | _ p ih =>
      intro hp
      by_cases within : p ⊆ D
      · rw [Finset.inter_eq_left.mpr within]
      obtain ⟨o,ho,out⟩ := Finset.not_subset.mp within
      have sub := (Finset.erase_subset o p).trans hp
      have unchanged : test (p.erase o) = test p := by
        by_contra ne
        apply out
        apply h
        exact Finset.mem_filter.mpr ⟨hp ho, p.erase o, Finset.mem_powerset.mpr sub,
          by rwa [Finset.insert_erase ho]⟩
      have same : p.erase o ∩ D = p ∩ D := by
        ext i
        simp only [Finset.mem_inter, Finset.mem_erase]
        grind
      exact unchanged.symm.trans ((ih _ (Finset.erase_ssubset ho) sub).trans (congrArg test same))
  · intro h o ho
    obtain ⟨hu,p,hp,ne⟩ := Finset.mem_filter.mp ho
    have sub := Finset.mem_powerset.mp hp
    by_contra out
    apply ne
    rw [h p sub, h _ (Finset.insert_subset hu sub)]
    congr 1
    ext i
    simp only [Finset.mem_inter, Finset.mem_insert]
    grind

/-- A row assigns both chosen and omitted operators on the indicated domain. -/
structure Table (Op : Type) where
  domain : Plan Op
  rows : Finset (Plan Op)

def localTable (D : Plan Op) (test : Test Op) : Table Op :=
  ⟨D, D.powerset.filter (fun p => test p = true)⟩

/-- Compare lookup with evaluating the complete proposed plan. -/
structure Exact (U : Plan Op) (test : Test Op) (a : Table Op) : Prop where
  scope : a.domain ⊆ U
  inside : ∀ p ∈ a.rows, p ⊆ a.domain
  iff_test : ∀ p ⊆ U, p ∩ a.domain ∈ a.rows ↔ test p = true

theorem local_exact (U D : Plan Op) (test : Test Op) (lo : depends U test ⊆ D) (hi : D ⊆ U) :
    Exact U test (localTable D test) := by
  refine ⟨hi, fun _ h => Finset.mem_powerset.mp (Finset.mem_filter.mp h).1, ?_⟩
  intro p hp
  change p ∩ D ∈ D.powerset.filter (fun q => test q = true) ↔ _
  rw [Finset.mem_filter, Finset.mem_powerset, (sufficient U D test).mp lo p hp]
  exact and_iff_right Finset.inter_subset_right

/-- A usable upper bound without computing the truth table of every edit.
Writes must cover indirect effects (e.g. adding a binder), in all surrounding
plans. Reads may include scope, identity and frame information. -/
theorem from_slots {Slot Value : Type} [DecidableEq Slot]
    (U : Plan Op) (f : Test Op) (reads : Finset Slot) (writes : Op → Finset Slot)
    (observe : Plan Op → Slot → Value)
    (sees : ∀ p ⊆ U, ∀ q ⊆ U, (∀ i ∈ reads, observe p i = observe q i) → f p = f q)
    (frame : ∀ o ∈ U, ∀ p ⊆ U, ∀ i, i ∉ writes o → observe p i = observe (insert o p) i) :
    Exact U f (localTable (U.filter fun o => ∃ i ∈ reads, i ∈ writes o) f) := by
  refine local_exact U _ f ?_ (Finset.filter_subset _ _)
  intro o ho
  obtain ⟨hu,p,hp,changed⟩ := Finset.mem_filter.mp ho
  have sub := Finset.mem_powerset.mp hp
  refine Finset.mem_filter.mpr ⟨hu,?_⟩
  by_contra independent
  apply changed
  apply sees _ sub _ (Finset.insert_subset hu sub)
  exact fun i hi => frame o hu p sub i fun hw => independent ⟨i,hi,hw⟩

/-- Natural join on shared decisions. Plain union of the edits is insufficient. -/
def combine (a b : Table Op) : Table Op :=
  ⟨a.domain ∪ b.domain, a.rows.biUnion fun x =>
    (b.rows.filter fun y => x ∩ b.domain = y ∩ a.domain).image (fun y => x ∪ y)⟩

theorem compose {U : Plan Op} {f g : Test Op} {a b : Table Op}
    (ha : Exact U f a) (hb : Exact U g b) :
    Exact U (fun p => f p && g p) (combine a b) := by
  refine ⟨Finset.union_subset ha.scope hb.scope, ?_, ?_⟩
  · intro p hp
    simp only [combine, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter] at hp
    obtain ⟨x,hx,y,⟨hy,_⟩,rfl⟩ := hp
    exact Finset.union_subset_union (ha.inside _ hx) (hb.inside _ hy)
  · intro p hp
    simp only [combine, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
      Bool.and_eq_true, ← ha.iff_test p hp, ← hb.iff_test p hp]
    constructor
    · rintro ⟨x,hx,y,⟨hy,hxy⟩,he⟩
      have sx := ha.inside _ hx
      have sy := hb.inside _ hy
      have parts : ∀ i, (i ∈ p ∩ a.domain ↔ i ∈ x) ∧ (i ∈ p ∩ b.domain ↔ i ∈ y) := by
        intro i
        have h1 := Finset.ext_iff.mp he i
        have h2 := Finset.ext_iff.mp hxy i
        simp only [Finset.mem_inter, Finset.mem_union] at h1 h2 ⊢
        specialize sx (a := i)
        specialize sy (a := i)
        grind
      rw [Finset.ext (fun i => (parts i).1), Finset.ext (fun i => (parts i).2)]
      exact ⟨hx,hy⟩
    · rintro ⟨ha',hb'⟩
      refine ⟨_,ha',_,⟨hb',?_⟩,(Finset.inter_union_distrib_left _ _ _).symm⟩
      rw [Finset.inter_assoc, Finset.inter_assoc, Finset.inter_comm a.domain]

def plans (U : Plan Op) : List (Test Op) → Table Op
  | [] => ⟨∅,{∅}⟩
  | f :: fs => combine (localTable (depends U f) f) (plans U fs)

theorem composition_exact (U : Plan Op) (fs : List (Test Op)) :
    Exact U (fun p => fs.all (fun f => f p)) (plans U fs) := by
  induction fs with
  | nil =>
    constructor <;> simp [plans]
  | cons f fs ih =>
    exact compose (local_exact U _ f Finset.Subset.rfl (Finset.filter_subset _ _)) ih

/-- The order and multiplicity of checks do not affect the resulting rows.
This is not a claim that SQL edits themselves commute. -/
theorem same_rows (U : Plan Op) (fs gs : List (Test Op))
    (same : ∀ f, f ∈ fs ↔ f ∈ gs) : (plans U fs).rows = (plans U gs).rows := by
  have used (l : List (Test Op)) (o : Op) :
      o ∈ (plans U l).domain ↔ ∃ f ∈ l, o ∈ depends U f := by
    induction l with
    | nil => simp [plans]
    | cons f l ih =>
      simp only [plans, combine, localTable, Finset.mem_union, ih, List.mem_cons]
      grind
  have eq : (plans U fs).domain = (plans U gs).domain := by
    ext o
    simp only [used, same]
  have row (l : List (Test Op)) (p : Plan Op) : p ∈ (plans U l).rows ↔
      p ⊆ (plans U l).domain ∧ ∀ f ∈ l, f p = true := by
    have h := composition_exact U l
    by_cases sub : p ⊆ (plans U l).domain
    · simpa [sub, Finset.inter_eq_left.mpr sub, List.all_eq_true] using h.iff_test p (sub.trans h.scope)
    · exact iff_of_false (fun hp => sub (h.inside p hp)) (fun hp => sub hp.1)
  ext p
  simp only [row, eq, same]

/-- No feasible extension is different from a feasible extension with
no forced edits. The seed concerns decisions in the table's domain. -/
def close (a : Table Op) (s : Plan Op) : Option (Plan Op) :=
  if ∃ p ∈ a.rows, s ⊆ p then
    some (a.domain.filter fun o => ∀ p ∈ a.rows, s ⊆ p → o ∈ p)
  else none

/-- A closure is exactly the common part of *all* successful full plans
extending the seed. It need not itself be a successful plan. -/
theorem forced {U : Plan Op} {f : Test Op} {a : Table Op}
    (ha : Exact U f a) {s : Plan Op} (hs : s ⊆ a.domain) :
    (close a s = none ↔ ¬ ∃ p ⊆ U, s ⊆ p ∧ f p = true) ∧
    (∀ c, close a s = some c → ∀ o, o ∈ c ↔ ∀ p ⊆ U, s ⊆ p → f p = true → o ∈ p) := by
  have row (r : Plan Op) (hr : r ∈ a.rows) : r ⊆ U ∧ f r = true := by
    have hd := ha.inside r hr
    have sub := hd.trans ha.scope
    exact ⟨sub, (ha.iff_test r sub).mp (by rwa [Finset.inter_eq_left.mpr hd])⟩
  have proj (p : Plan Op) (hp : p ⊆ U) (h : s ⊆ p) (ok : f p = true) :
      p ∩ a.domain ∈ a.rows ∧ s ⊆ p ∩ a.domain :=
    ⟨(ha.iff_test p hp).mpr ok, Finset.subset_inter h hs⟩
  have feasible : (∃ p ∈ a.rows, s ⊆ p) ↔ ∃ p ⊆ U, s ⊆ p ∧ f p = true := by
    constructor
    · rintro ⟨p,hp,h⟩
      exact ⟨p,(row p hp).1,h,(row p hp).2⟩
    · rintro ⟨p,hp,h,ok⟩
      exact ⟨_,proj p hp h ok⟩
  constructor
  · rw [← feasible]
    unfold close
    by_cases h : ∃ p ∈ a.rows, s ⊆ p <;> simp [h]
  · intro c hc o
    unfold close at hc
    split at hc
    · rename_i h
      obtain ⟨p₀,hp₀,hseed⟩ := h
      cases hc
      rw [Finset.mem_filter]
      constructor
      · rintro ⟨_,all⟩ p hp h ok
        obtain ⟨mem,sub⟩ := proj p hp h ok
        exact Finset.inter_subset_left (all _ mem sub)
      · intro all
        have one (p : Plan Op) (hp : p ∈ a.rows) (h : s ⊆ p) :=
          all p (row p hp).1 h (row p hp).2
        exact ⟨ha.inside _ hp₀ (one _ hp₀ hseed),one⟩
    · contradiction

/-- On feasible seeds, taking forced edits is extensive, idempotent and
monotone. The result never authorizes an edit outside the original domain. -/
theorem closure {a : Table Op} {s c : Plan Op} (hs : s ⊆ a.domain)
    (hc : close a s = some c) :
    s ⊆ c ∧ c ⊆ a.domain ∧ close a c = some c ∧
      ∀ t d, s ⊆ t → close a t = some d → c ⊆ d := by
  unfold close at hc
  split at hc
  · rename_i feasible
    let k := a.domain.filter fun o => ∀ p ∈ a.rows, s ⊆ p → o ∈ p
    have eq : k = c := Option.some.inj hc
    subst c
    have extn : s ⊆ k := fun _ h => Finset.mem_filter.mpr ⟨hs h,fun _ _ sub => sub h⟩
    have same (p) (hp : p ∈ a.rows) : k ⊆ p ↔ s ⊆ p :=
      ⟨fun sub => extn.trans sub, fun sub _ ho => (Finset.mem_filter.mp ho).2 p hp sub⟩
    refine ⟨extn,Finset.filter_subset _ _,?_,?_⟩
    · have feasible' : ∃ p ∈ a.rows, k ⊆ p := by
        obtain ⟨p,hp,h⟩ := feasible
        exact ⟨p,hp,(same p hp).mpr h⟩
      rw [close, if_pos feasible']
      congr 1
      ext o
      simp only [k, Finset.mem_filter]
      exact and_congr_right fun _ => forall_congr' fun p => forall_congr' fun hp =>
        imp_congr_left (same p hp)
    · intro t d sub hd
      unfold close at hd
      split at hd
      · cases hd
        intro o ho
        obtain ⟨mem,all⟩ := Finset.mem_filter.mp ho
        exact Finset.mem_filter.mpr ⟨mem,fun p hp ht => all p hp (sub.trans ht)⟩
      · contradiction
  · contradiction

/-- A single initial violation forbids two successive accepted commits.
This is a statement about the unchanged gate, independently of the proposer. -/
theorem one_commit {Q Key O H : Type} [DecidableEq Key] [DecidableEq O]
    (e : Env Q Key O H) {s u : State Q Key} {r L}
    (one : s.V.card = 1) (step : gate e s r = .accept L u) :
    u.V = ∅ ∧ ¬ ∃ r' L' t, gate e u r' = .accept L' t := by
  have lt := Proofs.acceptedDecrease e s r L u step
  refine ⟨Finset.card_eq_zero.mp (by omega), ?_⟩
  rintro ⟨r',L',t,h⟩
  have := Proofs.acceptedDecrease e u r' L' t h
  omega

namespace Amount
open PropertyOptions.Types
open PropertyOptions.Example (nums round2)

/- One unresolved ROUND(x.amount,2). Two replacements of the same site
read numeric or float amounts. The first operand drives type checking.
Before a unique binding is selected, the signature check is deferred.
An optional cast must already be licensed at that site in the input pool. -/
inductive Edit | invoice | payment | convert
  deriving DecidableEq, Repr
open Edit

def pool : Plan Edit := {invoice,payment,convert}

def read (p : Plan Edit) : Option Sig :=
  match decide (invoice ∈ p), decide (payment ∈ p) with
  | true, false => some {round2 with ty := "numeric"}
  | false, true => some round2
  | _, _ => none

def binding (p : Plan Edit) := (read p).isSome

def typing (p : Plan Edit) : Bool :=
  match read p with
  | none => true
  | some s =>
    if convert ∈ p then
      decide (s ∉ nums.accepted ∧ "numeric" ∈ nums.casts ∧
        apply s (.cast "numeric") ∈ nums.accepted)
    else decide (s ∈ nums.accepted)

def menu := plans pool [binding,typing]

/-- A singleton-only dependency scan misses the conditional cast. -/
theorem sensitivity :
    typing ∅ = typing {convert} ∧ typing {payment} ≠ typing {payment,convert} ∧
    depends pool binding = {invoice,payment} ∧ depends pool typing = pool := by
  decide

theorem conditional :
    menu.rows = {{invoice},{payment,convert}} ∧
    close menu {invoice} = some {invoice} ∧
    close menu {payment} = some {payment,convert} ∧
    close menu {payment,invoice} = none := by
  decide

/-- A hypothetical later diagnostic cannot grant permission in this state. -/
theorem no_extra_authority :
    let restricted := plans {invoice,payment} [binding,typing]
    restricted.rows = {{invoice}} ∧ close restricted {payment} = none := by
  decide
end Amount

namespace District
open BindingOptions BindingOptions.Example

/- Both FK paths bind the same alias. They are alternatives, not a pair
that can be inserted together. Resolve the resulting qualified reference. -/
inductive Edit | rebind | byBuyer | bySeller
  deriving DecidableEq, Repr
open Edit

def pool : Plan Edit := {rebind,byBuyer,bySeller}

def resolves (p : Plan Edit) : Bool :=
  let block := orders ++ (if byBuyer ∈ p then buyer.added else []) ++
                         (if bySeller ∈ p then seller.added else [])
  (visible [block]).contains (if rebind ∈ p then wanted else wrongOwner)

def menu := plans pool [resolves]

/-- The common part does not suffice. One of the two routes is still needed. -/
theorem alternatives :
    menu.rows = {{rebind,byBuyer},{rebind,bySeller}} ∧
    close menu ∅ = some {rebind} ∧ resolves {rebind} = false ∧
    close menu {byBuyer} = some {rebind,byBuyer} ∧
    close menu {byBuyer,bySeller} = none := by
  decide
end District

/- An accepted transition can leave errors. Change the test from the final
target to the actual frozen gate when asking what must be committed now.
The candidate must be accepted with this very plan as its witness. -/
section Admission
variable {Q Key H : Type} [DecidableEq Key]
variable (e : Env Q Key Op H) (s : State Q Key) (draft : Plan Op → Reply Q H)

def admits (p : Plan Op) : Bool :=
  match gate e s (draft p) with
  | .accept l _ => decide (p = l)
  | .reject _ => false

theorem admits_iff (p : Plan Op) :
    admits e s draft p = true ↔ ∃ t, gate e s (draft p) = .accept p t := by
  unfold admits
  cases gate e s (draft p) <;> simp [eq_comm]

/-- The intersection here ranges over accepted next steps, with the current
history and authorizations. A proposal budget is external to the gate. -/
theorem must_commit (U seed c : Plan Op) (checks : List (Test Op))
    (inScope : seed ⊆ (plans U (admits e s draft :: checks)).domain)
    (h : close (plans U (admits e s draft :: checks)) seed = some c) (o : Op) :
    o ∈ c ↔ ∀ p ⊆ U, seed ⊆ p → (∃ t, gate e s (draft p) = .accept p t) →
      (∀ f ∈ checks, f p = true) → o ∈ p := by
  have hx := (forced (composition_exact U (admits e s draft :: checks)) inScope).2 c h o
  simpa only [List.all_cons, Bool.and_eq_true, List.all_eq_true, admits_iff, and_imp] using hx
end Admission

namespace Timing
open PropertyOptions.Group
open OperatorClosure.Casts OperatorClosure.Casts.Pair

-- true and false index the two missing keys in the previous grouping example.
def key (i : Bool) : Attr := (0, if i then "dept" else "region")
def keys (k : Finset Attr) (p : Plan Bool) := k ∪ p.image key
def missing (k : Finset Attr) := options {PropertyOptions.Example.g with keys := k}

def grouping : Env (Finset Attr) Attr Bool Unit where
  analyze k := some (missing k)
  candidateOps k := Finset.univ.filter fun i => key i ∈ missing k
  enumerate k t _ := [Finset.univ.filter fun i => key i ∈ t ∧ key i ∉ k]
  planCheck k t p := decide (keys k p = t)

def startG : State (Finset Attr) Attr := ⟨∅, missing ∅, ∅⟩
def stepG := admits grouping startG (fun p => .candidate (keys ∅ p) ())
def stepC := admits (env raw) initState (fun p => .candidate (write start p goal) ())
def doneG (p : Plan Bool) := decide (missing (keys ∅ p) = ∅)
def doneC (p : Plan Bool) := decide (issues (write start p goal) = ∅)
def both : Plan Bool := {true,false}

/-- Both edits are necessary to finish in either example. Only the two
casts have to be committed together. -/
theorem finish_vs_step :
    close (plans both [doneG]) ∅ = some both ∧ close (plans both [doneC]) ∅ = some both ∧
    close (plans both [stepG]) {true} = some {true} ∧
    close (plans both [stepG]) {false} = some {false} ∧
    close (plans both [stepC]) {true} = some both ∧
    close (plans both [stepC]) {false} = some both := by
  decide

/-- Recheck the second commit with the updated history. -/
theorem two_commits :
    let m : State (Finset Attr) Attr := ⟨{key true},{key false},{key true}⟩
    gate grouping startG (.candidate {key true} ()) = .accept {true} m ∧
    gate grouping m (.candidate {key true,key false} ()) =
      .accept {false} ⟨{key true,key false},∅,{key true,key false}⟩ := by
  decide
end Timing

#check sufficient
#check local_exact
#check from_slots
#check compose
#check composition_exact
#check same_rows
#check forced
#check closure
#check one_commit
#check Amount.sensitivity
#check Amount.conditional
#check Amount.no_extra_authority
#check District.alternatives
#check admits_iff
#check must_commit
#check Timing.finish_vs_step
#check Timing.two_commits
#print axioms sufficient
#print axioms local_exact
#print axioms from_slots
#print axioms compose
#print axioms composition_exact
#print axioms same_rows
#print axioms forced
#print axioms closure
#print axioms one_commit
#print axioms Amount.sensitivity
#print axioms Amount.conditional
#print axioms Amount.no_extra_authority
#print axioms District.alternatives
#print axioms admits_iff
#print axioms must_commit
#print axioms Timing.finish_vs_step
#print axioms Timing.two_commits

end PostSQLFix.PlanComposition
