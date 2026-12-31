import PlanComposition
import AbstractWork.CompTargets
import Mathlib.Data.Finset.Union

/-!
Realizing one selection at one committed root. An identifier I denotes an
occurrence, not the name of a rule. Different occurrences may use the same R.
The reference relation uses AbstractAC.PlanSpec.Legal, never the scheduler.
No model, execution receipt, retry policy or SQL equivalence is assumed.
-/
set_option autoImplicit false
namespace PostSQLFix.PlanRealization
open AbstractAC AbstractAC.PlanSpec AbstractAC.Check AbstractWork.Comp

variable {I Q R L V : Type} [DecidableEq I]

abbrev Trace (I Q : Type) := List (I × Q)

def ids (w : Trace I Q) : Finset I := (w.map Prod.fst).toFinset

def script (op : I → R) (w : Trace I Q) : AbstractAC.Plan Q R :=
  w.map fun a => ⟨op a.1, a.2⟩

def Uses (S : Finset I) (w : Trace I Q) : Prop :=
  (w.map Prod.fst).Nodup ∧ ids w = S

/-- Reference meaning for a fixed target. The operator arguments are shared
    with the ordered contract, but order and intermediate states are witnesses. -/
def Realizes (s : Contract Q R L V) (op : I → R) (q t : Q) (S : Finset I)
    (w : Trace I Q) : Prop :=
  Uses S w ∧ Legal s q t (script op w)

structure Generator (I Q R : Type) where
  op : I → R
  needs : I → Finset (Finset I)
  next : Q → I → Finset Q

/-- All prerequisite groups must be met. Any one producer in a group suffices. -/
abbrev Ready (g : Generator I Q R) (seen : Finset I) (i : I) : Prop :=
  ∀ group ∈ g.needs i, ∃ j ∈ group, j ∈ seen

def Ordered (g : Generator I Q R) (seen : Finset I) (w : Trace I Q) : Prop :=
  ∀ pre i y rest, w = pre ++ (i,y) :: rest → Ready g (seen ∪ ids pre) i

/-- A prerequisite needs a local justification. Its consumer needs a fact
    absent at the root. Every step that can establish it must be in the group.
    There is no assumption about a complete plan or a successful search. -/
def Justified (s : Contract Q R L V) (g : Generator I Q R) (q : Q) (U : Finset I) :=
  ∀ i ∈ U, ∀ group ∈ g.needs i, ∃ fact : Q → Prop,
    ¬fact q ∧
    (∀ x y, AbstractWork.Comp.Step s q x ⟨g.op i,y⟩ → fact x) ∧
    ∀ j ∈ U, ∀ x y, AbstractWork.Comp.Step s q x ⟨g.op j,y⟩ → ¬fact x → fact y → j ∈ group

def Covers (s : Contract Q R L V) (g : Generator I Q R) (q : Q) (U : Finset I) :=
  ∀ i ∈ U, ∀ x y, AbstractWork.Comp.Step s q x ⟨g.op i,y⟩ → y ∈ g.next x i

variable {s : Contract Q R L V} {g : Generator I Q R} {c : LocalChecks Q R L}
  {q t : Q} {U S : Finset I} {w : Trace I Q}

private theorem uses_cons (i : I) (y : Q) :
    Uses S ((i,y)::w) ↔ i ∈ S ∧ Uses (S.erase i) w := by
  simp only [Uses, ids, List.map_cons, List.nodup_cons, List.toFinset_cons]
  constructor
  · rintro ⟨⟨hn,hd⟩,rfl⟩
    exact ⟨Finset.mem_insert_self ..,hd,(Finset.erase_insert (by simpa using hn)).symm⟩
  · rintro ⟨hi,hd,e⟩
    refine ⟨⟨?_,hd⟩, by rw [e, Finset.insert_erase hi]⟩
    rw [← List.mem_toFinset, e]
    simp

private theorem ordered_cons (seen : Finset I) (i : I) (y : Q) :
    Ordered g seen ((i,y)::w) ↔ Ready g seen i ∧ Ordered g (insert i seen) w := by
  constructor
  · intro h
    refine ⟨by simpa [ids] using h [] i y w rfl, ?_⟩
    intro pre j z rest e
    simpa [ids, Finset.union_insert, Finset.insert_union] using
      h ((i,y)::pre) j z rest (by simp [e])
  · rintro ⟨h,tail⟩ (_|⟨⟨j,z⟩,pre⟩) k u rest e
    · simp only [List.nil_append, List.cons.injEq, Prod.mk.injEq] at e
      obtain ⟨⟨rfl,rfl⟩,rfl⟩ := e
      simpa [ids] using h
    · simp only [List.cons_append,List.cons.injEq, Prod.mk.injEq] at e
      obtain ⟨⟨rfl,rfl⟩,e⟩ := e
      simpa [ids, Finset.union_insert, Finset.insert_union] using tail pre k u rest e

/-- If a fact changed, some earlier occurrence established it. -/
private theorem producer (op : I → R) (fact : Q → Prop) (absent : ¬fact q)
    (localOK : Local s q (script op w)) (present : fact (last q (script op w))) :
    ∃ j ∈ ids w, ∃ x y, AbstractWork.Comp.Step s q x ⟨op j,y⟩ ∧ ¬fact x ∧ fact y := by
  induction w using List.reverseRecOn with
  | nil => exact (absent present).elim
  | append_singleton w a ih =>
    rcases a with ⟨i,y⟩
    change Local s q (List.map _ _) at localOK
    simp only [script,List.map_append,List.map_singleton] at present
    rw [last_snoc] at present
    have hs := (local_snoc s q (script op w) ⟨op i,y⟩).mp (by simpa [script] using localOK)
    by_cases h : fact (last q (script op w))
    · obtain ⟨j,hj,x,z,step,hx,hz⟩ := ih hs.1 h
      exact ⟨j, by simp [ids] at hj ⊢; exact Or.inr hj, x,z,step,hx,hz⟩
    · exact ⟨i,by simp [ids],_,y,hs.2,h,present⟩

/-- Derived dependencies may restrict scheduling without removing legal traces. -/
theorem necessary_order (hj : Justified s g q U) (sub : S ⊆ U)
    (h : Realizes s g.op q t S w) : Ordered g ∅ w := by
  intro pre i y rest e
  subst w
  have allIds : ids (pre ++ (i,y)::rest) ⊆ U := by rw [h.1.2]; exact sub
  have step := local_at h.2.2.2.1 (front := script g.op pre)
    (a := ⟨g.op i,y⟩) (rest := script g.op rest) (by simp [script])
  have part : Local s q (script g.op pre) := by
    intro f a r he
    exact local_at h.2.2.2.1 (front := f) (a := a)
      (rest := r ++ ⟨g.op i,y⟩ :: script g.op rest)
      (by rw [show script g.op (pre ++ (i,y)::rest) =
        script g.op pre ++ ⟨g.op i,y⟩ :: script g.op rest by simp [script], he]; simp)
  intro group hg
  obtain ⟨fact,h0,need,creates⟩ := hj i (allIds (by simp [ids])) group hg
  obtain ⟨j,hj',x,z,st,hx,hz⟩ := producer g.op fact h0 part (need _ _ step)
  have ju := allIds (a := j) (by simp [ids] at hj' ⊢; exact Or.inr (Or.inl hj'))
  exact ⟨j,creates j ju x z st hx hz,Finset.mem_union_right _ hj'⟩

variable [DecidableEq Q]

/-- Enumerate every ready occurrence and offered result. Each branch has its
    own draft. No prefix is required to decrease the number of violations. -/
def explore (g : Generator I Q R) (c : LocalChecks Q R L) (q : Q) :
    Nat → Finset I → Finset I → Draft Q R → Finset (Trace I Q)
  | 0, _, _, _ => {[]}
  | n+1, seen, todo, d =>
    (todo.filter (Ready g seen)).biUnion fun i =>
      (g.next d.tip i).biUnion fun y =>
        match push c q d ⟨g.op i,y⟩ with
        | none => ∅
        | some d' => (explore g c q n (insert i seen) (todo.erase i) d').image
            (fun u => (i,y)::u)

private def Runs (g : Generator I Q R) (c : LocalChecks Q R L) (q : Q)
    (d : Draft Q R) (w : Trace I Q) :=
  ∃ e, (script g.op w).foldlM (push c q) d = some e

private def Listed (g : Generator I Q R) (x : Q) : Trace I Q → Prop
  | [] => True
  | (i,y)::u => y ∈ g.next x i ∧ Listed g y u

omit [DecidableEq I] [DecidableEq Q] in
private theorem runs_cons (d : Draft Q R) (i : I) (y : Q) :
    Runs g c q d ((i,y)::w) ↔
    ∃ d', push c q d ⟨g.op i,y⟩ = some d' ∧ Runs g c q d' w := by
  simp only [Runs, script, List.map_cons,List.foldlM_cons]
  cases h : push c q d ⟨g.op i,y⟩ <;> simp

private theorem explore_step (n : Nat) (seen todo : Finset I) (d : Draft Q R) (v : Trace I Q) :
    v ∈ explore g c q (n+1) seen todo d ↔
    ∃ i ∈ todo, Ready g seen i ∧ ∃ y ∈ g.next d.tip i,
      ∃ d', push c q d ⟨g.op i,y⟩ = some d' ∧
      ∃ u ∈ explore g c q n (insert i seen) (todo.erase i) d', (i,y)::u = v := by
  rw [explore]
  simp only [Finset.mem_biUnion,Finset.mem_filter]
  apply exists_congr
  intro i
  rw [and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => exists_congr fun y => ?_
  cases h : push c q d ⟨g.op i,y⟩ <;> simp [Finset.mem_image]

private theorem explore_iff (n : Nat) (seen todo : Finset I) (d : Draft Q R)
    (size : todo.card = n) :
    w ∈ explore g c q n seen todo d ↔
    Uses todo w ∧ Ordered g seen w ∧ Listed g d.tip w ∧ Runs g c q d w := by
  induction n generalizing seen todo d w with
  | zero =>
    have := Finset.card_eq_zero.mp size
    subst todo
    cases w with
    | nil => simp [explore, Uses, ids, Ordered, Listed, Runs, script]
    | cons a w => rcases a with ⟨i,y⟩; simp [explore, uses_cons]
  | succ n ih =>
    rw [explore_step]
    cases w with
    | nil =>
      have ne : todo ≠ ∅ := by intro h; simp [h] at size
      simp [Uses,ids,Ne.symm ne]
    | cons a w =>
      rcases a with ⟨i,y⟩
      rw [uses_cons,ordered_cons,Listed,runs_cons]
      constructor
      · rintro ⟨j,hj,r,z,hz,d',hp,u,hu,eq⟩
        cases eq
        obtain ⟨us,ord,offers,run⟩ := (ih _ _ d'
          (by rw [Finset.card_erase_of_mem hj,size]; simp)).mp hu
        have tip : d'.tip = y := by
          unfold push at hp
          dsimp only at hp
          split at hp <;> cases hp
          rfl
        exact ⟨⟨hj,us⟩,⟨r,ord⟩,⟨hz,tip ▸ offers⟩,d',hp,run⟩
      · rintro ⟨⟨hi,us⟩,⟨r,ord⟩,⟨hy,offers⟩,d',hp,run⟩
        refine ⟨i,hi,r,y,hy,d',hp,w,(ih _ _ d'
          (by rw [Finset.card_erase_of_mem hi,size]; simp)).mpr ⟨us,ord,?_,run⟩,rfl⟩
        unfold push at hp
        dsimp only at hp
        split at hp
        · cases hp
          exact offers
        · cases hp

omit [DecidableEq Q] in
private theorem listed_of_run (laws : RuleLaws s c) (cov : Covers s g q U)
    (d : Draft Q R) (sub : ids w ⊆ U) (run : Runs g c q d w) : Listed g d.tip w := by
  induction w generalizing d with
  | nil => trivial
  | cons a w ih =>
    rcases a with ⟨i,y⟩
    obtain ⟨d',hp,tail⟩ := runs_cons d i y |>.mp run
    rcases push_cases laws q d ⟨g.op i,y⟩ with ⟨good,eq⟩ | ⟨_,eq⟩
    · rw [eq] at hp
      cases hp
      refine ⟨cov i (sub (by simp [ids])) d.tip y ⟨good.1.1,good.1.2.1,
        good.1.2.2,good.2 _ (List.mem_cons_self ..)⟩,ih _ ?_ tail⟩
      exact (Finset.subset_insert _ _).trans (by simpa [ids] using sub)
    · rw [eq] at hp
      cases hp

/-- Empty selections cannot witness an edit. -/
def realize (g : Generator I Q R) (c : LocalChecks Q R L) (q : Q) (S : Finset I) :=
  (explore g c q S.card ∅ S ⟨q,[]⟩).filter (fun w => w ≠ [])

omit [DecidableEq I] in
private theorem legal_run (laws : RuleLaws s c) :
    (w ≠ [] ∧ Runs g c q ⟨q,[]⟩ w) ↔
    Legal s q (last q (script g.op w)) (script g.op w) := by
  rw [← exact_plan laws]
  change (w ≠ [] ∧ ∃ e, compile c q (script g.op w) = some e) ↔ _
  rcases compile_spec laws q (script g.op w) with ⟨fail,_⟩ | ⟨d,ok,_,_,tip,_⟩
  · simp [plan,fail]
  · simp only [plan,ok,Option.map_some,tip]
    simp [script]

theorem sound (laws : RuleLaws s c) (mem : w ∈ realize g c q S) :
    Realizes s g.op q (last q (script g.op w)) S w := by
  obtain ⟨h,ne⟩ := Finset.mem_filter.mp mem
  obtain ⟨us,_,_,run⟩ := (explore_iff _ _ _ _ rfl).mp h
  exact ⟨us,(legal_run laws).mp ⟨ne,run⟩⟩

theorem complete (laws : RuleLaws s c) (cov : Covers s g q U)
    (hj : Justified s g q U) (sub : S ⊆ U) (h : Realizes s g.op q t S w) :
    w ∈ realize g c q S := by
  have hl := h.2
  rw [← hl.2.1] at hl
  obtain ⟨ne,run⟩ := (legal_run laws).mpr hl
  exact Finset.mem_filter.mpr ⟨(explore_iff _ _ _ _ rfl).mpr
    ⟨h.1,necessary_order hj sub h,listed_of_run laws cov _ (h.1.2 ▸ sub) run,run⟩,ne⟩

/-- Equality of witnesses, not just agreement that some target exists. -/
theorem realization_exact (laws : RuleLaws s c) (cov : Covers s g q U)
    (hj : Justified s g q U) (sub : S ⊆ U) :
    (w ∈ realize g c q S ∧ last q (script g.op w) = t) ↔ Realizes s g.op q t S w := by
  constructor
  · rintro ⟨hm,rfl⟩
    exact sound laws hm
  · intro h
    exact ⟨complete laws cov hj sub h,h.2.2.1⟩

/-- Erasing order leaves a multiset of instantiated rules, retaining multiplicity. -/
def Matches (op : I → R) (S : Finset I) (p : AbstractAC.Plan Q R) : Prop :=
  S.val.map op = (p.map Atom.op : Multiset R)

omit [DecidableEq Q] in
theorem label_iff (op : I → R) (p : AbstractAC.Plan Q R) :
    Matches op S p ↔ ∃ w, Uses S w ∧ script op w = p := by
  induction p generalizing S with
  | nil =>
    constructor
    · intro h
      have e : S = ∅ := Finset.val_eq_zero.mp (Multiset.map_eq_zero.mp h)
      exact ⟨[],by simp [Uses,ids,e],rfl⟩
    · rintro ⟨w,u,r⟩
      have e : w = [] := by simpa [script] using r
      subst w
      rw [← u.2]
      rfl
  | cons a p ih =>
    rcases a with ⟨r,y⟩
    change S.val.map op = r ::ₘ (p.map Atom.op : Multiset R) ↔ _
    rw [← Multiset.map_eq_cons]
    constructor
    · rintro ⟨i,hi,eq,rest⟩
      have m : Matches op (S.erase i) p := by
        unfold Matches
        rw [Finset.erase_val,rest]
      obtain ⟨w,u,e⟩ := ih.mp m
      refine ⟨(i,y)::w,(uses_cons i y).mpr ⟨hi,u⟩,?_⟩
      change Atom.mk (op i) y :: script op w = _
      rw [eq,e]
    · rintro ⟨(_|⟨⟨i,z⟩,w⟩),us,h⟩
      · cases h
      change Atom.mk (op i) z :: script op w = _ at h
      obtain ⟨a,e⟩ := List.cons.inj h
      obtain ⟨hi,u⟩ := (uses_cons i z).mp us
      refine ⟨i,hi,congrArg Atom.op a,?_⟩
      rw [← Finset.erase_val]
      exact ih.mpr ⟨w,u,e⟩

/-- Direct bridge to arbitrary ordered AbstractAC plans. The specification
    on the right knows nothing of scheduler labels, prefixes or enumeration. -/
theorem ordered_exact (laws : RuleLaws s c) (cov : Covers s g q U)
    (hj : Justified s g q U) (sub : S ⊆ U) (p : AbstractAC.Plan Q R) :
    (∃ w ∈ realize g c q S, script g.op w = p) ↔
    Matches g.op S p ∧ Legal s q (last q p) p := by
  constructor
  · rintro ⟨w,hm,rfl⟩
    obtain ⟨u,ok⟩ := sound laws hm
    exact ⟨(label_iff _ _).mpr ⟨w,u,rfl⟩,ok⟩
  · rintro ⟨h,ok⟩
    obtain ⟨w,u,rfl⟩ := (label_iff _ _).mp h
    exact ⟨w,complete laws cov hj sub ⟨u,ok⟩,rfl⟩

/- Set predicates share their decisions. Trace predicates must additionally
   share ONE witness, including its order and intermediate queries. -/
open PlanComposition (Test Table combine plans localTable Exact close)

abbrev Final (Q R : Type) := AbstractAC.Plan Q R → Bool

def possible (g : Generator I Q R) (c : LocalChecks Q R L) (q : Q)
    (finish : Final Q R) (S : Finset I) : Bool :=
  decide (∃ w ∈ realize g c q S, finish (script g.op w) = true)

def joint (g : Generator I Q R) (c : LocalChecks Q R L) (q : Q) (U : Finset I)
    (tests : List (Test I)) (finish : Final Q R) : Table I :=
  combine (plans U tests) (localTable U (possible g c q finish))

/-- Independent specification, with no reference to the search or its hints. -/
def Feasible (s : Contract Q R L V) (op : I → R) (q : Q) (tests : List (Test I))
    (finish : Final Q R) (S : Finset I) : Prop :=
  (∀ f ∈ tests, f S = true) ∧
  ∃ p, Matches op S p ∧ Legal s q (last q p) p ∧ finish p = true

variable (tests : List (Test I)) (finish : Final Q R)

private theorem joint_table :
    Exact U (fun p => tests.all (fun f => f p) && possible g c q finish p)
      (joint g c q U tests finish) :=
  PlanComposition.compose (PlanComposition.composition_exact U tests)
    (PlanComposition.local_exact U U _ (Finset.filter_subset _ _) (Finset.Subset.refl _))

private theorem full_domain :
    (joint g c q U tests finish).domain = U :=
  Finset.union_eq_right.mpr (PlanComposition.composition_exact U tests).scope

/-- Relative composition completeness, for every set of labelled occurrences. -/
theorem joint_exact (laws : RuleLaws s c) (cov : Covers s g q U)
    (hj : Justified s g q U) :
    S ∈ (joint g c q U tests finish).rows ↔ S ⊆ U ∧ Feasible s g.op q tests finish S := by
  have ex := joint_table (g := g) (c := c) (q := q) (U := U) tests finish
  by_cases sub : S ⊆ U
  · have h := ex.iff_test S sub
    rw [full_domain, Finset.inter_eq_left.mpr sub] at h
    rw [h]
    simp only [Bool.and_eq_true,List.all_eq_true,possible,decide_eq_true_eq,Feasible,
      sub,true_and]
    refine and_congr_right fun _ => ?_
    constructor
    · rintro ⟨u,mem,ok⟩
      have both := (ordered_exact laws cov hj sub _).mp ⟨u,mem,rfl⟩
      exact ⟨_,both.1,both.2,ok⟩
    · rintro ⟨p,matchOps,legal,ok⟩
      obtain ⟨u,mem,rfl⟩ := (ordered_exact laws cov hj sub p).mpr ⟨matchOps,legal⟩
      exact ⟨u,mem,ok⟩
  · exact iff_of_false (fun mem => sub ((ex.inside S mem).trans ex.scope)) (fun h => sub h.1)

/-- The right test for discarding a seed is absence of any feasible completion.
    Neither the seed nor an arbitrary order of it needs to pass on its own. -/
theorem prune_iff (laws : RuleLaws s c) (cov : Covers s g q U)
    (hj : Justified s g q U) (seed : Finset I) :
    close (joint g c q U tests finish) seed = none ↔
      ¬∃ p ⊆ U, seed ⊆ p ∧ Feasible s g.op q tests finish p := by
  have ex : (∃ p ∈ (joint g c q U tests finish).rows, seed ⊆ p) ↔
      ∃ p ⊆ U, seed ⊆ p ∧ Feasible s g.op q tests finish p := by
    simp only [joint_exact tests finish laws cov hj]
    exact exists_congr fun _ => by tauto
  rw [← ex]
  unfold close
  split
  · next h => exact iff_of_false (by simp) (not_not.mpr h)
  · next h => exact iff_of_true rfl h

/-- The common part is forced across all legal orderings and all completions.
    This does not make the common part executable in isolation. -/
theorem forced_iff (laws : RuleLaws s c) (cov : Covers s g q U)
    (hj : Justified s g q U) {seed common : Finset I}
    (h : close (joint g c q U tests finish) seed = some common) (i : I) :
    i ∈ common ↔ ∀ p ⊆ U, seed ⊆ p → Feasible s g.op q tests finish p → i ∈ p := by
  unfold close at h
  split at h
  next existsRow =>
    obtain ⟨p,hp,hs⟩ := existsRow
    cases h
    rw [Finset.mem_filter,full_domain]
    constructor
    · rintro ⟨_,force⟩ v sub hv ok
      exact force v ((joint_exact tests finish laws cov hj).mpr ⟨sub,ok⟩) hv
    · intro force
      have aux : ∀ v ∈ (joint g c q U tests finish).rows, seed ⊆ v → i ∈ v := by
        intro v hv hs'
        obtain ⟨sub,ok⟩ := (joint_exact tests finish laws cov hj).mp hv
        exact force v sub hs' ok
      exact ⟨((joint_exact tests finish laws cov hj).mp hp).1 (aux p hp hs),aux⟩
  next => cases h

#check necessary_order
#check sound
#check complete
#check realization_exact
#check label_iff
#check ordered_exact
#check joint_exact
#check prune_iff
#check forced_iff
#print axioms necessary_order
#print axioms sound
#print axioms complete
#print axioms realization_exact
#print axioms label_iff
#print axioms ordered_exact
#print axioms joint_exact
#print axioms prune_iff
#print axioms forced_iff

end PostSQLFix.PlanRealization
